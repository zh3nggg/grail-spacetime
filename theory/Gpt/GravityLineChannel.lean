import Gpt.GravityLineRate
import Gpt.GravityLineEllipsoid
import Gpt.GravityObservation
import Gpt.GravityAuditKernelModel

/-!
Constant diagonal defocusing waves. The Jacobi endpoint
solution and its boundary action are evaluated exactly.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Real
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {a b : ℝ} {d x : FieldVec n}

def channelProfile (d : FieldVec n) (_ : ℝ) : Mat n :=
  diagonal (fun i => -(d i)^2)

theorem channel_symmetric (d : FieldVec n) (t : ℝ) : (channelProfile d t).IsSymm :=
  Matrix.isSymm_diagonal _

theorem channel_nonpos (d : FieldVec n) (t : ℝ) (x : FieldVec n) :
    x ⬝ᵥ (channelProfile d t *ᵥ x) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  rw [channelProfile,mulVec_diagonal]
  nlinarith [sq_nonneg (d i * x i)]

theorem channel_observed (d : FieldVec n) : Observed (channelProfile d) := by
  refine (observed_iff _).mpr ⟨contDiff_const,channel_symmetric d,?_⟩
  intro a b
  exact no_conjugate_of_nonpos continuous_const (fun t _ => channel_nonpos d t)

def channelField (d : FieldVec n) (a b : ℝ) (x : FieldVec n) (t : ℝ) : FieldVec n :=
  fun i => x i / sinh (d i * (b-a)) * sinh (d i * (b-t))

def channelVelocity (d : FieldVec n) (a b : ℝ) (x : FieldVec n) (t : ℝ) : FieldVec n :=
  fun i => x i / sinh (d i * (b-a)) * (cosh (d i * (b-t)) * (-d i))

theorem channel_deriv (d : FieldVec n) (a b : ℝ) (x : FieldVec n) (t : ℝ) :
    HasDerivAt (channelField d a b x) (channelVelocity d a b x t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hh : HasDerivAt (fun s => d i*(b-s)) (-d i) t := by
    simpa using (((hasDerivAt_id' t).const_sub b).const_mul (d i))
  exact hh.sinh.const_mul _

theorem channel_global (d : FieldVec n) (a b : ℝ) (x : FieldVec n) :
    GlobalField (channelProfile d) (channelField d a b x) := by
  constructor
  · apply contDiff_pi.mpr
    intro i
    exact contDiff_const.mul (contDiff_const.mul (contDiff_const.sub contDiff_id)).sinh
  intro t
  rw [show deriv (channelField d a b x) = channelVelocity d a b x from
    funext fun s => (channel_deriv d a b x s).deriv]
  apply hasDerivAt_pi.mpr
  intro i
  have hh : HasDerivAt (fun s => d i * (b-s)) (-d i) t := by
    simpa using (((hasDerivAt_id' t).const_sub b).const_mul (d i))
  apply ((hh.cosh.mul_const (-d i)).const_mul (x i / sinh (d i * (b-a)))).congr_deriv
  rw [Pi.neg_apply,channelProfile,mulVec_diagonal,channelField]
  ring

theorem channel_arrival (hd : ∀ i, 0 < d i) (hab : a < b) (x : FieldVec n) :
    flight (Reach (g (channelProfile d))) a b x 0 =
      x ⬝ᵥ (diagonal (fun i => channelRate (d i) (b-a)) *ᵥ x) := by
  have hn := channel_observed d
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hn.smooth.continuous hn.symm).mpr hn.no_pair
  have h₁ : channelField d a b x a = x := by
    funext i
    exact div_mul_cancel₀ _ (sinh_pos_iff.mpr (mul_pos (hd i) (sub_pos.mpr hab))).ne'
  have h₂ : channelField d a b x b = 0 := by
    funext i
    simp [channelField]
  have hv : channelVelocity d a b x a =
      (-2 : ℝ) • (diagonal (fun i => channelRate (d i) (b-a)) *ᵥ x) := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,mulVec_diagonal,channelVelocity,channelRate]
    ring
  rw [flight_action hn.smooth.continuous hb (channel_global d a b x) hab h₁ h₂,
    zero_dotProduct,(channel_deriv d a b x a).deriv,hv,dotProduct_smul,smul_eq_mul]
  ring

end Gravity.Plane
