import Gpt.GravityCausalPotential
import Gpt.GravityPlaneUnique
import Gpt.GrailQTest

/-!
Numerical tests along all unit-speed timelike geodesics of the
actual metric. The aperture is an ordinary coordinate tube about
the central null line. No choice of optical field occurs in either
the tube or the test definitions.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis QEI Real Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {P V X : ℝ → Point n} {W f : ℝ → ℝ}

def Inside (W : ℝ → ℝ) (p : Point n) : Prop :=
  p v ^ 2 + trans p ⬝ᵥ trans p < W (p u) ^ 2

def UnitLine (D : ℝ → Mat n) (P V : ℝ → Point n) : Prop :=
  ∀ t, GeodesicAt (g D) (inverse D) P V t ∧ 0 < V t u ∧
    pair (g D) (P t) (V t) (V t) = -1

def ParallelNull (D : ℝ → Mat n) (P V X : ℝ → Point n) : Prop :=
  ∀ t, HasDerivAt X (-connection (g D) (inverse D) (P t) (V t) (X t)) t ∧
    pair (g D) (P t) (X t) (X t) = 0

def Supported (W : ℝ → ℝ) (P : ℝ → Point n) (f : ℝ → ℝ) : Prop :=
  Test f ∧ ∀ t ∈ tsupport f, Inside W (P t)

def integrate (S : MetricField n) (P X : ℝ → Point n) (f : ℝ → ℝ) :=
  ∫ t, pair S (P t) (X t) (X t) * f t ^ 2

def NullLaw (W : ℝ → ℝ) (D : ℝ → Mat n) (S : MetricField n) : Prop :=
  ∀ P V, UnitLine D P V → ∀ X, ParallelNull D P V X →
    ∀ f, Supported W P f → ∀ r : ℝ,
      -((pair (g D) (P r) (X r) (V r))^2/(12*π^2))*penalty f ≤ integrate S P X f

def EnergyLaw (W : ℝ → ℝ) (D : ℝ → Mat n) (S : MetricField n) : Prop :=
  ∀ P V, UnitLine D P V → ∀ f, Supported W P f →
    -(1/(16*π^2))*penalty f ≤ integrate S P V f

theorem tube_open (hw : Continuous W) :
    IsOpen {p : Point n | Inside W p} := by
  apply isOpen_lt
  · exact ((continuous_apply v).pow 2).add (trans_C1.continuous.dotProduct trans_C1.continuous)
  · exact (hw.comp (continuous_apply u)).pow 2

theorem tube_axis (hw : ∀ t, 0 < W t) (n : ℕ) (t : ℝ) :
    Inside W (axis n t) := by
  simpa [Inside,axis,co,trans_co] using sq_pos_of_pos (hw t)

theorem UnitLine.affine (h : UnitLine D P V) (hd : Differentiable ℝ D)
    (hs : ∀ t, (D t).IsSymm) :
    ∃ a s : ℝ, 0 < s ∧ (∀ t, V t u = s) ∧ ∀ t, P t u = a + s*t := by
  let s := V 0 u
  have hh (t : ℝ) : V t u = s := u_speed hd hs (fun t => (h t).1) t 0
  let F (t : ℝ) := P t u - s*t
  have hf (t : ℝ) : HasDerivAt F 0 t := by
    have hu := hasDerivAt_pi.mp (h t).1.1 u
    apply (hu.fun_sub ((hasDerivAt_id' t).const_mul s)).congr_deriv
    rw [hh,mul_one,sub_self]
  refine ⟨P 0 u,s,(h 0).2.1,hh,fun t => ?_⟩
  have he := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) t 0
  unfold F at he
  linarith

theorem ParallelNull.phase (h : ParallelNull D P V X) (hd : Differentiable ℝ D)
    (hs : ∀ t, (D t).IsSymm) (r t : ℝ) : X t u = X r u := by
  have he (z : ℝ) : HasDerivAt (fun t => X t u) 0 z := by
    apply (hasDerivAt_pi.mp (h z).1 u).congr_deriv
    rw [Pi.neg_apply,connection_u hd hs,neg_zero]
  exact is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) t r

theorem null_angle {p U Z : Point n} (hu : pair (g D) p U U = -1)
    (hz : pair (g D) p Z Z = 0) :
    Z u ^ 2 ≤ 4 * U u ^ 2 * pair (g D) p Z U ^ 2 := by
  let m := U u • trans Z - Z u • trans U
  have he : -2 * U u * Z u * pair (g D) p Z U = Z u ^ 2 + m ⬝ᵥ m := by
    simp only [pair_formula,m,sub_dotProduct,dotProduct_sub,dotProduct_smul,
      smul_dotProduct,smul_eq_mul] at hu hz ⊢
    rw [dotProduct_comm (trans U) (trans Z)]
    linear_combination -(Z u ^ 2)*hu - (U u ^ 2)*hz
  linarith [self_nonneg m,sq_nonneg (Z u + 2 * U u * pair (g D) p Z U)]

end Gravity.Tube
