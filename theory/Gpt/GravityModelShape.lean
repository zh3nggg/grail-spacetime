import Gpt.GravityEnergyPlane
import Gpt.GravityUnitPulse

/-!
Prescribing the finite-energy domain and its quadratic form.
A constant symmetric part Q is superposed with a normalized smooth
pulse f P. The matrices need not commute.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D B : ℝ → Mat n} {P Q : Mat n} {f : ℝ → ℝ} {x : Vec n}

def prescribedShape (P Q : Mat n) (f : ℝ → ℝ) (s : ℝ) := Q + f s • P

def prescribedSource (P Q : Mat n) (f : ℝ → ℝ) (s : ℝ) :=
  -(deriv f s • P + prescribedShape P Q f s * prescribedShape P Q f s)

theorem prescribed_regular (hp : P.IsSymm) (hq : Q.IsSymm) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (prescribedSource P Q f) ∧ (∀ t, (prescribedSource P Q f t).IsSymm) ∧
      WholeBeam (prescribedShape P Q f) (prescribedSource P Q f) := by
  have he (t : ℝ) : (prescribedShape P Q f t)ᵀ = prescribedShape P Q f t := by
    simp [prescribedShape, hp.eq,hq.eq]
  have hc : ContDiff ℝ ∞ (prescribedShape P Q f) :=
    contDiff_const.add (hf.smul contDiff_const)
  refine ⟨?_,?_,?_⟩
  · have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    exact ((hd.smul contDiff_const).add (hc.mul hc)).neg
  · intro t
    change (prescribedSource P Q f t)ᵀ = _
    simp [prescribedSource,he,hp.eq]
  · intro t
    refine ⟨he t,?_⟩
    have hh := ((hf.differentiable (by simp) t).hasDerivAt.smul_const P).const_add Q
    have hw : -(prescribedShape P Q f t * prescribedShape P Q f t + prescribedSource P Q f t) =
        deriv f t • P := by unfold prescribedSource; abel
    rw [hw]
    exact hh

theorem prescribed_interior (h : WholeBeam (prescribedShape P Q f) D)
    (hD : Continuous D) (hm : ∀ a ≥ 2, cost (fun t => f t ^ 2) a = 1)
    (hx : Q *ᵥ x = 0) :
    canonical D x = ((-((P *ᵥ x) ⬝ᵥ (P *ᵥ x)) : ℝ) : EReal) := by
  have he (a : ℝ) (ha : 2 ≤ a) :
      cost (directional (prescribedShape P Q f) x) a = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    have hh : directional (prescribedShape P Q f) x =
        fun t => f t ^ 2 * ((P *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
      funext t
      rw [directional_eq (h t).1,prescribedShape,Matrix.add_mulVec,
        hx,zero_add,Matrix.smul_mulVec,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    rw [hh]
    unfold cost cut
    rw [intervalIntegral.integral_mul_const]
    change cost (fun t => f t ^ 2) a * _ = _
    rw [hm a ha,one_mul]
  rw [h.canonical_eq hD x]
  refine le_antisymm ?_ ?_
  · simpa only [he 2 le_rfl] using
      deficit_le (directional (prescribedShape P Q f) x) (by norm_num : (0:ℝ) ≤ 2)
  · refine le_iInf fun a => EReal.coe_le_coe (neg_le_neg ?_)
    have ho := h.optical hD x
    have hh := subcost ho.bulk ho.nonneg (neg_le_neg (le_max_left (a:ℝ) 2))
      (show -(a:ℝ) ≤ a by linarith [show 0 ≤ (a:ℝ) from a.property]) (le_max_left _ _)
    rw [he _ (le_max_right _ _)] at hh
    exact hh

theorem prescribed_exterior (h : WholeBeam (prescribedShape P Q f) D)
    (hD : Continuous D) (hz : ∀ t, 2 ≤ |t| → f t = 0)
    (hx : Q *ᵥ x ≠ 0) : canonical D x = ⊥ := by
  apply bot_unique
  by_contra! hh
  obtain ⟨C,hC⟩ := (mem_energyPlane h hD x).mpr hh
  let c := (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)
  have hc : 0 < c := self_pos hx
  let a := 2 + (|C|+1)/c
  have ha : 2 ≤ a := le_add_of_nonneg_right (by positivity)
  have hp : 0 ≤ a := by linarith
  have ho := h.optical hD x
  have hw := subcost ho.bulk ho.nonneg (by linarith : -a ≤ 2) ha le_rfl
  have he : (∫ t in (2:ℝ)..a, directional (prescribedShape P Q f) x t) =
      (∫ _t in (2:ℝ)..a, c) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro t ht
    rw [directional_eq (h t).1,prescribedShape,hz t (ht.1.trans (le_abs_self t)),
      zero_smul,add_zero]
  rw [he,intervalIntegral.integral_const,smul_eq_mul,
    (h.beam a).directional_integral hp le_rfl] at hw
  have hm := hw.trans (hC a hp)
  unfold a at hm
  rw [add_sub_cancel_left,div_mul_cancel₀ _ hc.ne'] at hm
  linarith [le_abs_self C]

end Gravity.Parallel
