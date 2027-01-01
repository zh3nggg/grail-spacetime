import Gpt.GrailQInertial
import Gpt.GrailQDivergence
import Gpt.GrailQMargin

/-! A conserved symmetric tensor whose contraction against any vector
dominates (Xᵘ)² times the original scalar witness. The transverse
correction is positive and divergence-free, and grows quadratically. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}
variable {S : Tensor} {M D : Profile}

def factor (F : Profile) (q : ℝ → ℝ) : Profile :=
  fun u v => (dv F u v)^2 / q u + 1 + (dv (dv F) u v)^2

lemma factor_smooth {q : ℝ → ℝ} (h : smooth2 T)
    (hq : ContDiff ℝ ∞ q) (hp : ∀ u, 0 < q u) :
    smooth2 (factor T q) := by
  have hh : ContDiff ℝ ∞ (fun z : ℝ × ℝ => dv T z.1 z.2) := h.diff
  have hh' : ContDiff ℝ ∞ (fun z : ℝ × ℝ => dv (dv T) z.1 z.2) := h.diff.diff
  have he : ContDiff ℝ ∞ (fun z : ℝ × ℝ => q z.1) := hq.comp contDiff_fst
  exact (((hh.pow 2).div he (fun z => (hp z.1).ne')).add contDiff_const).add (hh'.pow 2)

lemma transverse_square (m b q x y : ℝ) (hq : 0 < q) :
    0 ≤ q*x^2 + 2*x*y*m + y^2*b/2 + (m^2/q+1+b^2)*y^2 := by
  have h₁ : 0 ≤ q*x^2+2*x*y*m+(m^2/q)*y^2 := by
    apply nonneg_of_mul_nonneg_right _ hq
    have hh : m^2/q*q = m^2 := div_mul_cancel₀ _ hq.ne'
    linarith only [sq_nonneg (q*x+m*y),congrArg (fun t => t*y^2) hh]
  have h₂ : 0 ≤ 1+b^2+b/2 := by nlinarith [sq_nonneg (b+1)]
  linarith only [h₁,mul_nonneg h₂ (sq_nonneg y)]

lemma lift_dominates {q : ℝ → ℝ} (hp : ∀ u, 0 < q u)
    {F : Profile} (hf : ∀ u v, F u v = T u v + q u) :
    Dominates (lift F (factor F q) 0) T := by
  intro p X
  rw [lift_contract]
  let m := atUV (dv F) p
  let b := atUV (dv (dv F)) p
  let z := q (p 0)
  have hz : 0 < z := hp _
  have he : atUV F p = T (p 0) (p 1) + z := hf _ _
  have hm : atUV (factor F q) p = m^2/z+1+b^2 := rfl
  have hx : (p 2*X 2)^2 ≤ ((p 2)^2+(p 3)^2)*((X 2)^2+(X 3)^2) +
      2*(p 3*X 2-p 2*X 3)^2 := by
    rw [mul_pow]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by positivity)
  have hy := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ m^2/z+1+b^2)
  rw [he,hm,show atUV 0 p = 0 by rfl]
  change _ ≤ (X 0)^2*(_+z) + 2*X 0*(p 2*X 2)*m + (p 2*X 2)^2*b/2 + _ + _
  linarith only [hy,transverse_square m b z (X 0) (p 2 * X 2) hz]

def field (a : ℝ) :=
  lift (enhanced a) (factor (enhanced a) (margin a)) 0

theorem field_smooth (ha : 0 < a) : Smooth (field a) :=
  lift_smooth (enhanced_smooth a)
    (factor_smooth (enhanced_smooth a) (margin_smooth a) (margin_pos ha))
    (show smooth2 0 from contDiff_const)

theorem field_dominates (ha : 0 < a) : Dominates (field a) (witness a) :=
  lift_dominates (margin_pos ha) (fun _ _ => rfl)

theorem field_inertial (ha : 0 < a) (hk : a ≤ constant) :
    NullTests (field a) ∧ EnergyTests (field a) :=
  (field_dominates ha).inertial (field_smooth ha)
    (witness_smooth _).continuous (witness_timelike ha hk)

#print axioms lift_dominates
#print axioms field_inertial

end Flat
end Gravity.QEI
