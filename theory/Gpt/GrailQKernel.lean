import Gpt.GrailQAll

/-! A bounded transverse primitive and its two derivatives, normalized
to have second derivative one at the origin. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

def low (x : ℝ) : ℝ := (-1/2)/(1+x^2)
def mid (x : ℝ) : ℝ := x/(1+x^2)^2
def high (x : ℝ) : ℝ := (1-3*x^2)/(1+x^2)^3

lemma low_smooth : ContDiff ℝ ∞ low :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2))
    (fun z => (show (0:ℝ) < 1+z^2 by positivity).ne')

lemma mid_smooth : ContDiff ℝ ∞ mid :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
    (fun z => (show (0:ℝ) < (1+z^2)^2 by positivity).ne')

lemma high_smooth : ContDiff ℝ ∞ high :=
  (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div
    ((contDiff_const.add (contDiff_id.pow 2)).pow 3)
    (fun z => (show (0:ℝ) < (1+z^2)^3 by positivity).ne')

lemma low_derivative (x : ℝ) : HasDerivAt low (mid x) x := by
  have hd := (hasDerivAt_const x (-(1:ℝ)/2)).div
    (((hasDerivAt_id' x).pow 2).const_add 1) (show 1+x^2 ≠ 0 by positivity)
  change HasDerivAt low _ x at hd
  refine hd.congr_deriv ?_
  unfold mid
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

lemma mid_derivative (x : ℝ) : HasDerivAt mid (high x) x := by
  have hd := (hasDerivAt_id' x).div
    ((((hasDerivAt_id' x).pow 2).const_add 1).pow 2) (show (1+x^2)^2 ≠ 0 by positivity)
  change HasDerivAt mid _ x at hd
  refine hd.congr_deriv ?_
  unfold high
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

lemma high_zero : high 0 = 1 := by norm_num [high]

lemma low_decay (x : ℝ) : (1+x^2)*|low x| ≤ 1 := by
  rw [low,abs_div,abs_of_pos (show (0:ℝ)<1+x^2 by positivity),
    mul_div_cancel₀ _ (by positivity)]
  norm_num

lemma mid_decay (x : ℝ) : (1+x^2)*|mid x| ≤ 1 := by
  have hh := sq_nonneg (|x|-1)
  rw [sub_sq,sq_abs] at hh
  rw [mid,abs_div,abs_of_pos (show (0:ℝ)<(1+x^2)^2 by positivity),
    ← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,sq (1+x^2)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

lemma high_decay (x : ℝ) : (1+x^2)*|high x| ≤ 3 := by
  rw [high,abs_div,abs_of_pos (show (0:ℝ)<(1+x^2)^3 by positivity),
    ← mul_div_assoc,div_le_iff₀ (by positivity),pow_succ (1+x^2) 2]
  rw [← mul_assoc,mul_comm (1+x^2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x^2)],by nlinarith [sq_nonneg (x^2)]⟩

lemma high_le (x : ℝ) : high x ≤ 1 := by
  rw [high,div_le_iff₀ (by positivity),one_mul]
  exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ (by nlinarith))

lemma low_abs (x : ℝ) : |low x| ≤ 1 :=
  (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith : 1 ≤ 1+x^2)).trans (low_decay x)

lemma mid_abs (x : ℝ) : |mid x| ≤ 1 :=
  (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith : 1 ≤ 1+x^2)).trans (mid_decay x)

lemma high_abs (x : ℝ) : |high x| ≤ 1 := by
  refine abs_le.mpr ⟨?_,high_le x⟩
  rw [high,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2),pow_nonneg (sq_nonneg x) 3]

lemma narrow (hL : (0:ℝ) < r) (hr : r ≤ 1) (x : ℝ) :
    1+x^2 ≤ 1+(x/r)^2 := by
  rw [div_pow]
  exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr
    (mul_le_of_le_one_right (sq_nonneg x) (pow_le_one₀ hL.le hr))) _

#print axioms low_derivative
#print axioms mid_derivative
#print axioms high_abs

end Tube
end Gravity.QEI
