import Gpt.GrailQAll
import Gpt.GravityJacobi

/-! A nontrivial isotropic optical profile leaves strictly positive
room everywhere for completing the conserved flat tensor. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Beam
variable {T : Profile} {m α : ℝ} {w θ Q F : ℝ → ℝ}
open Flat

variable {c : ℝ}

def bend (c x : ℝ) : ℝ := c*x/(1+16*x^2)

def curve (c x : ℝ) : ℝ := ((16-c/2)*x^2-1)/(1+16*x^2)^2

def spare (a c x : ℝ) : ℝ := a/100000000 * (100*pulse x + curve c x)

lemma bend_smooth (c : ℝ) : ContDiff ℝ ∞ (bend c) := by
  unfold bend
  exact (contDiff_const.mul contDiff_id).div
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    (by intro x; exact (show 0 < 1+16*x^2 by positivity).ne')

lemma curve_smooth (c : ℝ) : ContDiff ℝ ∞ (curve c) := by
  unfold curve
  exact ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).pow 2)
    (by intro x; exact (show 0 < (1+16*x^2)^2 by positivity).ne')

lemma bend_curve (hm : 0 < m) (c x : ℝ) :
    isoR m (bend c) x = c * curve (2*c/m) x := by
  have hd := ((hasDerivAt_id' x).const_mul c).div
    (((hasDerivAt_id' x).pow 2).const_mul 16 |>.const_add 1)
    (show 1+16*x^2 ≠ 0 by positivity)
  change HasDerivAt (bend c) _ x at hd
  unfold isoR isoQ
  rw [hd.deriv]
  unfold bend curve
  simp only [Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

lemma curve_pos (hc : c ≤ 1) (hx : 1/2 < |x|) : 0 < curve c x := by
  have hh : 1/4 < x^2 := by
    have hh := pow_lt_pow_left₀ hx (by norm_num) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at hh
    linarith
  exact div_pos (by nlinarith) (by positivity)

lemma curve_lower (hc : c ≤ 1) (x : ℝ) : -1 ≤ curve c x := by
  rw [curve,le_div_iff₀ (by positivity)]
  have he : 1 ≤ (1+16*x^2)^2 := one_le_pow₀ (by nlinarith)
  linarith only [he,mul_nonneg (by linarith : 0 ≤ 16-c/2) (sq_nonneg x)]

lemma curve_upper (hc : 0 < c) (x : ℝ) : curve c x ≤ (1+x^2)⁻¹ := by
  rw [curve,← one_div]
  refine le_trans (b := 1/(1+16*x^2)) ?_
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,sq (1+16*x^2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hc (by positivity : 0 < 1+x^2)])
    (by positivity)

lemma spare_pos (ha : 0 < a) (hc : c ≤ 1) (x : ℝ) : 0 < spare a c x := by
  unfold spare
  refine mul_pos (by positivity) ?_
  rcases le_or_gt |x| (1/2) with hx|hx
  · rw [pulse_core hx]
    linarith only [curve_lower hc x]
  linarith only [curve_pos hc hx,pulse_pos x]

lemma spare_upper (ha : 0 < a) (hc : 0 < c) (x : ℝ) :
    spare a c x ≤ a*(1+x^2)⁻¹ := by
  have hp : pulse x ≤ 2*(1+x^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    rcases le_or_gt 1 |x| with hx|hx
    · rw [pulse_off hx]
      norm_num
    have hb := pow_lt_pow_left₀ hx (abs_nonneg x) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at hb
    exact (mul_le_of_le_one_left (by positivity) (pulse_top x)).trans (by linarith)
  unfold spare
  linarith only [mul_le_mul_of_nonneg_left hp ha.le,
    mul_le_mul_of_nonneg_left (curve_upper hc x) ha.le,
    mul_pos ha (show 0 < (1+x^2)⁻¹ by positivity)]

#print axioms bend_curve
#print axioms spare_pos
#print axioms spare_upper

end Beam
end Gravity.QEI
