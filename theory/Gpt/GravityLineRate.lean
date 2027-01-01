import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Scalar calibration for the constant negative screen. In a
channel with coefficient -d² the source quadratic coefficient
at phase separation h is d coth(dh) / 2. Its gap between
separations 1 and 2 can be any sufficiently small positive real.
-/
noncomputable section
namespace Gravity.Plane
open Set Real

def channelRate (d h : ℝ) : ℝ := d * cosh (d*h) / sinh (d*h) / 2

def channelGap (d : ℝ) : ℝ := d / (2 * sinh (2*d))

theorem channel_gap_eq {d : ℝ} (hd : 0 < d) :
    channelRate d 1 - channelRate d 2 = channelGap d := by
  have hh : 0 < sinh d := sinh_pos_iff.mpr hd
  have hi : 0 < sinh (2*d) := sinh_pos_iff.mpr (by positivity)
  have he : sinh d = sinh (2*d)*cosh d-cosh (2*d)*sinh d := by
    rw [← sinh_sub,show 2*d-d=d by ring]
  unfold channelRate channelGap
  rw [mul_one,mul_comm d 2]
  field_simp
  rw [mul_comm 2 d] at he
  linear_combination -he

theorem channel_one_pos : 0 < channelGap 1 := by
  have hh : 0 < sinh (2*1) := sinh_pos_iff.mpr (by norm_num)
  exact div_pos zero_lt_one (mul_pos two_pos hh)

theorem channel_small {d : ℝ} (hd : 0 < d) : channelGap d ≤ d⁻¹ := by
  have hh : d < sinh d := self_lt_sinh_iff.mpr hd
  have hi : d < cosh d := hh.trans (sinh_lt_cosh _)
  have hp : 0 < sinh (2*d) := sinh_pos_iff.mpr (by positivity)
  have hm := mul_le_mul hh.le hi.le hd.le (hd.trans hh).le
  unfold channelGap
  rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ hd,sinh_two_mul]
  nlinarith [sq_nonneg d]

theorem channel_calibrate {r : ℝ} (hr : 0 < r) (hu : r ≤ channelGap 1) :
    ∃ d : ℝ, 1 ≤ d ∧ channelRate d 1 - channelRate d 2 = r := by
  let t := 1 + r⁻¹
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hc : ContinuousOn channelGap (Icc 1 t) := by
    refine continuousOn_id.div
      (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).continuousOn ?_
    intro x hx
    have hh : 0 < x := zero_lt_one.trans_le hx.1
    exact (mul_pos two_pos (sinh_pos_iff.mpr (by positivity))).ne'
  have hl : channelGap t ≤ r :=
    (channel_small (zero_lt_one.trans_le ht)).trans
      ((inv_le_comm₀ (zero_lt_one.trans_le ht) hr).mpr (le_add_of_nonneg_left zero_le_one))
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc' ht hc (show r ∈ Icc _ _ from ⟨hl,hu⟩)
  exact ⟨d,hd.1,(channel_gap_eq (zero_lt_one.trans_le hd.1)).trans he⟩

end Gravity.Plane
