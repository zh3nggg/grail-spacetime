import Gpt.GrailQBudget

/-! A single smooth profile satisfies every translate, slope, and
compactly supported test simultaneously. Its central null trace is a
nonzero negative smooth pulse. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

def witness (a : ℝ) : Profile :=
  fun x v => a * (rise x v - (1/1000000) * (pulse x * pulse v))

lemma witness_smooth (a : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => witness a p.1 p.2) := by
  exact contDiff_const.mul (rise_smooth.sub (contDiff_const.mul
    ((pulse_smooth.comp contDiff_fst).mul (pulse_smooth.comp contDiff_snd))))

lemma witness_center (a x : ℝ) : witness a x 0 = -(a/1000000)*pulse x := by
  rw [witness,rise_center,pulse_zero]
  ring

lemma witness_neg (ha : 0 < a) : witness a 0 0 < 0 := by
  rw [witness_center,pulse_zero,mul_one]
  exact neg_neg_of_pos (by positivity)

lemma sample_witness (hg : Test g) (a b r : ℝ) :
    sample (witness a) b (r^3) g =
      a * (pool b r g - (1/1000000)*(∫ x, bump b r g x)) := by
  rw [pool,sample,sample,← integral_const_mul,← integral_sub
    (hg.weighted (rise_cont b (r^3))) ((bump_int hg b r).const_mul _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold witness bump
  ring

theorem witness_timelike (ha : 0 < a) (hk : a ≤ K) : Timelike K (witness a) := by
  intro b δ hδ g hg
  let r := δ^(((3:ℕ):ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have he : r^3 = δ := Real.rpow_inv_natCast_pow hδ.le (by decide)
  rw [← he,sample_witness hg]
  have h₀ : (1/1000000:ℝ)*(∫ x, bump b r g x) ≤ charge b r g := by
    linarith only [budget hg hr b,charge_pos b hr g]
  have hp := mul_le_mul_of_nonneg_left h₀ ha.le
  unfold charge at hp
  have hh := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (by positivity : 0 ≤ 1/r^3) (penalty_pos g))
  simp only [div_eq_mul_inv] at hh hp ⊢
  linarith only [hp,hh]

lemma squeeze (u v : ℝ) : √|v| ≤ level u v ∧ level u v ≤ √|v| + ρ u := by
  constructor
  · rw [level]
    exact Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le
      (by rw [sq_abs]; exact le_add_of_nonneg_right (by positivity)))
  have hp := floor_pos u
  apply le_of_sq_le_sq _ (by positivity)
  rw [level_sq]
  have hh : √(v^2+ρ u^4) ≤ |v|+ρ u^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_abs v,mul_nonneg (abs_nonneg v) (sq_nonneg (ρ u))]⟩
  apply hh.trans
  rw [add_sq,Real.sq_sqrt (abs_nonneg v)]
  linarith only [show 0 ≤ 2*√|v| * ρ u by positivity]

lemma rise_bound (u v : ℝ) :
    rise u v ≤ √|v|/(1+(1+u^2)*|v|) := by
  obtain ⟨hl,hu⟩ := squeeze u v
  have hr := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  rw [Real.sq_sqrt (abs_nonneg v)] at hr
  unfold rise
  exact div_le_div₀ (Real.sqrt_nonneg _) (by linarith) (by positivity) (by gcongr)

lemma rise_small (u v : ℝ) : rise u v ≤ √|v| :=
  (rise_bound _ _).trans (div_le_self (by positivity)
    (le_add_of_nonneg_right (by positivity)))

lemma witness_near (ha : 0 < a) (u : ℝ) (hv : |v| ≤ 1/2) :
    |witness a u v - witness a u 0| ≤ a * √|v| := by
  have he : witness a u v - witness a u 0 = a * rise u v := by
    rw [witness,witness,pulse_core hv,pulse_zero,rise_center]
    ring
  rw [he,abs_of_nonneg (mul_nonneg ha.le (rise_pos _ _))]
  exact mul_le_mul_of_nonneg_left (rise_small _ _) ha.le

#print axioms witness_timelike
#print axioms witness_smooth
#print axioms witness_near

end Gravity.QEI
