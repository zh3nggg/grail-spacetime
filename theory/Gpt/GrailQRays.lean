import Gpt.GrailQCounter
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! No divergent positive tail is needed. The compensating mass on
a noncentral ray moves out to |u| of order |v|^(-1/2). -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

def nullRead (T : Profile) (v : ℝ) := ∫ u, T u v

lemma pulse_int : Integrable pulse :=
  pulse_smooth.continuous.integrable_of_hasCompactSupport pulse_compact

lemma pulse_budget : 0 < (∫ x, pulse x) ∧ (∫ x, pulse x) ≤ 2 := by
  constructor
  · have hh : (∫ _ in Icc (-(1:ℝ)/2) (1/2), (1:ℝ)) ≤ ∫ x, pulse x := by
      refine (setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        pulse_int.integrableOn measurableSet_Icc ?_).trans
          (setIntegral_le_integral pulse_int (Eventually.of_forall pulse_pos))
      intro x hx
      exact (pulse_core (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)).ge
    rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num : -(1:ℝ)/2 ≤ 1/2),
      smul_eq_mul] at hh
    linarith
  · simpa [one_add_one_eq_two] using lump pulse_int pulse_top (by norm_num : (-1:ℝ) ≤ 1)
      (fun x hx => abs_le.mp (pulse_location hx))

def cauchy (v u : ℝ) := √|v| * (1+(√|v| * u)^2)⁻¹

lemma rise_cauchy (u v : ℝ) : rise u v ≤ cauchy v u := by
  rw [cauchy,← div_eq_mul_inv,mul_pow,Real.sq_sqrt (abs_nonneg v)]
  apply (rise_bound _ _).trans
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  linarith [abs_nonneg v]

lemma cauchy_int (v : ℝ) : Integrable (cauchy v) ∧ (∫ u, cauchy v u) ≤ π := by
  by_cases hv : v = 0
  · unfold cauchy
    simp [hv,Real.pi_pos.le]
  have hs : 0 < √|v| := by positivity
  refine ⟨(integrable_inv_one_add_mul_sq hs.ne').const_mul _,?_⟩
  unfold cauchy
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos hs,
    mul_div_cancel₀ _ hs.ne']

lemma rise_int (v : ℝ) : Integrable (fun x => rise x v) := by
  have hc : Continuous (fun x => rise x v) := by simpa using rise_cont v 0
  apply (cauchy_int v).1.mono' hc.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (rise_pos _ _)]
  exact rise_cauchy _ _

lemma rise_read_lower (hv : v ≠ 0) :
    1/(1000*(1+|v|)) ≤ nullRead rise v := by
  let h := √|v|
  have hh : 0 < h := by unfold h; positivity
  have hs : h^2 = |v| := Real.sq_sqrt (abs_nonneg _)
  have he : 1/h ≤ 2/h := by gcongr; norm_num
  have hp : (∫ _ in Icc (1/h) (2/h), h/(1000*(1+h^2))) ≤ nullRead rise v := by
    refine (setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
      (rise_int v).integrableOn measurableSet_Icc ?_).trans
        (setIntegral_le_integral (rise_int v) (Eventually.of_forall (fun _ => rise_pos _ _)))
    intro u hu
    have hu' : 0 < u := lt_of_lt_of_le (by positivity : 0 < 1/h) hu.1
    apply rise_lower hh (x := 0) (by norm_num) _ _ hs.le (by linarith [abs_nonneg v])
    · rw [sub_zero,abs_of_pos hu',mul_comm]
      exact (div_le_iff₀ hh).mp hu.1
    · rw [sub_zero,abs_of_pos hu',mul_comm]
      linarith [(le_div_iff₀ hh).mp hu.2]
  rw [setIntegral_const,Real.volume_real_Icc_of_le he,smul_eq_mul] at hp
  refine le_trans (le_of_eq ?_) hp
  rw [← hs]
  field_simp
  ring

lemma witness_integrable (a v : ℝ) : Integrable (fun x => witness a x v) :=
  ((rise_int v).sub ((pulse_int.mul_const (pulse v)).const_mul (1/1000000))).const_mul a

lemma witness_read (a v : ℝ) :
    nullRead (witness a) v =
      a * (nullRead rise v - (1/1000000)*((∫ u, pulse u)*pulse v)) := by
  unfold nullRead witness
  rw [integral_const_mul,integral_sub (rise_int _) ((pulse_int.mul_const _).const_mul _),
    integral_const_mul,integral_mul_const]

lemma central_bad (ha : 0 < a) : nullRead (witness a) 0 < 0 := by
  rw [witness_read,pulse_zero]
  have he : nullRead rise 0 = 0 := by simp [nullRead,rise_center]
  rw [he,mul_one,zero_sub]
  exact mul_neg_of_pos_of_neg ha (neg_neg_of_pos (mul_pos (by norm_num) pulse_budget.1))

lemma near_good (ha : 0 < a) (hv : v ≠ 0) (hs : |v| ≤ 1) :
    a/4000 ≤ nullRead (witness a) v := by
  have hh := (div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) (by positivity)
    (show 1000*(1+|v|) ≤ 2000 by linarith)).trans (rise_read_lower hv)
  have hp := (mul_le_of_le_one_right pulse_budget.1.le (pulse_top v)).trans pulse_budget.2
  rw [witness_read,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith) ha.le

lemma off_good (ha : 0 < a) (hv : v ≠ 0) : 0 < nullRead (witness a) v := by
  rcases le_total |v| 1 with h|h
  · exact lt_of_lt_of_le (by positivity) (near_good ha hv h)
  rw [witness_read,pulse_off h,mul_zero,mul_zero,sub_zero]
  exact mul_pos ha (lt_of_lt_of_le (by positivity) (rise_read_lower hv))

lemma uniform_rays (ha : 0 < a) (v : ℝ) :
    (∫ u, |witness a u v|) ≤ a*(π+2) := by
  have hh := (cauchy_int v).1.add pulse_int
  refine (integral_mono (witness_integrable a v).abs (hh.const_mul a) ?_).trans ?_
  · intro u
    change |witness a u v| ≤ a * (cauchy v u + pulse u)
    rw [witness,abs_mul,abs_of_pos ha]
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (rise_pos _ _),abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/1000000)
      (mul_nonneg (pulse_pos _) (pulse_pos _)))]
    exact add_le_add (rise_cauchy _ _) ((mul_le_of_le_one_left
      (mul_nonneg (pulse_pos _) (pulse_pos _)) (by norm_num : (1:ℝ)/1000000 ≤ 1)).trans
        (mul_le_of_le_one_right (pulse_pos _) (pulse_top _)))
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (cauchy_int v).1 pulse_int]
    exact mul_le_mul_of_nonneg_left (add_le_add (cauchy_int v).2 pulse_budget.2) ha.le

#print axioms rise_read_lower
#print axioms central_bad
#print axioms near_good
#print axioms off_good
#print axioms uniform_rays

end Gravity.QEI
