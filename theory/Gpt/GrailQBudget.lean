import Gpt.GrailQScale
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The negative perturbation is supported in two independent unit
intervals. A steeper slope correspondingly shortens its support. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

def patch (u : ℝ) := smoothTransition (2*(1-u^2))

def pulse (u : ℝ) := (patch u)^2

lemma pulse_pos (u : ℝ) : 0 ≤ pulse u := sq_nonneg _

lemma pulse_top (u : ℝ) : pulse u ≤ 1 :=
  pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _)

lemma pulse_zero : pulse 0 = 1 := by
  rw [pulse,patch,smoothTransition.one_of_one_le (by norm_num),one_pow]

lemma pulse_core (h : |u| ≤ 1/2) : pulse u = 1 := by
  rw [pulse,patch,smoothTransition.one_of_one_le,one_pow]
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  linarith

lemma pulse_off (h : 1 ≤ |u|) : pulse u = 0 := by
  rw [pulse,patch,smoothTransition.zero_of_nonpos,zero_pow (by decide : 2 ≠ 0)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
  rw [sq_abs] at he
  linarith

lemma pulse_location (h : pulse u ≠ 0) : |u| ≤ 1 :=
  le_of_not_gt (fun he => h (pulse_off he.le))

lemma patch_smooth : ContDiff ℝ ∞ patch :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

lemma pulse_smooth : ContDiff ℝ ∞ pulse := patch_smooth.pow 2

lemma pulse_compact : HasCompactSupport pulse := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro u hu
  exact abs_le.mp (pulse_location hu)

def charge (b r : ℝ) (g : ℝ → ℝ) :=
  pool b r g + (1/r^3)*penalty g

lemma charge_pos (b : ℝ) (hr : 0 < r) (g : ℝ → ℝ) : 0 ≤ charge b r g :=
  add_nonneg (pool_nonneg _ _ _) (mul_nonneg (by positivity) (penalty_pos _))

lemma point_budget (hg : Test g) (hr : 0 < r)
    (hx : |x| ≤ 1) (hv : |b+r^3*x| ≤ 1) :
    (g x)^2 ≤ 150000*(2+r^2)*charge b r g := by
  let h := rate b r x
  have hh : 0 < h := rate_pos hr b x
  have hrh : r ≤ h := le_max_left _ _
  have hs : h^2 ≤ r^2+1 := rate_bound hv
  obtain ⟨y,z,hy,hz,hd,h₁,h₂⟩ := points (h := h) hg hr hx rfl
  have hp : (1/h)^3*penalty g ≤ (1/r^3)*penalty g := by
    rw [div_pow,one_pow]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le hrh _)) (penalty_pos _)
  have he : (g x)^2 ≤ 64*((g y)^2+(g z)^2)+8192*(1/h)^3*penalty g :=
    interpolate hg (by positivity) (by rw [← mul_div_assoc,mul_one]; exact hy)
      (by rw [← mul_div_assoc,mul_one]; exact hz) hd
  have hpi := pool_nonneg b r g
  have ht := charge_pos b hr g
  have hc : pool b r g ≤ charge b r g := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (penalty_pos _))
  have hk := hp.trans (le_add_of_nonneg_left hpi)
  have hm := mul_le_mul (show 1+h^2 ≤ 2+r^2 by linarith) hc hpi
    (show 0 ≤ 2+r^2 by positivity)
  change _ ≤ charge b r g at hk
  linarith only [h₁,h₂,he,hk,hm,ht,mul_nonneg (sq_nonneg r) ht]

def bump (b r : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (pulse x * pulse (b+r^3*x)) * (g x)^2

lemma bump_int (hg : Test g) (b r : ℝ) : Integrable (bump b r g) :=
  hg.weighted (pulse_smooth.continuous.mul (pulse_smooth.continuous.comp
    (show Continuous (fun x : ℝ => b+r^3*x) by fun_prop)))

lemma bump_location (hu : bump b r g x ≠ 0) : |x| ≤ 1 ∧ |b+r^3*x| ≤ 1 := by
  constructor
  · exact pulse_location (fun h => hu (by simp [bump,h]))
  · exact pulse_location (fun h => hu (by simp [bump,h]))

lemma bump_le (hg : Test g) (hr : 0 < r) (b x : ℝ) :
    bump b r g x ≤ 150000*(2+r^2)*charge b r g := by
  by_cases hu : bump b r g x = 0
  · rw [hu]
    exact mul_nonneg (by positivity) (charge_pos _ hr _)
  obtain ⟨hx,hv⟩ := bump_location hu
  exact (mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left
    (pulse_pos _) (pulse_top _)).trans (pulse_top _))).trans (point_budget hg hr hx hv)

lemma lump {f : ℝ → ℝ} (hi : Integrable f) (h : ∀ x, f x ≤ K)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → x ∈ Icc a b) :
    (∫ x, f x) ≤ (b-a)*K := by
  have he : f = (Icc a b).indicator f := by
    ext x
    by_cases hx : x ∈ Icc a b
    · exact (indicator_of_mem hx _).symm
    rw [indicator_of_notMem hx]
    exact of_not_not fun h => hx (hs _ h)
  calc
    _ = ∫ x in Icc a b, f x := by rw [← integral_indicator measurableSet_Icc,← he]
    _ ≤ ∫ _ in Icc a b, K := setIntegral_mono_on hi.integrableOn
      (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun x _ => h x)
    _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]

theorem budget (hg : Test g) (hr : 0 < r) (b : ℝ) :
    (∫ x, bump b r g x) ≤ 900000 * charge b r g := by
  have hh := charge_pos b hr g
  rcases le_total r 1 with h|h
  · refine (lump (bump_int hg b r) (bump_le hg hr b)
      (by norm_num : (-1:ℝ) ≤ 1) (fun _ hx => abs_le.mp (bump_location hx).1)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hh
    nlinarith
  · have hd : 0 < r^3 := by positivity
    have hu : (-1-b)/r^3 ≤ (1-b)/r^3 := by gcongr; linarith
    have hw (x) (hx : bump b r g x ≠ 0) : x ∈ Icc ((-1-b)/r^3) ((1-b)/r^3) := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (bump_location hx).2
      exact ⟨(div_le_iff₀ hd).mpr (by linarith),(le_div_iff₀ hd).mpr (by linarith)⟩
    refine (lump (bump_int hg b r) (bump_le hg hr b) hu hw).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hh
    have hs : r^2 ≤ r^3 := pow_le_pow_right₀ h (by decide)
    field_simp
    linarith [one_le_pow₀ h (n := 3)]

#print axioms budget

end Gravity.QEI
