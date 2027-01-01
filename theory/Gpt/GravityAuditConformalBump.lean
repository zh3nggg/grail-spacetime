import Gpt.GravityAuditConformalChart
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compactly supported changes of affine time with controlled action. -/
noncomputable section
namespace Gravity.Plane.Conformal
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory Real
open scoped Matrix.Norms.Operator Topology ContDiff

def bump (t : ℝ) := t ^ 2 / 2 * smoothTransition (2*(1-t^2))

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  ((contDiff_id.pow 2).div_const 2).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))))

theorem bump_far {t : ℝ} (ht : 1 < |t|) :
    bump t = 0 ∧ deriv bump t = 0 ∧ deriv (deriv bump) t = 0 := by
  have he : bump =ᶠ[𝓝 t] (fun _ => 0) := by
    have hw : {r : ℝ | 1 < |r|} ∈ 𝓝 t :=
      (isOpen_lt (continuous_const (y := (1:ℝ))) continuous_id'.abs).mem_nhds ht
    filter_upwards [hw] with r hr
    have hh : 1 < |r| := hr
    rw [bump,smoothTransition.zero_of_nonpos (by nlinarith [sq_abs r]),mul_zero]
  have hid : deriv (fun _ : ℝ => (0:ℝ)) = fun _ => 0 :=
    funext fun r => (hasDerivAt_const _ _).deriv
  exact ⟨he.eq_of_nhds,by simpa only [hid] using he.deriv_eq,
    by simpa only [hid] using he.deriv.deriv_eq⟩

theorem bump_unit : deriv (deriv bump) 0 = 1 := by
  have he : deriv bump =ᶠ[𝓝 (0:ℝ)] (fun x => x) := by
    have hu : bump =ᶠ[𝓝 (0:ℝ)] (fun r => r ^ 2 / 2) := by
      have hc : Continuous (fun r : ℝ => 2 * (1-r^2)) := by fun_prop
      have hw : {r : ℝ | 1 < 2 * (1-r^2)} ∈ 𝓝 (0:ℝ) :=
        (isOpen_lt (continuous_const (y := (1:ℝ))) hc).mem_nhds (by norm_num)
      filter_upwards [hw] with r hr
      have hh : 1 ≤ 2*(1-r^2) := le_of_lt hr
      rw [bump,smoothTransition.one_of_one_le hh,mul_one]
    filter_upwards [hu.deriv] with r hr
    rw [hr]
    apply HasDerivAt.deriv
    apply (((hasDerivAt_id' r).pow 2).div_const 2).congr_deriv
    norm_num
  exact he.deriv_eq.trans (hasDerivAt_id' (0:ℝ)).deriv

theorem bump_control : ∃ M : ℝ, 0 < M ∧ (∀ t, |deriv bump t| ≤ M) ∧
    Integrable (fun t => deriv (deriv bump) t ^ 2) := by
  have h₁ := (contDiff_infty_iff_deriv.mp bump_smooth).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    h₁.continuous.continuousOn
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),?_,?_⟩
  · intro t
    rcases le_or_gt |t| 1 with ht | ht
    · exact (Real.norm_eq_abs _ ▸ hM t (abs_le.mp ht) : |deriv bump t| ≤ M).trans (le_max_left _ _)
    · rw [(bump_far ht).2.1,abs_zero]
      exact zero_le_one.trans (le_max_right _ _)
  · apply (h₂.continuous.pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    intro t ht
    apply abs_le.mp
    by_contra! h
    exact ht (by simp [(bump_far h).2.2])

def clockMap (δ t : ℝ) := t + δ * bump t

def rate (δ t : ℝ) := 1 + δ * deriv bump t

def amplitude (δ t : ℝ) := -(δ * deriv (deriv bump) t) / (2 * rate δ t)

theorem compact_chart {δ : ℝ} (hp : ∀ t, 0 < rate δ t) :
    Chart (clockMap δ) (fun t => √(rate δ t)) (amplitude δ) := by
  have h₁ := (contDiff_infty_iff_deriv.mp bump_smooth).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have hr : ContDiff ℝ ∞ (rate δ) := contDiff_const.add (contDiff_const.mul h₁)
  have he : ContDiff ℝ ∞ (amplitude δ) :=
    (contDiff_const.mul h₂).neg.div (contDiff_const.mul hr)
      (fun t => (mul_pos (by norm_num : (0:ℝ) < 2) (hp t)).ne')
  refine ⟨contDiff_id.add (contDiff_const.mul bump_smooth),hr.sqrt (fun t => (hp t).ne'),
    he,fun t => Real.sqrt_pos.mpr (hp t),?_,?_⟩
  · intro t
    rw [Real.sq_sqrt (hp t).le]
    exact (hasDerivAt_id' t).add
      ((bump_smooth.differentiable (by simp) t).hasDerivAt.const_mul δ)
  · intro t
    have hv : HasDerivAt (rate δ) (δ * deriv (deriv bump) t) t :=
      ((h₁.differentiable (by simp) t).hasDerivAt.const_mul δ).const_add 1
    apply (hv.sqrt (hp t).ne').congr_deriv
    have hρ := (Real.sqrt_pos.mpr (hp t)).ne'
    have hq := (hp t).ne'
    unfold amplitude
    field_simp
    rw [Real.sq_sqrt (hp t).le]

theorem compact_chart_far (δ : ℝ) {t : ℝ} (ht : 1 < |t|) :
    clockMap δ t = t ∧ √(rate δ t) = 1 ∧ amplitude δ t = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := bump_far ht
  simp [clockMap,rate,amplitude,h₀,h₁,h₂]

end Gravity.Plane.Conformal
