import Gpt.GravityUnitPulse
import Gpt.GravityWitness

/-!
A compact Riccati pulse can simultaneously have small amplitude
and arbitrarily small absolute integrated curvature. The ordinary
signed integral is strictly negative.
-/
noncomputable section
namespace Gravity.Tube
open Set Filter MeasureTheory
open scoped Topology ContDiff

theorem pulse_price {ε Λ : ℝ} (he : 0 < ε) (hl : 0 < Λ) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, 2 ≤ |t| → b t = 0) ∧
      (∀ t, |b t| ≤ Λ) ∧ (∀ t, 2 < |t| → isoR 1 b t = 0) ∧
      (∫ t, |isoR 1 b t|) ≤ ε ∧ (∫ t, isoR 1 b t) < 0 := by
  obtain ⟨f,hf,hz,hm⟩ := unit_pulse
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2))
    exact fun t ht => abs_le.mp (le_of_not_gt (fun h => ht (hz t h.le)))
  have h₁ : Integrable (fun t => |deriv f t|) :=
    ((hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv).abs
  have h₂ : Integrable (fun t => f t ^ 2) := by
    simp only [sq]
    exact (hf.continuous.mul hf.continuous).integrable_of_hasCompactSupport
      (hc.mul_right (f' := f))
  let q (t : ℝ) := |deriv f t| + f t ^ 2
  have hi : Integrable q := h₁.add h₂
  let L := ∫ t, q t
  have hL : 0 ≤ L := integral_nonneg fun t => by unfold q; positivity
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hf.continuous.abs.continuousOn (s := Icc (-2:ℝ) 2))).bddAbove
  let m := max M 1
  have hm' : 0 < m := zero_lt_one.trans_le (le_max_right _ _)
  let d := min 1 (min (ε/(L+1)) (Λ/m))
  have hd : 0 < d := by unfold d; positivity
  have h₃ : d ≤ 1 := min_le_left _ _
  have h₄ : d * (L+1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have h₅ : d * m ≤ Λ :=
    (le_div_iff₀ hm').mp ((min_le_right _ _).trans (min_le_right _ _))
  let b (t : ℝ) := d*f t
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul hf
  have hbz (t : ℝ) (ht : 2 ≤ |t|) : b t = 0 := by simp [b,hz t ht]
  have hρ (t : ℝ) (ht : 2 < |t|) : isoR 1 b t = 0 := by
    have hh : b =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [(isOpen_lt (continuous_const (y := (2:ℝ))) continuous_id'.abs).mem_nhds ht]
        with z hz'
      exact hbz z (le_of_lt hz')
    have hv : deriv b t = 0 := hh.deriv_eq.trans (hasDerivAt_const _ _).deriv
    simp [isoR,isoQ,hv,hbz t ht.le]
  refine ⟨b,hb,hbz,?_,hρ,?_,?_⟩
  · intro t
    rcases le_or_gt 2 |t| with ht|ht
    · rw [hbz t ht,abs_zero]
      exact hl.le
    have hx : |f t| ≤ m :=
      (hM (mem_image_of_mem (fun z => |f z|) (abs_le.mp ht.le))).trans (le_max_left _ _)
    rw [show b t = d*f t from rfl,abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left hx hd.le).trans h₅
  · have hh (t : ℝ) : |isoR 1 b t| ≤ d*q t := by
      have hh : deriv b t = d*deriv f t :=
        ((hf.differentiable (by simp) t).hasDerivAt.const_mul d).deriv
      rw [isoR,abs_neg,hh,isoQ,div_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos hd,abs_of_nonneg (sq_nonneg (b t))]
      unfold b q
      rw [mul_pow,mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by nlinarith : d^2 ≤ d) (sq_nonneg _))
    have hj : Integrable (fun t => |isoR 1 b t|) := by
      apply (hi.const_mul d).mono' (shear_free zero_lt_one hb).ric.abs.aestronglyMeasurable
      exact Eventually.of_forall fun t => by simpa using hh t
    have hbound := integral_mono hj (hi.const_mul d) hh
    rw [integral_const_mul] at hbound
    exact hbound.trans (by change d * L ≤ ε;linarith)
  · have hi' : cut (isoR 1 b) 3 3 = ∫ t, isoR 1 b t := by
      rw [cut,intervalIntegral.integral_of_le (by norm_num : -(3:ℝ) ≤ 3)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      apply hρ
      by_contra! hle
      exact ht ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
    have hq : cut (isoQ 1 b) 3 3 = d^2 := by
      simp only [cut,isoQ,b,div_one,mul_pow]
      rw [intervalIntegral.integral_const_mul]
      change d^2 * cost (fun t => f t ^ 2) 3 = d^2
      rw [hm 3 (by norm_num),mul_one]
    rw [← hi',(shear_free zero_lt_one hb).cut_formula,hq,
      hbz (-3) (by norm_num),hbz 3 (by norm_num)]
    linarith [sq_pos_of_pos hd]

end Gravity.Tube
