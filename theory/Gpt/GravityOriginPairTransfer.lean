import Gpt.GravityAuditOriginExact

/-!
The lower limit of an arbitrary bounded sequence of left endpoint values
survives integration, up to the exact total action. This permits zeros of
the lower limit without requiring convergence to zero.
-/
noncomputable section
namespace Gravity.Origin

open MeasureTheory Set Filter Parallel
open scoped ContDiff Topology

variable {θ Q R : ℝ → ℝ} {a b d m : ℝ}

/-- The observable has extended-real values. The prescribed endpoint process
has an ordinary bounded real lower limit. -/
theorem schedule_liminf (h : Optical m θ Q R) (hi : Integrable Q)
    (he : (∫ t, Q t) = -b) (hz : ∀ t ≥ 2, θ t = 0)
    (x : ℝ) (w : ℕ → ℝ) (hw : ∀ i, w i ∈ Icc 0 d)
    (hs : ∀ᶠ i in atTop, θ (-(center i - x)) = w i) :
    liminf (fun p : ℝ × ℝ => (cut R p.1 p.2 : EReal)) (cutFilter (translated schedule x)) =
      ((liminf w atTop + b : ℝ) : EReal) := by
  let l := liminf w atTop
  have hc : IsCoboundedUnder (· ≥ ·) atTop w :=
    isCoboundedUnder_ge_of_le _ (fun i => (hw i).2)
  have hl : IsBoundedUnder (· ≥ ·) atTop w := ⟨0,show ∀ᶠ i in atTop, 0 ≤ w i from Eventually.of_forall fun i => (hw i).1⟩
  have ht := gain_limit (Γ := translated schedule x) hi he 0
  rw [zero_add] at ht
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨y,h₁,h₂⟩ := EReal.exists_between_coe_real hlt
    have hy : l+b < y := EReal.coe_lt_coe_iff.mp h₁
    obtain ⟨z,hz₁,hz₂⟩ := exists_between (show l < y-b by linarith)
    have hg : (b:EReal) < ((y-z:ℝ):EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    have hf := (schedule_eventually (P := fun p => 2 ≤ p.1 ∧ 2 ≤ p.2) x).mp (ends_far 2)
    have hm := (schedule_eventually (P := fun p => (y:EReal) < (cut R p.1 p.2 : EReal)) x).mp
      (eventually_lt_of_lt_liminf h₂)
    have hn := (schedule_eventually
      (P := fun p => ((0 - cut Q p.1 p.2:ℝ):EReal) < ((y-z:ℝ):EReal)) x).mp
      (ht.eventually (gt_mem_nhds hg))
    apply (not_le.mpr hz₁)
    refine le_liminf_of_le hc ?_
    filter_upwards [hs,hf,hm,hn] with i hθ hv hi₁ hi₂
    have hu := EReal.coe_lt_coe_iff.mp hi₁
    have hv' := EReal.coe_lt_coe_iff.mp hi₂
    rw [h.cut_formula,hθ,hz _ hv.2] at hu
    linarith
  · by_contra! hlt
    obtain ⟨y,h₁,h₂⟩ := EReal.exists_between_coe_real hlt
    have hy : y < l+b := EReal.coe_lt_coe_iff.mp h₂
    have hm := eventually_lt_of_lt_liminf (show y-b < l by linarith) hl
    have hf := (schedule_eventually (P := fun p => 2 ≤ p.1 ∧ 2 ≤ p.2) x).mp (ends_far 2)
    apply (not_le.mpr h₁)
    refine le_liminf_of_le (h := (schedule_eventually x).mpr ?_)
    filter_upwards [hs,hf,hm] with i hθ hv hli
    have hh := cut_bound hi h.nonneg (u := center i - x) (v := center i + x)
      (by linarith [hv.1]) (by linarith [hv.2])
    rw [he] at hh
    rw [h.cut_formula,hθ,hz _ hv.2,EReal.coe_le_coe_iff]
    linarith

/-- Calibrate any bounded smooth selector, preserving the whole left tail. -/
theorem compensate {f : ℝ → ℝ} (fd : ContDiff ℝ ∞ f)
    (fi : Integrable (fun t => f t ^ 2)) (fr : ∀ t, f t ∈ Icc (0:ℝ) 1)
    (fz : ∀ t ≤ 0, f t = 0) (fo : f 1 = 1) (hd : 0 < d)
    (ft : (∫ t, f t ^ 2) < -b/d^2) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Integrable (isoQ 1 θ) ∧ (∫ t, isoQ 1 θ t) = -b ∧
      θ (-1) = d ∧ (∀ t ≥ 2, θ t = 0) ∧
      (∀ t ≥ 0, θ (-t) = d * f t) ∧ θ 0 = 0 ∧ 0 < θ 1 := by
  let g := fun t => f t * f (2-t)
  have gd : ContDiff ℝ ∞ g := fd.mul (fd.comp (contDiff_const.sub contDiff_id))
  have g0 (t : ℝ) (ht : t ≤ 0) : g t = 0 := by simp [g,fz t ht]
  have g2 (t : ℝ) (ht : 2 ≤ t) : g t = 0 := by simp [g,fz (2-t) (by linarith)]
  have gi : Integrable (fun t => g t ^ 2) := by
    refine fi.mono' (gd.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold g
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [(fr (2-t)).1,(fr (2-t)).2])
  let J := ∫ t, g t ^ 2
  have hj : 0 < J :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1) (gd.continuous.pow 2) gi
      (fun _ => sq_nonneg _) (by norm_num [g,fo])
  let L := ∫ t, f t ^ 2
  have hl : 0 < -b - d^2 * L := by
    have hh : L * d^2 < -b := (lt_div_iff₀ (pow_pos hd _)).mp ft
    linarith
  let p := Real.sqrt ((-b - d^2 * L)/J)
  have hp : p^2 * J = -b - d^2 * L := by
    rw [show p^2 = _ from Real.sq_sqrt (div_pos hl hj).le,div_mul_cancel₀ _ hj.ne']
  let θ := fun t => d * f (-t) + p * g t
  have ht : ContDiff ℝ ∞ θ :=
    (contDiff_const.mul (fd.comp contDiff_id.neg)).add (contDiff_const.mul gd)
  have hs : isoQ 1 θ = fun t => d^2 * f (-t)^2 + p^2 * g t ^ 2 := by
    funext t
    rcases le_total t 0 with h | h
    · simp [isoQ,θ,g0 t h,mul_pow]
    · simp [isoQ,θ,fz (-t) (neg_nonpos.mpr h),mul_pow]
  have hf : Integrable (fun t => d^2 * f (-t)^2) := fi.comp_neg.const_mul _
  have hg : Integrable (fun t => p^2 * g t ^ 2) := gi.const_mul _
  have hleft (t : ℝ) (ht' : 0 ≤ t) : θ (-t) = d * f t := by
    simp [θ,g0 (-t) (neg_nonpos.mpr ht')]
  refine ⟨θ,ht,by rw [hs]; exact hf.add hg,?_,?_,?_,hleft,?_,?_⟩
  · rw [hs,integral_add hf hg,integral_const_mul,integral_const_mul,
        integral_neg_eq_self (fun t => f t ^ 2) volume]
    change d^2 * L + p^2 * J = -b
    linarith
  · rw [hleft 1 zero_le_one,fo,mul_one]
  · intro t h
    simp [θ,g2 t h,fz (-t) (by linarith)]
  · simp [θ,fz 0 le_rfl,g0 0 le_rfl]
  · have hp' : 0 < p := Real.sqrt_pos.mpr (div_pos hl hj)
    simpa [θ,g,fz (-1) (by norm_num),fo,show (2:ℝ)-1 = 1 by norm_num] using hp'

/-- The compensating term gives a strictly negative finite cut. -/
theorem compensation_cut (ht : ContDiff ℝ ∞ θ)
    (h₀ : θ 0 = 0) (h₁ : 0 < θ 1) (h₂ : θ 2 = 0) :
    cut (isoR 1 θ) 0 2 < 0 := by
  have h := shear_free zero_lt_one ht
  have hp : 0 < cut (isoQ 1 θ) 0 2 := by
    refine intervalIntegral.integral_pos (by norm_num) h.bulk.continuousOn
      (fun t _ => h.nonneg t) ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    simpa [isoQ] using pow_pos h₁ 2
  rw [h.cut_formula,neg_zero,h₀,h₂]
  linarith

end Gravity.Origin
