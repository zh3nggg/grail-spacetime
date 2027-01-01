import Gpt.GravityLimit
import Gpt.GravityAuditCofinal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact ordinary cut limits at constant endpoint gains. -/
noncomputable section
namespace Gravity.Origin
open MeasureTheory Set Filter Parallel
open scoped ContDiff Topology

variable {Γ : ℝ → ℝ → Prop} {θ Q R : ℝ → ℝ} {a b d m : ℝ}

theorem cut_bound (hi : Integrable Q) (hp : ∀ t, 0 ≤ Q t) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cut Q u v ≤ ∫ t, Q t := by
  unfold cut
  rw [intervalIntegral.integral_of_le (by linarith : -u ≤ v)]
  exact setIntegral_le_integral hi (Eventually.of_forall hp)

theorem deficit_integrable (hi : Integrable Q) (hp : ∀ t, 0 ≤ Q t) :
    deficit Q = ((-(∫ t, Q t) : ℝ) : EReal) := by
  have ht : Tendsto (fun r : ℝ => cost Q r) atTop (𝓝 (∫ t, Q t)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  apply le_antisymm
  · have hl : Tendsto (fun r : ℝ => ((-cost Q r : ℝ) : EReal)) atTop
        (𝓝 ((-(∫ t, Q t) : ℝ) : EReal)) := EReal.tendsto_coe.mpr ht.neg
    exact ge_of_tendsto hl ((eventually_ge_atTop (0:ℝ)).mono fun _ hr => deficit_le _ hr)
  · refine le_iInf fun r => EReal.coe_le_coe_iff.mpr (neg_le_neg ?_)
    exact cut_bound hi hp r.property r.property

theorem ends_far (a : ℝ) : ∀ᶠ p in cutFilter Γ, a ≤ p.1 ∧ a ≤ p.2 :=
  cut_eventually.mpr ⟨a,fun _ _ hp => hp.2⟩

theorem gain_limit (hi : Integrable Q) (he : (∫ t, Q t) = -b) (d : ℝ) :
    Tendsto (fun p : ℝ × ℝ => ((d - cut Q p.1 p.2 : ℝ) : EReal)) (cutFilter Γ)
      (𝓝 ((d+b:ℝ):EReal)) := by
  have : (cutFilter Γ).IsCountablyGenerated := by unfold cutFilter; infer_instance
  have hu : Tendsto (fun p : ℝ × ℝ => -p.1) (cutFilter Γ) atBot := by
    refine tendsto_atBot.2 fun r => ?_
    exact (ends_far (-r)).mono fun p h => by linarith [h.1]
  have hv : Tendsto (fun p : ℝ × ℝ => p.2) (cutFilter Γ) atTop :=
    tendsto_atTop.2 fun r => (ends_far r).mono fun _ h => h.2
  have ht : Tendsto (fun p : ℝ × ℝ => cut Q p.1 p.2) (cutFilter Γ) (𝓝 (-b)) := by
    rw [← he]
    exact intervalIntegral_tendsto_integral hi hu hv
  apply EReal.tendsto_coe.mpr
  simpa only [sub_neg_eq_add] using (tendsto_const_nhds (x := d)).sub ht

theorem hit_limit (h : Optical m θ Q R) (hi : Integrable Q)
    (he : (∫ t, Q t) = -b) (hz : ∀ t ≥ 2, θ t = 0)
    (hh : ∀ᶠ p in cutFilter Γ, θ (-p.1) = a-b) :
    Tendsto (fun p : ℝ × ℝ => (cut R p.1 p.2 : EReal)) (cutFilter Γ) (𝓝 (a:EReal)) := by
  have ht := gain_limit (Γ := Γ) hi he (a-b)
  rw [sub_add_cancel] at ht
  apply ht.congr'
  filter_upwards [hh,ends_far 2] with p hp hv
  rw [h.cut_formula,hp,hz _ hv.2,sub_zero]

theorem miss_limit (h : Optical m θ Q R) (hi : Integrable Q)
    (he : (∫ t, Q t) = -b) (hz : ∀ t ≥ 2, θ t = 0)
    (hn : ∀ t ≥ 0, 0 ≤ θ (-t)) (hm : ∃ᶠ p in cutFilter Γ, θ (-p.1) = 0) :
    liminf (fun p : ℝ × ℝ => (cut R p.1 p.2 : EReal)) (cutFilter Γ) = (b:EReal) := by
  have ht := gain_limit (Γ := Γ) hi he 0
  rw [zero_add] at ht
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨p,hp,hv,hl,hr⟩ :=
      (hm.and_eventually ((ends_far 2).and ((eventually_lt_of_lt_liminf hc').and
        (ht.eventually (gt_mem_nhds hc))))).exists
    rw [h.cut_formula,hp,hz _ hv.2,sub_zero] at hl
    exact (not_lt.mpr hl.le) hr
  · refine le_liminf_of_le (h := ?_)
    filter_upwards [ends_far 2] with p hp
    have hu : 0 ≤ p.1 := by linarith [hp.1]
    have hv : 0 ≤ p.2 := by linarith [hp.2]
    have hh := cut_bound hi h.nonneg hu hv
    rw [he] at hh
    rw [h.cut_formula,hz _ hp.2,EReal.coe_le_coe_iff]
    linarith [hn _ hu]

end Gravity.Origin
