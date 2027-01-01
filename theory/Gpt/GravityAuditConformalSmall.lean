import Gpt.GravityAuditConformalBump
import Gpt.GravityAuditConformalReach

/-! A single compact phase window works for every strictly positive budget. -/
noncomputable section
namespace Gravity.Plane.Conformal
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory Real
open scoped Matrix.Norms.Operator Topology ContDiff

variable {U ρ b : ℝ → ℝ} {n : ℕ} {ε : ℝ}

def FixedOutside (U ρ b : ℝ → ℝ) : Prop :=
  ∀ t, 1 < |t| → U t = t ∧ ρ t = 1 ∧ b t = 0

theorem Chart.onto (h : Chart U ρ b) (hf : FixedOutside U ρ b) :
    Function.Surjective U := by
  apply h.smoothU.continuous.surjective
  · apply tendsto_id.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact (hf t (ht.trans_le (le_abs_self t))).1.symm
  · apply tendsto_id.congr'
    filter_upwards [eventually_lt_atBot (-1:ℝ)] with t ht
    exact (hf t ((by linarith : 1 < -t).trans_le (neg_le_abs t))).1.symm

theorem FixedOutside.point (hf : FixedOutside U ρ b) (p : Point n) (hp : 1 < |p u|) :
    mapPoint U ρ b p = p := by
  obtain ⟨hu,hr,hb⟩ := hf _ hp
  simp [mapPoint,hu,hr,hb,co_trans]

theorem FixedOutside.tidal (hf : FixedOutside U ρ b) (n : ℕ) {t : ℝ} (ht : 1 < |t|) :
    tide n b t = 0 := by
  have he : b =ᶠ[𝓝 t] (fun _ => 0) := by
    have hw : {r : ℝ | 1 < |r|} ∈ 𝓝 t :=
      (isOpen_lt (continuous_const (y := (1:ℝ))) continuous_id'.abs).mem_nhds ht
    filter_upwards [hw] with r hr
    exact (hf r hr).2.2
  have hv : deriv b t = 0 := he.deriv_eq.trans (hasDerivAt_const _ _).deriv
  simp [tide,isoR,isoQ,hv,(hf _ ht).2.2]

theorem small_chart (he : 0 < ε) :
    ∃ U ρ b, Chart U ρ b ∧ FixedOutside U ρ b ∧ Integrable (isoQ 1 b) ∧
      0 < (∫ t, isoQ 1 b t) ∧ (∫ t, isoQ 1 b t) < ε := by
  obtain ⟨M,hM,hm,hi⟩ := bump_control
  let L := ∫ t, deriv (deriv bump) t ^ 2
  have hl : 0 ≤ L := integral_nonneg fun t => sq_nonneg _
  let δ := min (1 / (2 * M)) (min 1 (ε / (L+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : δ * (L+1) ≤ ε :=
    (le_div_iff₀ (by linarith : 0 < L+1)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hd₃ : δ * (2*M) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2*M)).mp (min_le_left _ _)
  have hr (t : ℝ) : 1 ≤ 2 * rate δ t := by
    unfold rate
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hm t)).1 hd.le
    linarith
  have hp (t : ℝ) : 0 < rate δ t := by linarith [hr t]
  have hc := compact_chart hp
  let F (t : ℝ) := δ^2 * deriv (deriv bump) t ^ 2
  have hfi : Integrable F := hi.const_mul (δ^2)
  have hq : Continuous (isoQ 1 (amplitude δ)) :=
    (hc.smoothb.continuous.pow 2).div_const _
  have hn (t : ℝ) : 0 ≤ isoQ 1 (amplitude δ) t := by simp [isoQ,sq_nonneg]
  have hle (t : ℝ) : isoQ 1 (amplitude δ) t ≤ F t := by
    simp only [isoQ,amplitude,div_one,div_pow,neg_sq,mul_pow,F]
    exact div_le_self (by positivity) (by rw [← mul_pow]; exact one_le_pow₀ (hr t))
  have hqi : Integrable (isoQ 1 (amplitude δ)) := by
    apply hfi.mono' hq.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]
      exact hle t
  refine ⟨_,_,_,hc,fun _ ht => compact_chart_far δ ht,hqi,?_,?_⟩
  · apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) hq hqi hn
    simp [isoQ,amplitude,bump_unit,hd.ne',(hp 0).ne']
  · apply lt_of_le_of_lt (integral_mono hqi hfi hle)
    unfold F
    rw [integral_const_mul]
    change δ^2 * L < ε
    have hδ : δ^2 ≤ δ := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hδ hl]

end Gravity.Plane.Conformal
