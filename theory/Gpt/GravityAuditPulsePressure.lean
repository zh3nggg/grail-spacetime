import Gpt.GravityAuditPulseAngles
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
A nonzero constant time column in a thin strip also forces a linear
late-band cost. The radial boundary term has fixed sign. It cannot be
bounded by the mass of the strip alone, since it differentiates the
radial cutoff. Instead, time-column conservation transfers its full
size to a bounded integral over the timelike velocity ball.
-/

noncomputable section
namespace Gravity.QEI.Flux.Virial.Pressure
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {n v : Vel} {a : ℝ → ℝ} {b : Vel → ℝ}
variable {t σ c s r N U A G δ P R : ℝ}

private lemma radial (hd : 0 < δ) : Radial (H δ) (fun v => -2 * K δ v) := by
  refine ⟨H_smooth δ,H_compact hd,?_⟩
  intro v i
  rw [dx,H_gradient,show velDot v (Pi.single i (1:ℝ)) = v i by
    simp [velDot,Pi.single_apply,mul_ite]]

private def profile (t : ℝ) := η 1 (8*t-6)

private lemma profile_smooth : ContDiff ℝ 1 profile :=
  (η_smooth 1).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma profile_on (ht : profile t ≠ 0) : 1/2 < t ∧ t < 1 := by
  have he : |8*t-6| < 2*1 := lt_of_not_ge (fun hh => ht (η_off one_pos hh))
  constructor <;> linarith [(abs_lt.mp he).1,(abs_lt.mp he).2]

private lemma profile_compact : HasCompactSupport profile := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1/2) (b := 1))
  intro t ht
  exact ⟨(profile_on ht).1.le,(profile_on ht).2.le⟩

private lemma profile_mass : 0 < ∫ t : ℝ, profile t := by
  apply profile_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    profile_compact (fun _ => η_pos _ _) (x:=3/4)
  exact (η_core one_pos (t:=8*(3/4)-6) (by norm_num)).trans_ne one_ne_zero

private def clock (σ U t : ℝ) := profile (σ/U*t)

private lemma clock_smooth : ContDiff ℝ 1 (clock σ U) :=
  profile_smooth.comp (contDiff_const.mul contDiff_id)

private lemma clock_on (hσ : |σ| = 1) (hU : 0 < U) (ht : clock σ U t ≠ 0) :
    U/4 < |t| ∧ |t| < U ∧ 0 < σ*t := by
  obtain ⟨h₁,h₂⟩ := profile_on (t:=σ/U*t) ht
  have he : |t|/U = σ/U*t := by
    conv_rhs => rw [← abs_of_pos (by linarith : 0 < σ/U*t),abs_mul,abs_div,hσ,abs_of_pos hU]
    ring
  have h₃ : U/2 < |t| := by
    rw [← he] at h₁
    linarith [(lt_div_iff₀ hU).mp h₁]
  rw [← he] at h₂
  rw [div_mul_eq_mul_div] at h₁
  exact ⟨by linarith,by linarith [(div_lt_iff₀ hU).mp h₂],
    by linarith [(lt_div_iff₀ hU).mp h₁]⟩

private lemma clock_compact (hσ : |σ| = 1) (hU : 0 < U) :
    HasCompactSupport (clock σ U) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -U) (b := U))
  intro t ht
  exact abs_le.mp (clock_on hσ hU ht).2.1.le

private lemma clock_mass (hσ : |σ| = 1) (hU : 0 < U) :
    (∫ t, clock σ U t) = U * (∫ t, profile t) := by
  unfold clock
  rw [Measure.integral_comp_mul_left profile,abs_inv,abs_div,hσ,
    abs_of_pos hU,one_div,inv_inv,smul_eq_mul]

private lemma clock_cap : ∃ G : ℝ, 1 ≤ G ∧ ∀ σ U t, |ts (clock σ U) t| ≤ G := by
  have ht : HasCompactSupport (ts profile) := profile_compact.deriv.mul_left
  obtain ⟨G,hG⟩ := ht.exists_bound_of_continuousOn (ts_cont profile_smooth).continuousOn
  refine ⟨max G 1,le_max_right _ _,?_⟩
  intro σ U t
  unfold clock
  rw [ts_comp]
  dsimp only
  by_cases hh : ts profile (σ/U*t) = 0
  · rw [hh,abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  have he := hG (σ/U*t) (subset_closure hh)
  rw [Real.norm_eq_abs] at he
  exact he.trans (le_max_left _ _)

private lemma clock_flat (ht : clock σ U t = 0) : ts (clock σ U) t = 0 := by
  have hm : IsLocalMin (clock σ U) t :=
    Eventually.of_forall fun x => ht.le.trans (η_pos _ _)
  rw [ts,hm.deriv_eq_zero,mul_zero]

private lemma confined_mono (S : Tensor) (o : Pt) (hp : P ≤ R) (p : Chart) :
    confined S o P p ≤ confined S o R p := by
  by_cases hw : p ∈ window P
  · rw [confined,Set.indicator_of_mem hw,confined,Set.indicator_of_mem
      (show p ∈ window R from ⟨abs_le.mp ((abs_le.mpr hw.1).trans hp),hw.2⟩)]
  rw [confined,Set.indicator_of_notMem hw]
  exact Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _

private lemma bulk_error (S : Tensor) (o : Pt) (hb : Angular b A)
    (hg : |ts (clock σ U) t| ≤ G) (hv : a2 v < 1) (hs : |s| = 1) (δ : ℝ) :
    s * (clock σ U t * H δ v * ang S o b (t,v) +
      (2 * clock σ U t - ts (clock σ U) t) * b v * H δ v * F S o 0 0 (t,v)) ≤
      (6*A + (2+G))*gross S o (t,v) := by
  have hp : |clock σ U t| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ clock σ U t from η_pos _ _)]
    exact η_le _ _
  have hx : |H δ v| ≤ 1 := (abs_of_nonneg (H_nonneg _ _)).le.trans (H_le _ _)
  have hy : |2 * clock σ U t - ts (clock σ U) t| ≤ 2+G := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  refine (le_abs_self _).trans ?_
  rw [abs_mul,hs,one_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right
      (abs_nonneg _) hx).trans hp)).trans (ang_bound S o hb (p:=(t,v)) hv.le)
  rw [abs_mul,abs_mul,abs_mul]
  exact mul_le_mul (((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    hx).trans (mul_le_of_le_one_right (abs_nonneg _) (hb.abs_bound v))).trans hy)
    (entry_bound _ _ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans hy)

private lemma main_term (hs : Symmetric S) (hx : ColumnStrip S o n r N σ c)
    (ha : 0 < σ*t) (ht : N < |t|) (hu : |t| < U) (hb : Angular b A)
    (hn : ∀ v, a2 v ≤ 1 → b v ≠ 0 → dist v n < r)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hr : U*δ ≤ r)
    (he : s*c = |c|) (v : Vel) :
    (|c|/2) * (clock σ U t * layer b δ v) ≤
      -s * (clock σ U t * b v * (-2 * K δ v) *
        (density S o (t,v) - (1 - a2 v) * F S o 0 0 (t,v))) := by
  by_cases hb₀ : b v = 0
  · simp [layer,hb₀]
  by_cases hk : K δ v = 0
  · simp [layer,hk]
  obtain ⟨h₁,h₂⟩ := K_inside hd hk
  have hg : |t| *gap v < r := by
    have hi : gap v ≤ δ := by unfold gap; linarith
    exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right hu hd).trans_le hr)
  obtain ⟨hc,hi⟩ := hx t v ht ha h₂ (hn v h₂.le hb₀) hg
  have hz (i : Fin 3) : F S o 0 i.succ (t,v) = 0 :=
    (hs _ _ _).trans (hi i)
  have hf : density S o (t,v) = c := by
    rw [density,Fin.sum_univ_succ]
    simp [hz,hc,Y,driver_time]
  rw [hf,hc]
  calc
    _ ≤ (|c| * a2 v) * (clock σ U t * layer b δ v) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg c])
        (mul_nonneg (η_pos _ _) (layer_pos hb hd _))
    _ = _ := by rw [← he,layer]; ring


private lemma combined (hs : Symmetric S) (hx : ColumnStrip S o n r N σ c)
    (hσ : |σ| = 1) (hU : 0 < U) (hu : N ≤ U/4) (hb : Angular b A)
    (hn : ∀ v, a2 v ≤ 1 → b v ≠ 0 → dist v n < r)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hr : U*δ ≤ r)
    (he : s*c = |c|) (hs' : |s| = 1) (hg : 1 ≤ G)
    (hc : ∀ t, |ts (clock σ U) t| ≤ G) (p : Chart) :
    (|c|/2) * (clock σ U p.1 * layer b δ p.2) ≤
      -s * column S o 0 (wt (clock σ U) b (H δ)) p +
        (6*A + (2+G))*(confined S o U p - confined S o (U/4) p) := by
  rcases p with ⟨t,v⟩
  have hm : 0 ≤ (6*A + (2+G))*(confined S o U (t,v) - confined S o (U/4) (t,v)) :=
    mul_nonneg (by linarith [hb.cap]) (sub_nonneg.mpr (confined_mono S o (by linarith) _))
  rw [wt_column hs o clock_smooth hb.smooth (radial hd)]
  dsimp only
  by_cases ht : clock σ U t = 0
  · simpa only [ht,clock_flat ht,zero_mul,mul_zero,sub_zero,add_zero,zero_add] using hm
  by_cases hv : a2 v < 1
  · obtain ⟨h₁,h₂,h₃⟩ := clock_on hσ hU ht
    have hc₁ : (t,v) ∈ window U := ⟨abs_le.mp h₂.le,hv⟩
    have hc₂ : (t,v) ∉ window (U/4) := fun h => h₁.not_ge (abs_le.mpr h.1)
    rw [confined,Set.indicator_of_mem hc₁,confined,Set.indicator_of_notMem hc₂,sub_zero]
    have h₄ := main_term hs hx h₃ (hu.trans_lt h₁) h₂ hb hn hd hd' hr he v
    have h₅ := bulk_error S o hb (hc t) hv hs' δ
    linarith only [h₄,h₅]
  have h₁ := H_off hd (not_lt.mp hv)
  have h₂ := K_off hd (not_lt.mp hv)
  simpa only [layer,h₁,h₂,zero_mul,mul_zero,add_zero,zero_add] using hm

private lemma integrated (h : C1 S) (hcons : Conserved S) (hs : Symmetric S)
    (hx : ColumnStrip S o n r N σ c)
    (hσ : |σ| = 1) (hU : 0 < U) (hu : N ≤ U/4) (hb : Angular b A)
    (hn : ∀ v, a2 v ≤ 1 → b v ≠ 0 → dist v n < r)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hr : U*δ ≤ r)
    (he : s*c = |c|) (hs' : |s| = 1) (hg : 1 ≤ G)
    (hc : ∀ t, |ts (clock σ U) t| ≤ G) :
    (|c|/2) * ((U * ∫ t : ℝ, profile t) * (∫ v, layer b δ v)) ≤
      (6*A+(2+G)) * (volumeCost S o U - volumeCost S o (U/4)) := by
  have hi := column_zero h hcons o 0 (wt_reg clock_smooth hb.smooth (radial hd))
    (wt_cpt (clock_compact hσ hU) b (radial hd))
  have hl : Integrable (fun p : Chart => clock σ U p.1 * layer b δ p.2) :=
    (clock_smooth.continuous.integrable_of_hasCompactSupport
    (clock_compact hσ hU)).mul_prod (layer_int hb hd)
  have hdif := (confined_int h o U).sub (confined_int h o (U/4))
  have h₁ := hi.1.const_mul (-s)
  have h₂ := hdif.const_mul (6*A+(2+G))
  have hh := integral_mono (hl.const_mul (|c|/2)) (h₁.add h₂)
    (combined hs hx hσ hU hu hb hn hd hd' hr he hs' hg hc)
  have hp : (∫ p : Chart, clock σ U p.1 * layer b δ p.2) =
      (∫ t, clock σ U t) * (∫ v, layer b δ v) :=
    integral_prod_mul (μ:=volume) (ν:=volume) (clock σ U) (layer b δ)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,hp,clock_mass hσ hU,integral_add h₁ h₂,integral_const_mul,
    hi.2,mul_zero,zero_add,integral_const_mul] at hh
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (confined_int h o U) (confined_int h o (U/4)),
    confined_mass h,confined_mass h] at hh
  exact hh

/-- No null sign, observer energy or vanishing trace is used for this branch. -/
theorem column_band (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (hn : a2 n = 1) (hr : 0 < r) (hσ : |σ| = 1) (hc' : c ≠ 0)
    (hx : ColumnStrip S o n r N σ c) : BandFloor S o := by
  let a := max 1 (2/r^2)
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have he : 2 ≤ a*r^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  obtain ⟨C,hC,hb⟩ := slope_cap
  have hA := cap_angular hn ha hC hb
  obtain ⟨m,hm,d,hd,hi⟩ := layer_mass hn ha hA
  obtain ⟨G,hG,hg⟩ := clock_cap
  have ht := profile_mass
  let s := |c| / c
  have h₁ : s*c = |c| := div_mul_cancel₀ _ hc'
  have h₂ : |s| = 1 := by unfold s; rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hc')]
  let B := 6*(a*C)+(2+G)
  have hB : 0 < B := by unfold B; linarith [hA.cap]
  refine ⟨(|c|/2)*(∫ t, profile t)*m/B,1/4,by positivity,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (4*N)] with U hU hU'
  let δ := min d (min (1/2) (r/U))
  have hδ : 0 < δ := lt_min hd (lt_min (by norm_num) (div_pos hr hU))
  have hδ' : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hu : U*δ ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hU).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hl := integrated h hc hs hx hσ hU (by linarith) hA
    (fun _ hv hx' => cap_near hn ha' hr he hv hx') hδ hδ' hu h₁ h₂ hG (hg σ U)
  rw [show (1:ℝ)/4*U = U/4 by ring,div_mul_eq_mul_div,div_le_iff₀ hB,mul_comm _ B]
  apply le_trans _ hl
  calc
    _ = (|c|/2) * ((U * ∫ t, profile t) * m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hi _ hδ (min_le_left _ _)) (mul_pos hU ht).le) (by positivity)

#print axioms column_band

end Gravity.QEI.Flux.Virial.Pressure
