import Gpt.GravityAuditVirial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The trace term in the shell identity has a sign. With signature
(-,+,+,+), only the negative part of the trace can pay for a deficit
in the null average. Its integral is needed only in a thin speed layer.
-/
noncomputable section
namespace Gravity.QEI.Flux.Virial
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R ε κ : ℝ}
variable {a : ℝ → ℝ} {b c u : Vel → ℝ} {A B L G : ℝ}

def skew (S : Tensor) (o : Pt) (p : Chart) :=
  F S o 0 0 p - ∑ i : Fin 3, F S o i.succ i.succ p

def deficit (S : Tensor) (o : Pt) (p : Chart) := max (skew S o p) 0

def skin (U α : ℝ) := window U ∩ {p : Chart | gap p.2 < α}

def leak (S : Tensor) (o : Pt) (U α : ℝ) := (skin U α).indicator (deficit S o)

def charge (S : Tensor) (o : Pt) (κ U : ℝ) := ∫ p, leak S o U (4*κ/U) p

def Charged (S : Tensor) (o : Pt) (κ : ℝ) :=
  ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ U in atTop,
    c ≤ D * volumeCost S o U / U + charge S o κ U

theorem deficit_cont (h : C1 S) (o : Pt) : Continuous (deficit S o) :=
  ((h.pull o 0 0).continuous.sub (continuous_finsetSum _ (fun i _ =>
    (h.pull o i.succ i.succ).continuous))).max continuous_const

theorem skin_meas (U α : ℝ) : MeasurableSet (skin U α) :=
  (measurableSet_Icc.prod (isOpen_lt a2_cont continuous_const).measurableSet).inter
    (isOpen_lt (gap_reg.continuous.comp continuous_snd) continuous_const).measurableSet

theorem skin_subset (U α : ℝ) : skin U α ⊆ Icc (-U) U ×ˢ {v | a2 v ≤ 1} :=
  fun _ h => ⟨h.1.1,(show _ < (1:ℝ) from h.1.2).le⟩

theorem leak_int (h : C1 S) (o : Pt) (U α : ℝ) : Integrable (leak S o U α) :=
  (((deficit_cont h o).continuousOn.integrableOn_compact
    (isCompact_Icc.prod unit_ball)).mono_set (skin_subset U α)).integrable_indicator (skin_meas _ _)

theorem leak_pos (S : Tensor) (o : Pt) (U α : ℝ) (p : Chart) : 0 ≤ leak S o U α p :=
  Set.indicator_nonneg (fun _ _ => le_max_right _ _) _

private lemma trace_signed (S : Tensor) (o : Pt) (p : Chart) :
    correction S o p = density S o p - skew S o p := by
  rw [density,Fin.sum_univ_succ]
  simp only [Y,driver_time,driver_space,mul_one,correction,stream,Finset.sum_add_distrib,skew]
  have hi : (∑ i : Fin 3, V i p * F S o 0 i.succ p) = (∑ i : Fin 3, F S o 0 i.succ p * p.2 i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hi]
  ring

private lemma budget_signed (S : Tensor) (o : Pt) (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hu : Radial c u) (p : Chart) :
    budget S o (wt a b c) p =
      a p.1 * c p.2 * cross S o b p +
      a p.1 * b p.2 * u p.2 * (W S o p - (1 - a2 p.2) * density S o p) +
      (3 * a p.1 - ts a p.1) * b p.2 * c p.2 * density S o p -
      a p.1 * b p.2 * c p.2 * skew S o p := by
  rw [budget,wt_part ha hb hu p (fun i => J S o i p),radial,trace_signed,wt_time ha hb hu]
  unfold wt cross dx
  ring

set_option maxHeartbeats 600000 in
theorem signed_cancellation (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (o : Pt) (ha : ContDiff ℝ 1 a) (ht : ContDiff ℝ 1 (ts a))
    (hk : HasCompactSupport a) (hb : ContDiff ℝ 1 b) (hd : ∀ j, ContDiff ℝ 1 (dx b j))
    {l q k : Vel → ℝ} (hl : Radial l q) (hq : Radial q k) :
    balanced (fun z => a z.1 * b z.2 * k z.2 * W S o z -
      (remnant S o a b l q k z + a z.1 * b z.2 * q z.2 * skew S o z)) := by
  have htk : HasCompactSupport (ts a) := hk.deriv.mul_left
  have h₀ : balanced (budget S o (wt a b q)) :=
    budget_zero h hc o (wt_reg ha hb hq) (wt_cpt hk b hq)
  have h₁ := column_zero h hc o 0 (wt_reg ha hb hq.gapmul) (wt_cpt hk b hq.gapmul)
  have h₂ := column_zero h hc o 0 (wt_reg ht hb hl) (wt_cpt htk b hl)
  have h₃ := column_zero h hc o 0 (wt_reg ha hb hl) (wt_cpt hk b hl)
  have h₄ := balanced.total (fun i => Q_zero h hc hs o i (wt_reg ha (hd i) hl)
    (wt_cpt hk _ hl))
  convert (((h₀.plus h₁).plus h₂).minus h₃).minus h₄ using 1
  funext z
  rw [budget_signed S o ha hb hq,wt_column hs o ha hb hq.gapmul,
    wt_column hs o ht hb hl,wt_column hs o ha hb hl,wt_Q hs o ha hd hl]
  unfold remnant withGap gap
  ring



private lemma mid_sign (hd : 0 < δ) (he : δ ≤ ε) (v : Vel) :
    0 ≤ -mid δ ε v ∧ -mid δ ε v ≤ 1/2 := by
  have hh : 0 ≤ spread δ ε (gap v) := by
    rcases le_or_gt (gap v) 0 with h|h
    · exact (spread_out hd he (Or.inl h)).ge
    have hi : (gap v-ε)/ε ≤ gap v/δ := by
      apply (div_le_div_of_nonneg_right (sub_le_self _ (hd.le.trans he)) (hd.trans_le he).le).trans
      exact div_le_div_of_nonneg_left h.le hd he
    exact div_nonneg (sub_nonneg.mpr (Real.smoothTransition.monotone hi)) (by norm_num)
  have hi := (abs_le.mp (spread_bound δ ε (gap v))).2
  unfold mid
  constructor <;> linarith

theorem signed_bound (S : Tensor) (o : Pt) (hb : Angular b A)
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) (p : Chart) :
    -(1/2) * leak S o (2*R) (2*ε) p ≤
      η R p.1 * b p.2 * mid δ ε p.2 * skew S o p := by
  by_cases hw : p ∈ skin (2*R) (2*ε)
  · rw [leak,Set.indicator_of_mem hw]
    have hn := η_pos R p.1
    have hb' := hb.pos p.2
    have hi := mid_sign hd he p.2
    let x := η R p.1 * b p.2 * (-mid δ ε p.2)
    have hx : 0 ≤ x := mul_nonneg (mul_nonneg hn hb') hi.1
    have hu : x ≤ 1/2 := by
      have hh := mul_le_mul (η_le R p.1) (hb.small p.2) hb' zero_le_one
      exact (mul_le_mul hh hi.2 hi.1 (by norm_num)).trans_eq (by norm_num)
    have hy : x * skew S o p ≤ 1/2 * deficit S o p :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hx).trans
        (mul_le_mul_of_nonneg_right hu (le_max_right _ _))
    unfold x at hy
    linarith
  rw [leak,Set.indicator_of_notMem hw,mul_zero]
  rcases le_or_gt 1 (a2 p.2) with hv|hv
  · rw [(layers_off hd he hv).2.1,mul_zero,zero_mul]
  rcases le_or_gt (2*ε) (gap p.2) with hx|hx
  · rw [mid,spread_out hd he (Or.inr hx),mul_zero,mul_zero,zero_mul]
  have ht : 2*R < |p.1| := lt_of_not_ge fun ht => hw ⟨⟨abs_le.mp ht,hv⟩,hx⟩
  rw [η_off hr ht.le,zero_mul,zero_mul,zero_mul]


theorem signed_compare (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hb : Angular b A) (hx : ∀ j, ContDiff ℝ 1 (dx b j))
    (hB : ∀ v, a2 v ≤ 1 → gradSize b v ≤ B)
    (hL : 1 ≤ L) (hl : ∀ t, slope t ≤ L) (hG : 1 ≤ G)
    (ht : ∀ t, |t| ≤ 2*R →
      |η R t| ≤ G ∧ |ts (η R) t| ≤ G ∧ |ts (ts (η R)) t| ≤ G)
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) (hu : Hollow S o (R*ε)) :
    -(2 * allowance A B L G * ε * volumeCost S o (2*R)) - (∫ p, leak S o (2*R) (2*ε) p) ≤
      ∫ p, edge S o (η R) b δ p := by
  let m := fun z : Chart => remnant S o (η R) b (low δ ε) (mid δ ε) (high δ ε) z +
    η R z.1 * b z.2 * mid δ ε z.2 * skew S o z
  have hp := hd.trans_le he
  have hi := edge_int h o (η_smooth R) (η_compact hr) hb.smooth hd
  have hj := innerEdge_int h o hb hr hp
  have hz' := signed_cancellation h hc hs o (η_smooth R) (ts_reg R) (η_compact hr) hb.smooth hx
    (low_rad hd he) (mid_rad hd he)
  let q := fun z : Chart => η R z.1 * b z.2 * high δ ε z.2 * W S o z
  have heq : q = fun z => (edge S o (η R) b δ z - innerEdge S o R b ε z) * (1/2:ℝ) := by
    funext z
    unfold q high edge innerEdge
    ring
  have iq : Integrable q := by rw [heq]; exact (hi.sub hj).mul_const _
  have im : Integrable m := by
    have ix := iq.sub hz'.1
    convert ix using 1
    funext z
    change m z = q z - (q z - m z)
    ring
  have hh : (∫ z, q z - m z) = 0 := hz'.2
  rw [integral_sub iq im,heq,integral_mul_const,integral_sub hi hj] at hh
  have hk : -(allowance A B L G * ε) * volumeCost S o (2*R) +
      -(1/2) * (∫ z, leak S o (2*R) (2*ε) z) ≤ ∫ z, m z := by
    rw [← confined_mass h,← integral_const_mul,← integral_const_mul]
    have hf : Integrable (fun p => -(allowance A B L G * ε) * confined S o (2*R) p) :=
      (confined_int h o _).const_mul _
    have hzL : Integrable (fun p => -(1/2) * leak S o (2*R) (2*ε) p) :=
      (leak_int h o _ _).const_mul _
    rw [← integral_add hf hzL]
    apply integral_mono (hf.add hzL) im
    intro p
    apply add_le_add _ (signed_bound S o hb hr hd he p)
    dsimp only
    rw [neg_mul]
    exact (abs_le.mp (remnant_bound S o hb hB hL hl hG ht hr hd he p)).1
  linarith only [hh,hk,innerEdge_nonnegative h ha hb hr hp hu]

theorem cap_charge (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hk : 0 < κ) (hu : Hollow S o κ)
    (hn : a2 n = 1) (hr : 0 < r) (hε : 0 < ε) (N : ℝ)
    (hh : ∀ v, a2 v = 1 → dist v n < r → ∀ t, N ≤ t → hard S o t v ≤ -ε) :
    Charged S o κ := by
  let a := max 1 (2 / (r/2)^2)
  have he : 1 ≤ a := le_max_left _ _
  have hx : 2 ≤ a*(r/2)^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  obtain ⟨L,hL,hL'⟩ := slope_cap
  have hp := cap_angular hn he hL hL'
  obtain ⟨c,hc₀,d,hd,hl⟩ := layer_mass hn he hp
  obtain ⟨B,hB,hB'⟩ := grad_cap (cap_deriv_reg n a)
  obtain ⟨G,hG,hG'⟩ := time_cap
  let m := allowance (a*L) B L G
  have hm : 0 < m := by unfold m allowance; positivity
  refine ⟨c*(ε/2), 4*m*κ, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*N)] with U hU hN
  let R := U/2
  have hR : 0 < R := half_pos hU
  have hR' : N ≤ R := by unfold R; linarith
  obtain ⟨d',hd',hne⟩ := near_bound h hn (zero_lt_one.trans_le he) hp hr hx hε hR
    (o := o) (fun v hv hw t ht => hh v hv hw t (hR'.trans ht))
  let δ := min (min d d') (κ/R)
  have hδ : 0 < δ := lt_min (lt_min hd hd') (by positivity)
  have h₁ := signed_compare h hc hs ha hp (cap_deriv_reg n a) hB' hL hL' hG
    (hG' R hR) hR hδ (min_le_right _ _)
    (show Hollow S o (R*(κ/R)) by rwa [mul_div_cancel₀ _ hR.ne'])
  have h₂ := hne δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := mul_le_mul_of_nonpos_right
    (hl δ hδ ((min_le_left _ _).trans (min_le_left _ _)))
    (show -(ε/2) ≤ 0 by linarith)
  have h₄ : c*(ε/2) ≤ 2*m*(κ/R)*volumeCost S o (2*R) +
      (∫ p, leak S o (2*R) (2*(κ/R)) p) := by
    unfold m
    linarith only [h₁,h₂,h₃]
  rw [show 2*R = U from by unfold R; ring, show 2*(κ/R) = 4*κ/U by unfold R; ring] at h₄
  have hrw : 2*m*(κ/R)*volumeCost S o U = 4*m*κ*volumeCost S o U / U := by
    unfold R
    ring
  rw [hrw] at h₄
  exact h₄

theorem charged_residual (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hk : 0 < κ) (hu : Hollow S o κ) (hm : ¬ Charged S o κ) :
    IsGδ (good S o) ∧ Dense (good S o) := by
  let : CompactSpace sky := isCompact_iff_compactSpace.mp sky_compact
  rw [good_eq]
  refine ⟨IsGδ.iInter_of_isOpen (open_patch h o),
    dense_iInter_of_isOpen_nat (open_patch h o) ?_⟩
  intro k
  rw [Metric.dense_iff]
  intro n r hr
  have he : 0 < 1 / ((k:ℝ)+1) := by positivity
  have hx : ∃ v, a2 v = 1 ∧ dist v n.val < r ∧
      ∃ t, (k:ℝ) ≤ t ∧ -(1 / ((k:ℝ)+1)) < hard S o t v := by
    by_contra! hh
    exact hm (cap_charge h hc hs ha hk hu (n := n.val) n.property hr he k hh)
  obtain ⟨v,hv,hd,ht⟩ := hx
  exact ⟨⟨v,hv⟩,hd,ht⟩

theorem negative_charge (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hk : 0 < κ) (hu : Hollow S o κ)
    (hn : NegativeCap S o) : Charged S o κ := by
  by_contra hm
  obtain ⟨A,hA,hp,hq⟩ := hn
  obtain ⟨n,hx,hg⟩ := (charged_residual h hc hs ha hk hu hm).2.inter_open_nonempty A hA hp
  obtain ⟨l,hl,ht⟩ := hq n hx
  exact hl.not_ge (good_limit hg ht)

theorem Charged.floor (h : Charged S o κ) (ht : Tendsto (charge S o κ) atTop (𝓝 0)) :
    Floored S o := by
  obtain ⟨c,D,hc,hD,h⟩ := h
  refine ⟨c/2/D,by positivity,?_⟩
  filter_upwards [h,ht.eventually (gt_mem_nhds (half_pos hc)),eventually_gt_atTop (0:ℝ)]
    with U hu hv hp
  have hw : c/2 ≤ D*volumeCost S o U / U := by linarith
  rw [le_div_iff₀ hp] at hw
  rw [div_mul_eq_mul_div,div_le_iff₀ hD,mul_comm (volumeCost _ _ _)]
  exact hw

#print axioms signed_cancellation
#print axioms signed_compare
#print axioms charged_residual
#print axioms negative_charge
#print axioms Charged.floor

end Gravity.QEI.Flux.Virial
