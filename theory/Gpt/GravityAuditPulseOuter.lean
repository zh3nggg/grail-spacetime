import Gpt.GravityAuditPulseVertex

/-!
Scalar timelike data without a response bound. The independent strict
review suggested localizing the compensating cutoff where Clear holds.
Here two of the previous radial primitives suffice. A much narrower one
has exactly the same integrated remainder at a fixed time and at the
long cutoff. This removes its signed trace as well as both edge terms.
The second primitive contains the complete timelike tests. Its trace
enters only through the integrals of the negative part, as in V2.
-/

noncomputable section
namespace Gravity.QEI.Flux.Virial.Outer
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {b : Vel → ℝ} {v n : Vel}
variable {t δ R ε w N P r ρ κ γ A B L G M a k : ℝ}

private lemma spread_nonneg (hd : 0 < δ) (he : δ ≤ ε) (x : ℝ) :
    0 ≤ spread δ ε x := by
  rcases le_or_gt x 0 with h|h
  · exact (spread_out hd he (Or.inl h)).ge
  have hi : (x-ε)/ε ≤ x/δ := by
    apply (div_le_div_of_nonneg_right (sub_le_self _ (hd.le.trans he)) (hd.trans_le he).le).trans
    exact div_le_div_of_nonneg_left h.le hd he
  exact div_nonneg (sub_nonneg.mpr (Real.smoothTransition.monotone hi)) (by norm_num)

private lemma bump_end (hd : 0 < δ) (he : δ ≤ ε) (hx : 2*ε ≤ t) :
    bump δ ε t = bump δ ε (2*ε) := by
  have hc := (spread_smooth δ ε).continuous
  have hh : EqOn (spread δ ε) (fun _ => (0:ℝ)) (uIcc (2*ε) t) := by
    rw [uIcc_of_le hx]
    exact fun _ hp => spread_out hd he (Or.inr hp.1)
  unfold bump
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (2*ε)) (hc.intervalIntegrable _ t),
    intervalIntegral.integral_congr hh]
  simp

private lemma bump_large (hd : 0 < δ) (he : δ ≤ ε) (hh : 2*ε ≤ w) :
    w/8 ≤ bump δ w (2*w) := by
  have hp := hd.trans_le he
  have hw : ε ≤ w := by linarith
  have hc := (spread_smooth δ w).continuous
  have hs : EqOn (spread δ w) (fun _ => (1/4:ℝ)) (uIcc ε w) := by
    rw [uIcc_of_le hw]
    intro t ht
    unfold spread gapShift θ
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr
          (by linarith [ht.1] : 1*δ ≤ t)),
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr ht.2) (hp.le.trans hw)),sub_zero]
  have hi (a b : ℝ) (hab : a ≤ b) : 0 ≤ ∫ x in a..b, spread δ w x :=
    intervalIntegral.integral_nonneg hab (fun x _ => spread_nonneg hd (he.trans hw) x)
  unfold bump
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable _ (2*w)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable ε w) (hc.intervalIntegrable _ (2*w)),
    intervalIntegral.integral_congr hs,intervalIntegral.integral_const,smul_eq_mul]
  linarith only [hh,hi 0 ε hp.le,hi w (2*w) (by linarith)]

private noncomputable def piece (S : Tensor) (o : Pt) (b : Vel → ℝ) (R δ ε : ℝ) :=
  remnant S o (η R) b (low δ ε) (mid δ ε) (high δ ε)

private lemma piece_deep (hd : 0 < δ) (he : δ ≤ ε) (hv : 2*ε ≤ gap v) :
    piece S o b R δ ε (t,v) = bump δ ε (2*ε) *
      ((2*η R t - 3*ts (η R) t + ts (ts (η R)) t) * b v * F S o 0 0 (t,v) +
       2*(2*η R t-ts (η R) t)*ang S o b (t,v) + η R t*bent S o b (t,v)) := by
  have hp := hd.trans_le he
  have hm : mid δ ε v = 0 := by rw [mid,spread_out hd he (Or.inr hv),mul_zero]
  have hb : broad ε v = 0 := by
    by_contra hn
    exact hv.not_gt (broad_live hp hn).2
  have hg : high δ ε v = 0 := by
    unfold gap at hv
    rw [high,hb,K_core hd (by linarith),sub_zero]
  simp only [piece,remnant,low,bump_end hd he hv,hm,hg]
  ring

private lemma piece_zero {p : Chart} (he : ∀ i j, F S o i j p = 0) :
    piece S o b R δ ε p = 0 := by
  simp [piece,remnant,ang,bent,C,stream,he]

private lemma dx_off (hf : b =ᶠ[𝓝 v] (fun _ => 0)) (i : Fin 3) : dx b i v = 0 := by
  rw [dx,D,hf.fderiv_eq]
  simp

private lemma piece_far {a : ℝ} (hn : a2 n = 1) (ha : 0 < a) (hr : 0 < r)
    (hs : 2 ≤ a*(r/2)^2) (hv : a2 v < 1) (hh : r ≤ dist v n) :
    piece S o (cap n a) R δ ε (t,v) = 0 := by
  have hu : r/2 < dist v n := by linarith
  have hc : cap n a =ᶠ[𝓝 v] (fun _ => 0) := by
    filter_upwards [a2_cont.continuousAt.eventually (gt_mem_nhds hv),
      (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hu)]
      with w hw hd
    by_contra hz
    exact hd.not_ge (cap_near hn ha (half_pos hr) hs hw.le hz).le
  have hd (i j : Fin 3) : dx (dx (cap n a) j) i v = 0 := by
    apply dx_off
    exact hc.eventuallyEq_nhds.mono (fun _ hx => dx_off hx j)
  simp [piece,remnant,hc.self_of_nhds,ang,bent,dx_off hc,hd]


private lemma leak_mono {U P : ℝ} (S : Tensor) (o : Pt) (ε : ℝ) (hp : P ≤ U)
    (p : Chart) : leak S o P ε p ≤ leak S o U ε p := by
  by_cases hx : p ∈ skin P ε
  · have hh : p ∈ skin U ε :=
      ⟨⟨abs_le.mp ((abs_le.mpr hx.1.1).trans hp),hx.1.2⟩,hx.2⟩
    rw [leak,leak,Set.indicator_of_mem hx,Set.indicator_of_mem hh]
  rw [leak,Set.indicator_of_notMem hx]
  exact leak_pos _ _ _ _ _

private lemma leak_window (S : Tensor) (o : Pt) (ε N P : ℝ) (p : Chart)
    (hp : ¬ (p ∈ window P ∧ N < |p.1|)) :
    leak S o P ε p ≤ leak S o N ε p := by
  by_cases hx : p ∈ skin P ε
  · have hi : |p.1| ≤ N := le_of_not_gt fun hu => hp ⟨hx.1,hu⟩
    have hh : p ∈ skin N ε := ⟨⟨abs_le.mp hi,hx.1.2⟩,hx.2⟩
    rw [leak,leak,Set.indicator_of_mem hx,Set.indicator_of_mem hh]
  rw [leak,Set.indicator_of_notMem hx]
  exact leak_pos _ _ _ _ _

/-- High and middle radial coefficients vanish on the interior plateau. -/
private lemma plateau (hd : 0 < δ) (he : δ ≤ ε) (hv : 2*ε ≤ gap v) :
    mid δ ε v = 0 ∧ high δ ε v = 0 := by
  have hp := hd.trans_le he
  have hb : broad ε v = 0 := by
    by_contra hn
    exact hv.not_gt (broad_live hp hn).2
  constructor
  · rw [mid,spread_out hd he (Or.inr hv),mul_zero]
  unfold gap at hv
  rw [high,hb,K_core hd (by linarith),sub_zero]

/-- At every event, changing the time window leaves the two derivative
terms of the narrow radial primitive unchanged. -/
private lemma fixed_terms (hn : a2 n = 1) (ha : 0 < a) (hr : 0 < r)
    (hs : 2 ≤ a*(r/2)^2) (hy : Clear S o n r N) (hN : 0 < N) (hR : N ≤ R)
    (hx : 2*R*(2*ε) < r) (hd : 0 < δ) (he : δ ≤ ε) (z : Chart) :
    η R z.1 * cap n a z.2 * high δ ε z.2 * W S o z -
      η R z.1 * cap n a z.2 * mid δ ε z.2 * skew S o z =
    η N z.1 * cap n a z.2 * high δ ε z.2 * W S o z -
      η N z.1 * cap n a z.2 * mid δ ε z.2 * skew S o z := by
  have hR₀ := hN.trans_le hR
  rcases le_or_gt |z.1| N with ht|ht
  · rw [η_core hN ht,η_core hR₀ (ht.trans hR)]
  rcases le_or_gt (2*R) |z.1| with ht'|ht'
  · rw [η_off hR₀ ht',η_off hN (by linarith)]
  rcases le_or_gt 1 (a2 z.2) with hv|hv
  · simp only [(layers_off hd he hv).2.1,(layers_off hd he hv).2.2,mul_zero,zero_mul]
  rcases le_or_gt (2*ε) (gap z.2) with hg|hg
  · simp only [(plateau hd he hg).1,(plateau hd he hg).2,mul_zero,zero_mul]
  by_cases hb : cap n a z.2 = 0
  · simp [hb]
  have hq := (cap_near hn ha (half_pos hr) hs hv.le hb).trans (half_lt_self hr)
  have hz : |z.1| * gap z.2 < r :=
    (mul_le_mul ht'.le hg.le (sub_pos.mpr hv).le (by positivity)).trans_lt hx
  have h₀ : ∀ i j, F S o i j z = 0 := hy _ _ ht hv hq hz
  have h₁ : W S o z = 0 := by
    unfold F at h₀
    simp [W,reading,h₀]
  simp [h₁,skew,h₀]

private lemma balance_change (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (hn : a2 n = 1) (ha : 0 < a) (hr : 0 < r) (hcap : 2 ≤ a*(r/2)^2)
    (hy : Clear S o n r N) (hN : 0 < N) (hR : N ≤ R) (hx : 2*R*(2*ε) < r)
    (hb : Angular (cap n a) A) (hd : 0 < δ) (he : δ ≤ ε) :
    balanced (fun z => piece S o (cap n a) R δ ε z - piece S o (cap n a) N δ ε z) := by
  have h₁ := signed_cancellation h hc hs o (η_smooth R) (ts_reg R)
    (η_compact (hN.trans_le hR)) hb.smooth (cap_deriv_reg n a) (low_rad hd he) (mid_rad hd he)
  have h₂ := signed_cancellation h hc hs o (η_smooth N) (ts_reg N)
    (η_compact hN) hb.smooth (cap_deriv_reg n a) (low_rad hd he) (mid_rad hd he)
  convert h₂.minus h₁ using 1
  funext z
  unfold piece
  linear_combination fixed_terms hn ha hr hcap hy hN hR hx hd he z

private def signedPiece (S : Tensor) (o : Pt) (b : Vel → ℝ) (R δ ε : ℝ) (z : Chart) :=
  piece S o b R δ ε z + η R z.1 * b z.2 * mid δ ε z.2 * skew S o z

private lemma signed_integral (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (o : Pt) (hb : Angular b A) (hx : ∀ j, ContDiff ℝ 1 (dx b j))
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) :
    Integrable (signedPiece S o b R δ ε) ∧
    (∫ p, edge S o (η R) b δ p) = (∫ p, innerEdge S o R b ε p) +
      2 * ∫ p, signedPiece S o b R δ ε p := by
  let m := signedPiece S o b R δ ε
  have hp := hd.trans_le he
  have hi := edge_int h o (η_smooth R) (η_compact hr) hb.smooth hd
  have hj := innerEdge_int h o hb hr hp
  have hz := signed_cancellation h hc hs o (η_smooth R) (ts_reg R)
    (η_compact hr) hb.smooth hx (low_rad hd he) (mid_rad hd he)
  let q := fun z : Chart => η R z.1 * b z.2 * high δ ε z.2 * W S o z
  have heq : q = fun z => (edge S o (η R) b δ z - innerEdge S o R b ε z) * (1/2:ℝ) := by
    funext z
    unfold q high edge innerEdge
    ring
  have iq : Integrable q := by rw [heq]; exact (hi.sub hj).mul_const _
  have im : Integrable m := by
    have ix := iq.sub hz.1
    convert ix using 1
    funext z
    change m z = q z - (q z - m z)
    ring
  have hh : (∫ z, q z - m z) = 0 := hz.2
  rw [integral_sub iq im,heq,integral_mul_const,integral_sub hi hj] at hh
  refine ⟨im,?_⟩
  change _ = _ + 2 * ∫ p, m p
  linarith only [hh]

private lemma ratio (hd : 0 < δ) (he : 2*δ ≤ ε) (hw : ε ≤ w) :
    ∃ k : ℝ, 0 ≤ k ∧ k*ε ≤ 8*w ∧ k * bump δ ε (2*ε) = bump δ w (2*w) := by
  have hp : 0 < ε := by linarith
  have h₁ := bump_large hd le_rfl he
  have h₂ := bump_large hd le_rfl (he.trans hw)
  have hb : 0 < bump δ ε (2*ε) := by linarith
  let k := bump δ w (2*w) / bump δ ε (2*ε)
  have hk : 0 ≤ k := div_nonneg (by linarith) hb.le
  have hx : k * bump δ ε (2*ε) = bump δ w (2*w) := div_mul_cancel₀ _ hb.ne'
  refine ⟨k,hk,?_,hx⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ hk,hx,
    (abs_le.mp (bump_bound hd (show δ ≤ w by linarith) (2*w))).2]

private lemma loss {m k ε w y z : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (hkw : k*ε ≤ 8*w)
    (hw : 0 < w) (hy : 0 ≤ y) (hyz : y ≤ z) {X Y : ℝ}
    (hx : |X| ≤ m*w*y) (hh : |Y| ≤ m*ε*y) :
    -(9*m*w)*z ≤ X - k*Y := by
  have he : k*Y ≤ 8*m*w*y := by
    calc
      _ ≤ k*(m*ε*y) := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hh) hk
      _ = k*ε*(m*y) := by ring
      _ ≤ 8*w*(m*y) := mul_le_mul_of_nonneg_right hkw (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_of_nonpos_left hyz (neg_nonpos.mpr (by positivity))).trans
    (by linarith only [he,(abs_le.mp hx).1])

private lemma low_bound {m k ε w y z : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (hkw : k*ε ≤ 8*w)
    (hw : 0 < w) (hy : 0 ≤ y) (hyz : y ≤ z) {Y : ℝ} (hh : |Y| ≤ m*ε*y) :
    -(8*m*w)*z ≤ k*Y := by
  apply (mul_le_mul_of_nonpos_left hyz (neg_nonpos.mpr (by positivity))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hk)
  linarith only [mul_le_mul_of_nonneg_right hkw (show 0 ≤ m*y by positivity)]

private lemma confined_mono (S : Tensor) (o : Pt) (hp : P ≤ R) (p : Chart) :
    confined S o P p ≤ confined S o R p := by
  by_cases hw : p ∈ window P
  · rw [confined,Set.indicator_of_mem hw,confined,Set.indicator_of_mem
      (show p ∈ window R from ⟨abs_le.mp ((abs_le.mpr hw.1).trans hp),hw.2⟩)]
  rw [confined,Set.indicator_of_notMem hw]
  exact Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _

private def bundle (S : Tensor) (o : Pt) (b : Vel → ℝ) (N R δ ε w k : ℝ) (p : Chart) :=
  signedPiece S o b R δ w p - k * (piece S o b R δ ε p - piece S o b N δ ε p)

set_option maxHeartbeats 600000 in
private lemma bundle_point (hn : a2 n = 1) (ha : 0 < a) (hr : 0 < r)
    (hs : 2 ≤ a*(r/2)^2) (hy : Clear S o n r N) (hP : P ≤ 2*R) (hxP : P*(2*w) < r)
    (hyA : 0 < allowance A B L G) (hb : Angular (cap n a) A)
    (hB : ∀ v, a2 v ≤ 1 → gradSize (cap n a) v ≤ B)
    (hL : 1 ≤ L) (hl : ∀ t, slope t ≤ L) (hG : 1 ≤ G)
    (ht : ∀ T, 0 < T → ∀ t, |t| ≤ 2*T →
      |η T t| ≤ G ∧ |ts (η T) t| ≤ G ∧ |ts (ts (η T)) t| ≤ G)
    (hN : 0 < N) (hR : N ≤ R) (hd : 0 < δ) (he : δ ≤ ε) (hw : ε ≤ w)
    (hk : 0 ≤ k) (hkw : k*ε ≤ 8*w) (heq : k * bump δ ε (2*ε) = bump δ w (2*w))
    (p : Chart) :
    -(17*allowance A B L G*w) *
      (confined S o (2*N) p + (confined S o (2*R) p - confined S o P p)) +
      -(1/2) * (leak S o (2*N) (2*w) p + (leak S o (2*R) (2*w) p - leak S o P (2*w) p))
      ≤ bundle S o (cap n a) N R δ ε w k p := by
  let m := allowance A B L G
  let Z := confined S o (2*N) p + (confined S o (2*R) p - confined S o P p)
  let Y := leak S o (2*N) (2*w) p + (leak S o (2*R) (2*w) p - leak S o P (2*w) p)
  have h₀ : 0 ≤ confined S o (2*N) p := Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _
  have h₁ : 0 ≤ confined S o (2*R) p := Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _
  have hz : confined S o (2*N) p ≤ Z :=
    le_add_of_nonneg_right (sub_nonneg.mpr (confined_mono S o hP p))
  have hz₀ : 0 ≤ Z := h₀.trans hz
  have hy₀ : 0 ≤ Y := add_nonneg (leak_pos _ _ _ _ _) (sub_nonneg.mpr (leak_mono _ _ _ hP p))
  have hw₀ := hd.trans_le (he.trans hw)
  have hr₀ := hN.trans_le hR
  have hbase : -(8*m*w)*Z ≤ k * piece S o (cap n a) N δ ε p :=
    low_bound hyA hk hkw hw₀ h₀ hz (remnant_bound S o hb hB hL hl hG (ht N hN) hN hd he p)
  have hzero : -(9*m*w)*Z + -(1/2)*Y ≤ 0 := by
    have hm : 0 < m := hyA
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hz₀)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hy₀)
  suffices hh : -(9*m*w)*Z + -(1/2)*Y ≤
      signedPiece S o (cap n a) R δ w p - k * piece S o (cap n a) R δ ε p by
    change -(17*m*w)*Z + -(1/2)*Y ≤ _
    rw [bundle]
    linarith only [hh,hbase]
  rcases le_or_gt (2*w) (gap p.2) with hv|hv
  · rcases p with ⟨t,v⟩
    rw [signedPiece,(plateau hd (he.trans hw) hv).1,mul_zero,zero_mul,add_zero,
      piece_deep hd (he.trans hw) hv,piece_deep hd he
      ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans hv),
      ← mul_assoc k,heq,sub_self]
    exact hzero
  by_cases hcut : p ∈ window P ∧ 2*N < |p.1|
  · have hv' : a2 p.2 < 1 := hcut.1.2
    have hdist : |p.1| * gap p.2 < r :=
      (mul_le_mul (abs_le.mpr hcut.1.1) hv.le
        (sub_pos.mpr hv').le (le_trans (abs_nonneg _) (abs_le.mpr hcut.1.1))).trans_lt hxP
    rcases lt_or_ge (dist p.2 n) r with hvn|hvn
    · have h₀' : ∀ i j, F S o i j p = 0 := hy _ _ (by linarith [hcut.2]) hv' hvn hdist
      rw [signedPiece,piece_zero h₀',piece_zero h₀']
      simpa only [skew,h₀',Finset.sum_const_zero,sub_zero,mul_zero,add_zero] using hzero
    have he' : cap n a p.2 = 0 := by
      by_contra hb'
      exact hvn.not_gt ((cap_near hn ha (half_pos hr) hs hv'.le hb').trans (half_lt_self hr))
    rw [signedPiece,piece_far hn ha hr hs hv' hvn,piece_far hn ha hr hs hv' hvn,he']
    simpa using hzero
  have hPN : confined S o P p ≤ confined S o (2*N) p := by
    by_cases hx : p ∈ window P
    · have htN : |p.1| ≤ 2*N := le_of_not_gt fun hw' => hcut ⟨hx,hw'⟩
      rw [confined,Set.indicator_of_mem hx,confined,Set.indicator_of_mem
        (show p ∈ window (2*N) from ⟨abs_le.mp htN,hx.2⟩)]
    rw [confined,Set.indicator_of_notMem hx]
    exact h₀
  have hm : confined S o (2*R) p ≤ Z := by unfold Z; linarith only [hPN]
  have hl' : leak S o (2*R) (2*w) p ≤ Y := by
    unfold Y
    linarith only [leak_window S o (2*w) (2*N) P p hcut]
  rw [signedPiece,add_sub_right_comm]
  exact add_le_add
    (loss hyA hk hkw hw₀ h₁ hm
      (remnant_bound S o hb hB hL hl hG (ht R hr₀) hr₀ hd (he.trans hw) p)
      (remnant_bound S o hb hB hL hl hG (ht R hr₀) hr₀ hd he p))
    ((mul_le_mul_of_nonpos_left hl' (show -(1/2:ℝ) ≤ 0 by norm_num)).trans
      (signed_bound S o hb hr₀ hd (he.trans hw) p))

private lemma outer_compare (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hu : InteriorVoid S o 2)
    (hn : a2 n = 1) (ha' : 0 < a) (hr : 0 < r) (hs' : 2 ≤ a*(r/2)^2)
    (hy : Clear S o n r N) (hP : P ≤ 2*R) (hxP : P*(2*w) < r)
    (hyA : 0 < allowance A B L G) (hb : Angular (cap n a) A)
    (hB : ∀ v, a2 v ≤ 1 → gradSize (cap n a) v ≤ B)
    (hL : 1 ≤ L) (hl : ∀ t, slope t ≤ L) (hG : 1 ≤ G)
    (ht : ∀ T, 0 < T → ∀ t, |t| ≤ 2*T →
      |η T t| ≤ G ∧ |ts (η T) t| ≤ G ∧ |ts (ts (η T)) t| ≤ G)
    (hN : 0 < N) (hR : N ≤ R) (hx : 2*R*(2*ε) < r)
    (hd : 0 < δ) (he : 2*δ ≤ ε) (hw : ε ≤ w) (hwr : R*w = 4) :
    -(34 * allowance A B L G * w *
      (volumeCost S o (2*N) + (volumeCost S o (2*R) - volumeCost S o P))) -
      ((∫ p, leak S o (2*N) (2*w) p) + ((∫ p, leak S o (2*R) (2*w) p) -
        ∫ p, leak S o P (2*w) p)) ≤
      ∫ p, edge S o (η R) (cap n a) δ p := by
  obtain ⟨k,hk,hkw,heq⟩ := ratio hd he hw
  have he' : δ ≤ ε := by linarith
  have hR₀ := hN.trans_le hR
  have hm := balance_change h hc hs hn ha' hr hs' hy hN hR hx hb hd he'
  obtain ⟨hi,hj⟩ := signed_integral h hc hs o hb (cap_deriv_reg n a) hR₀ hd (he'.trans hw)
  let f := bundle S o (cap n a) N R δ ε w k
  have hfi : Integrable f := hi.sub (hm.1.const_mul k)
  have he₁ : ∫ z, f z = ∫ z, signedPiece S o (cap n a) R δ w z := by
    unfold f bundle
    rw [integral_sub hi (hm.1.const_mul k),integral_const_mul,hm.2,mul_zero,sub_zero]
  have hv : Hollow S o (R*w) := by
    rw [hwr,show (4:ℝ) = 2*2 by norm_num]
    exact hollow_of_void hu
  have hk' : -(17*allowance A B L G*w) *
      (volumeCost S o (2*N) + (volumeCost S o (2*R) - volumeCost S o P)) +
      -(1/2) * ((∫ p, leak S o (2*N) (2*w) p) + ((∫ p, leak S o (2*R) (2*w) p) -
        ∫ p, leak S o P (2*w) p)) ≤ ∫ z, f z := by
    rw [← confined_mass h,← confined_mass h,← confined_mass h,
      ← integral_sub' (confined_int h o _) (confined_int h o _),
      ← integral_add (confined_int h o _) ((confined_int h o _).sub (confined_int h o _)),
      ← integral_sub' (leak_int h o _ _) (leak_int h o _ _),
      ← integral_add (leak_int h o _ _) ((leak_int h o _ _).sub (leak_int h o _ _)),
      ← integral_const_mul,← integral_const_mul]
    simp only [Pi.sub_apply]
    have hf : Integrable (fun p => -(17*allowance A B L G*w) *
        (confined S o (2*N) p + (confined S o (2*R) p - confined S o P p))) :=
      ((confined_int h o _).add ((confined_int h o _).sub (confined_int h o _))).const_mul _
    have hzL : Integrable (fun p => -(1/2) * (leak S o (2*N) (2*w) p +
          (leak S o (2*R) (2*w) p - leak S o P (2*w) p))) :=
      ((leak_int h o _ _).add ((leak_int h o _ _).sub (leak_int h o _ _))).const_mul _
    rw [← integral_add hf hzL]
    exact integral_mono (hf.add hzL) hfi
      (bundle_point hn ha' hr hs' hy hP hxP hyA hb hB hL hl hG ht hN hR hd he' hw hk hkw heq)
  rw [he₁] at hk'
  linarith only [hj,hk',innerEdge_nonnegative h ha hb hR₀ (hd.trans_le (he'.trans hw)) hv]

theorem scalar_band (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hu : InteriorVoid S o 2)
    (hn : a2 n = 1) (hr : 0 < r) (hε : 0 < ε) (N : ℝ) (hN₀ : 0 < N) (hy : Clear S o n r N)
    (hh : ∀ v, a2 v = 1 → dist v n < r → ∀ t, N ≤ t → hard S o t v ≤ -ε) :
    BandChoice S o := by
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
  let γ := min (1/2) (r/32)
  have hg : 0 < γ := by unfold γ; positivity
  have hg' : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let c₀ := c*(ε/2)
  have h₀ : 0 < c₀ := by unfold c₀; positivity
  have hτ : Tendsto (fun U : ℝ => 272*m*volumeCost S o (2*N) / U + (∫ p, leak S o (2*N) (4*4/U) p)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun U : ℝ => 272*m*volumeCost S o (2*N) / U) atTop (𝓝 0)).add
        (leak_local_vanish h o (2*N))
  refine ⟨min (c₀/4/(272*m)) (c₀/4),γ,by positivity,hg,hg',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*N),
    hτ.eventually (gt_mem_nhds (half_pos h₀))] with U hU hN hcost
  let R := U/2
  have hR : 0 < R := half_pos hU
  have hR' : N ≤ R := by unfold R; linarith
  obtain ⟨d',hd',hne⟩ := near_bound h hn (zero_lt_one.trans_le he) hp hr hx hε hR
    (o := o) (fun v hv hw t ht => hh v hv hw t (hR'.trans ht))
  let s := min (4/R) (r/(8*R))
  have hs₀ : 0 < s := by unfold s; positivity
  have hw : s ≤ 4/R := min_le_left _ _
  have hxR : 2*R*(2*s) < r := by
    have hs := (le_div_iff₀ (show 0 < 8*R by positivity)).mp
      (show s ≤ r/(8*R) from min_le_right _ _)
    linarith
  let δ := min (min d d') (s/2)
  have hδ : 0 < δ := lt_min (lt_min hd hd') (half_pos hs₀)
  have hδ' : 2*δ ≤ s := by linarith only [show δ ≤ s/2 from min_le_right _ _]
  have hP : γ*(2*R) ≤ 2*R := mul_le_of_le_one_left (by positivity) hg'.le
  have hxP : γ*(2*R)*(2*(4/R)) < r := by
    rw [show γ*(2*R)*(2*(4/R)) = 16*γ by field_simp; ring]
    have h₅ : γ ≤ r/32 := min_le_right _ _
    linarith
  have h₁ := outer_compare h hc hs ha hu hn (zero_lt_one.trans_le he) hr hx hy hP hxP hm
    hp hB' hL hL' hG hG' hN₀ hR' hxR hδ hδ' hw (mul_div_cancel₀ _ hR.ne')
  have h₂ := hne δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := mul_le_mul_of_nonpos_right
    (hl δ hδ ((min_le_left _ _).trans (min_le_left _ _)))
    (show -(ε/2) ≤ 0 by linarith)
  let E := volumeCost S o (2*N) + (volumeCost S o (2*R) - volumeCost S o (γ*(2*R)))
  have h₄ : c₀ ≤ 34*m*(4/R)*E + ((∫ p, leak S o (2*N) (2*(4/R)) p) +
      ((∫ p, leak S o (2*R) (2*(4/R)) p) - ∫ p, leak S o (γ*(2*R)) (2*(4/R)) p)) := by
    unfold E m c₀
    linarith only [h₁,h₂,h₃]
  unfold E at h₄
  rw [show 2*R = U from by unfold R; ring, show 2*(4/R) = 4*4/U by unfold R; ring] at h₄
  have hh' : c₀ ≤ 272*m*volumeCost S o (2*N) / U + (∫ p, leak S o (2*N) (4*4/U) p) +
      lateFee S o U (γ*U) +
      272*m*(volumeCost S o U - volumeCost S o (γ*U))/U := by
    unfold lateFee
    apply h₄.trans_eq
    unfold R
    ring
  rcases le_or_gt (c₀/4) (lateFee S o U (γ*U)) with hf|hf
  · exact Or.inr ((min_le_right _ _).trans hf)
  left
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hU.le).trans
  have h₅ : c₀/4 ≤ 272*m*(volumeCost S o U - volumeCost S o (γ*U))/U := by
    linarith only [hh',hcost,hf]
  rw [le_div_iff₀ hU] at h₅
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (_ - _)]
  exact h₅

/-!
A single negative hard cut past the start of the clear region suffices.
Continuity from the timelike side first extends the empty region to
the null generator. Then nearby generators use one common hard cutoff.
-/

theorem clear_boundary (h : C1 S) (hy : Clear S o n r N) (hv : a2 v = 1)
    (hd : dist v n < r) (ht : N < |t|) : W S o (t,v) = 0 := by
  let _ : NeBot (𝓝[{u | a2 u < 1}] v) := Gravity.Flash.Pulse.velocity_neBot hv
  have hc : Continuous (fun u => W S o (t,u)) :=
    (h.read_cont o).comp (continuous_const.prodMk continuous_id)
  have he : Continuous (fun u => |t| * gap u) := continuous_const.mul gap_reg.continuous
  have hr : 0 < r := dist_nonneg.trans_lt hd
  have hg : |t| * gap v < r := by simpa only [gap,hv,sub_self,mul_zero] using hr
  have hg' := he.continuousAt.eventually (gt_mem_nhds hg)
  have hd' := (continuous_id.dist continuous_const).continuousAt.eventually (gt_mem_nhds hd)
  apply tendsto_nhds_unique ((hc.tendsto v).mono_left (nhdsWithin_le_nhds (s:={u | a2 u < 1})))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hg',
      mem_nhdsWithin_of_mem_nhds hd'] with u hu hx hx'
  have hz := hy t u ht hu hx' hx
  unfold F at hz
  simp [W,reading,hz]

private lemma hard_eq (h : C1 S) (hy : Clear S o n r N) (hv : a2 v = 1)
    (hd : dist v n < r) (ht : N < t) (ht₀ : 0 < t) :
    hard S o t v = response S o v := by
  have he (s : ℝ) (hs : s ∉ Ioc (-t) t) : W S o (s,v) = 0 := by
    apply clear_boundary h hy hv hd
    exact ht.trans_le (le_of_not_gt fun hu => hs ⟨(abs_lt.mp hu).1,(abs_lt.mp hu).2.le⟩)
  rw [hard,primitive,intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero he,response]

theorem single_cut (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hu : InteriorVoid S o 2)
    (hn : a2 n = 1) (hr : 0 < r) (hy : Clear S o n r N)
    (ht : N < t) (ht₀ : 0 < t) (hh : hard S o t n < 0) : BandChoice S o := by
  let e := -hard S o t n / 2
  have he : 0 < e := by unfold e; linarith
  have hn' : hard S o t n < -e := by unfold e; linarith
  obtain ⟨δ,hδ,hi⟩ := Metric.eventually_nhds_iff.mp
    ((h.hard_cont o t).continuousAt.eventually (gt_mem_nhds hn'))
  have hy' : Clear S o n (min r δ) t := fun z v hz hv hvn hg =>
    hy z v (ht.trans hz) hv (hvn.trans_le (min_le_left _ _)) (hg.trans_le (min_le_left _ _))
  apply scalar_band h hc hs ha hu hn (lt_min hr hδ) he t ht₀ hy'
  intro v hv hd T hT
  have h₀ := hd.trans_le (min_le_left _ _)
  rw [hard_eq h hy hv h₀ (ht.trans_le hT) (ht₀.trans_le hT),← hard_eq h hy hv h₀ ht ht₀]
  exact (hi (hd.trans_le (min_le_right _ _))).le

theorem single_cut_free (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hu : InteriorVoid S o 2) (hz : TraceFree S)
    (hn : a2 n = 1) (hr : 0 < r) (hy : Clear S o n r N)
    (ht : N < t) (ht₀ : 0 < t) (hh : hard S o t n < 0) : BandFloor S o := by
  apply (single_cut h hc hs ha hu hn hr hy ht ht₀ hh).tight h
  intro ε he
  refine ⟨fun _ => 0,integrable_zero _ _ _,?_⟩
  intro p _
  simp only [deficit,skew,F,hz _,sub_self,max_self,zero_add]
  exact he.le

#print axioms scalar_band
#print axioms clear_boundary
#print axioms single_cut
#print axioms single_cut_free

end Gravity.QEI.Flux.Virial.Outer
