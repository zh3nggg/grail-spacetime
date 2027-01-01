import Gpt.GravityAuditPulseBudget

/-!
Only the scalar timelike observable. The second radial primitive can be
cancelled in the interior by combining two real speed layers. A positive
coefficient is lost on the wider layer, leaving an explicitly observable
alternative if the late mass estimate fails. No timelike component
integral is set to zero.
-/

noncomputable section
namespace Gravity.QEI.Flux.Virial
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {b : Vel → ℝ} {v n : Vel}
variable {t δ R ε w N P r ρ κ γ A B L G M a : ℝ}

def response (S : Tensor) (o : Pt) (v : Vel) := ∫ t : ℝ, W S o (t,v)

def Boost (S : Tensor) (o : Pt) (n : Vel) (r w M : ℝ) :=
  ∃ᶠ v in ae (volume : Measure Vel), dist v n < r ∧ w < gap v ∧
    gap v < 2*w ∧ M < response S o v

def Capped (S : Tensor) (o : Pt) (n : Vel) (r : ℝ) :=
  ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ᵐ v : Vel, dist v n < r →
    0 < gap v → gap v < d → response S o v ≤ M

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


private lemma piece_integral (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (hz : TraceFree S) (o : Pt) (hb : Angular b A) (hx : ∀ j, ContDiff ℝ 1 (dx b j))
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) :
    Integrable (piece S o b R δ ε) ∧
    (∫ p, edge S o (η R) b δ p) = (∫ p, innerEdge S o R b ε p) +
      2 * ∫ p, piece S o b R δ ε p := by
  let m := piece S o b R δ ε
  have hp := hd.trans_le he
  have hi := edge_int h o (η_smooth R) (η_compact hr) hb.smooth hd
  have hj := innerEdge_int h o hb hr hp
  have hz' := cancellation h hc hs hz o (η_smooth R) (ts_reg R) (η_compact hr) hb.smooth hx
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
  refine ⟨im,?_⟩
  change _ = _ + 2 * ∫ p, m p
  linarith only [hh]


private lemma inner_ceiling (h : C1 S) (hn : a2 n = 1) (ha : 0 < a) (hr : 0 < r)
    (hs : 2 ≤ a*(r/2)^2) (hb : Angular (cap n a) A) (hL : 1 ≤ L) (hl : ∀ t, slope t ≤ L)
    (hR : 0 < R) (hw : 0 < w) (hw' : 2*w < 1) (hu : Hollow S o (R*w))
    (hm : 0 < M) (hq : ¬Boost S o n r w M) :
    (∫ p, innerEdge S o R (cap n a) w p) ≤ 12*M*L*unitSize := by
  let c := 1-2*w
  have hc : 0 < c := sub_pos.mpr hw'
  have hc' : c < 1 := sub_lt_self _ (by positivity)
  have hc₂ : c^2 ≤ c := by nlinarith
  obtain ⟨hi,hx⟩ := ball_scaled hc
  let q := ballWeight - fun z => ballWeight (c⁻¹ • z)
  have hq₀ (v : Vel) : 0 ≤ q v := by
    apply sub_nonneg.mpr
    by_cases hz : a2 (c⁻¹ • v) < 1
    · have h' := (((inner_ball hc _).mp hz).trans_le hc₂).trans hc'
      simp [ballWeight,hz,h']
    simp only [ballWeight,Set.indicator_of_notMem
      (show c⁻¹ • v ∉ {z | a2 z < 1} from hz)]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have ht := innerEdge_int h o hb hR hw
  have ht' : Integrable (innerEdge S o R (cap n a) w)
      ((volume : Measure ℝ).prod (volume : Measure Vel)) := ht
  have hp := zero_lt_one.trans_le hL
  have hg := (ballWeight_int.sub hi).const_mul (2*M*L/w)
  rw [chart_integral ht]
  apply le_trans (b := ∫ v, (2*M*L/w) * q v)
  · apply integral_mono_ae ht'.integral_prod_right hg
    unfold Boost at hq
    rw [not_frequently] at hq
    filter_upwards [hq] with v hv
    have hh : 0 ≤ 2*M*L/w*q v := mul_nonneg (by positivity) (hq₀ _)
    change (∫ t, innerEdge S o R (cap n a) w (t,v)) ≤ 2*M*L/w*q v
    by_cases hz : broad w v = 0
    · simpa only [innerEdge,hz,mul_zero,zero_mul,integral_zero] using hh
    by_cases hψ : cap n a v = 0
    · simpa only [innerEdge,hψ,mul_zero,zero_mul,integral_zero] using hh
    obtain ⟨h₁,h₂⟩ := broad_live hw hz
    have hv₀ : a2 v < 1 := sub_pos.mp (hw.trans h₁)
    have h₃ : dist v n < r := (cap_near hn ha (half_pos hr) hs hv₀.le hψ).trans
      (half_lt_self hr)
    have h₄ : response S o v ≤ M :=
      le_of_not_gt fun h₅ => hv ⟨h₃,h₁,h₂,h₅⟩
    have h₅ : q v = 1 := by
      have hh : ¬ a2 (c⁻¹ • v) < 1 := mt (inner_ball hc _).mp (by
        unfold gap at h₂
        have h₇ : c < a2 v := by unfold c; linarith
        exact (hc₂.trans h₇.le).not_gt)
      simp [q,ballWeight,hv₀,hh]
    have heq (t : ℝ) : innerEdge S o R (cap n a) w (t,v) =
        2 * cap n a v * broad w v * W S o (t,v) := by
      rcases le_or_gt |t| R with ht|ht
      · simp [innerEdge,η_core hR ht]
      have h₀ : R*w < |t| * gap v := mul_lt_mul_of_pos_of_nonneg' ht h₁.le hw (abs_nonneg _)
      simp [innerEdge,hu (t,v) h₀]
    simp_rw [heq]
    rw [integral_const_mul,h₅,mul_one]
    have h₆ : broad w v ≤ L/w := div_le_div_of_nonneg_right (hl _) hw.le
    have hp' := broad_nonneg hw v
    have hb' := hb.pos v
    calc
      _ ≤ 2 * cap n a v * broad w v * M := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ ≤ 2 * 1 * (L/w) * M := by gcongr; exact hb.small v
      _ = _ := by ring
  rw [integral_const_mul]
  unfold q
  rw [integral_sub' ballWeight_int hi,hx]
  change 2*M*L/w * (unitSize-c^3*unitSize) ≤ _
  have hz : 1-c^3 ≤ 6*w := by
    have hu : 1-c^3 ≤ 3*(1-c) := by
      nlinarith only [mul_nonneg (sq_nonneg (1-c)) (show 0 ≤ c+2 by linarith)]
    have hc₀ : 1-c = 2*w := by unfold c; ring
    linarith only [hu,hc₀]
  calc
    _ ≤ 2*M*L/w*(6*w*unitSize) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hz unitSize_nonneg]
    _ = _ := by field_simp; ring

private lemma mixing {H c : ℝ} (hd : 0 < δ) (he : δ ≤ ε) (hw : 16*ε ≤ w)
    (hH : 0 ≤ H) (hC : 32*H*ε ≤ c*w) :
    ∃ j : ℝ, |j| ≤ 1/2 ∧ |j| *H ≤ c/4 ∧
      j * bump δ w (2*w) = bump δ ε (2*ε) := by
  have hp := hd.trans_le he
  have hw' : 0 < w := by linarith
  have hy := bump_large hd he (by linarith : 2*ε ≤ w)
  have hy' : 0 < bump δ w (2*w) := by linarith
  let j := bump δ ε (2*ε) / bump δ w (2*w)
  have h₀ : j * bump δ w (2*w) = bump δ ε (2*ε) := div_mul_cancel₀ _ hy'.ne'
  have hj : |j| *w ≤ 8*ε := by
    have hh := congrArg (fun x : ℝ => |x|) h₀
    rw [abs_mul,abs_of_pos hy'] at hh
    linarith only [hh,bump_bound hd he (2*ε),mul_le_mul_of_nonneg_left hy (abs_nonneg j)]
  refine ⟨j,?_,?_,h₀⟩
  · apply le_of_mul_le_mul_right _ hw'
    linarith
  apply le_of_mul_le_mul_right _ hw'
  linarith only [hC,mul_le_mul_of_nonneg_right hj hH]

set_option maxHeartbeats 600000 in
private lemma mix_charge {j : ℝ} (h : C1 S) (hn : a2 n = 1) (ha : 0 < a) (hr : 0 < r)
    (hs : 2 ≤ a*(r/2)^2) (hy : Clear S o n r N) (hP : P ≤ 2*R) (hxP : P*(2*w) < r)
    (hyA : 0 < allowance A B L G) (hb : Angular (cap n a) A)
    (hB : ∀ v, a2 v ≤ 1 → gradSize (cap n a) v ≤ B)
    (hL : 1 ≤ L) (hl : ∀ t, slope t ≤ L) (hG : 1 ≤ G)
    (ht : ∀ t, |t| ≤ 2*R →
      |η R t| ≤ G ∧ |ts (η R) t| ≤ G ∧ |ts (ts (η R)) t| ≤ G)
    (hR : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) (hw : ε ≤ w)
    (hj : |j| ≤ 1/2) (hj' : j * bump δ w (2*w) = bump δ ε (2*ε))
    (i₁ : Integrable (piece S o (cap n a) R δ ε)) (i₂ : Integrable (piece S o (cap n a) R δ w)) :
    |(∫ p, piece S o (cap n a) R δ ε p) - j * (∫ p, piece S o (cap n a) R δ w p)| ≤
      allowance A B L G * (ε+w) *
        (volumeCost S o N + (volumeCost S o (2*R) - volumeCost S o P)) := by
  have hp := hd.trans_le he
  have hw' := hp.trans_le hw
  rw [← confined_mass h,← confined_mass h,← confined_mass h,
    ← integral_sub' (confined_int h o _) (confined_int h o _),
    ← integral_add (confined_int h o _) ((confined_int h o _).sub (confined_int h o _)),
    ← integral_const_mul,← integral_const_mul,← integral_sub i₁ (i₂.const_mul j)]
  have hf := ((confined_int h o N).add
    ((confined_int h o (2*R)).sub (confined_int h o P))).const_mul (allowance A B L G * (ε+w))
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (i₁.sub (i₂.const_mul j)).abs hf
  intro p
  simp only [Pi.add_apply,Pi.sub_apply]
  have hN : 0 ≤ confined S o N p := Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _
  have hR' : 0 ≤ confined S o (2*R) p := Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _
  have hPR : confined S o P p ≤ confined S o (2*R) p := by
    by_cases hz : p ∈ window P
    · rw [confined,Set.indicator_of_mem hz,confined,Set.indicator_of_mem
        (show p ∈ window (2*R) from ⟨abs_le.mp ((abs_le.mpr hz.1).trans hP),hz.2⟩)]
    rw [confined,Set.indicator_of_notMem hz]
    exact hR'
  have hzero := mul_nonneg (show 0 ≤ allowance A B L G * (ε+w) by positivity)
    (add_nonneg hN (sub_nonneg.mpr hPR))
  rcases le_or_gt (2*w) (gap p.2) with hv|hv
  · rcases p with ⟨t,v⟩
    rw [piece_deep hd he ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans hv),
      piece_deep hd (he.trans hw) hv,← mul_assoc j,hj',sub_self,abs_zero]
    exact hzero
  by_cases hcut : p ∈ window P ∧ N < |p.1|
  · have hv' : a2 p.2 < 1 := hcut.1.2
    have hdist : |p.1| * gap p.2 < r :=
      (mul_le_mul (abs_le.mpr hcut.1.1) hv.le
        (sub_pos.mpr hv').le (le_trans (abs_nonneg _) (abs_le.mpr hcut.1.1))).trans_lt hxP
    rcases lt_or_ge (dist p.2 n) r with hvn|hvn
    · have h₀ := hy p.1 p.2 hcut.2 hv' hvn hdist
      rw [piece_zero h₀,piece_zero h₀,mul_zero,sub_zero,abs_zero]
      exact hzero
    rw [piece_far hn ha hr hs hv' hvn,piece_far hn ha hr hs hv' hvn,mul_zero,sub_zero,abs_zero]
    exact hzero
  have hPN : confined S o P p ≤ confined S o N p := by
    by_cases hx : p ∈ window P
    · have htN : |p.1| ≤ N := le_of_not_gt fun hw' => hcut ⟨hx,hw'⟩
      rw [confined,Set.indicator_of_mem hx,confined,Set.indicator_of_mem
        (show p ∈ window N from ⟨abs_le.mp htN,hx.2⟩)]
    rw [confined,Set.indicator_of_notMem hx]
    exact hN
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have h₁ := remnant_bound S o hb hB hL hl hG ht hR hd he p
  have h₂ := remnant_bound S o hb hB hL hl hG ht hR hd (he.trans hw) p
  have hj₁ : |j| ≤ 1 := by linarith
  apply (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) hj₁).trans h₂)).trans
  rw [← add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hPN]) (by positivity)

private lemma forced {E I J X Y j H c T : ℝ} (hc : 0 < c)
    (hE : E ≤ -c) (hI : 0 ≤ I) (hJ : 0 ≤ J) (hH : J ≤ H)
    (hj : |j| ≤ 1/2) (hj' : |j| *H ≤ c/4)
    (h₁ : E = I + 2*X) (h₂ : E = J + 2*Y) (ht : |X-j*Y| ≤ T) : c/8 ≤ T := by
  have ha := mul_le_mul_of_nonneg_right (le_abs_self j) hJ
  have hb := mul_le_mul_of_nonneg_left hH (abs_nonneg j)
  have he : 1/2 ≤ 1-j := by linarith [(abs_le.mp hj).2]
  have hw : (1-j)*E ≤ -(c/2) := by
    linarith only [mul_le_mul_of_nonneg_left hE
      (show 0 ≤ 1-j by linarith only [he]),mul_le_mul_of_nonneg_right he hc.le]
  linarith only [hI,hw,h₁,ha,hb,hj',congrArg (fun z => j*z) h₂,(abs_le.mp ht).1]

/- At every large cutoff either there is a linear lower bound on
the late volume cost, or an arbitrary prescribed timelike response
is exceeded on a set of positive outer measure in a specified gap band. -/
set_option maxHeartbeats 800000 in
theorem boost_choice (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hz : TraceFree S) (hu : InteriorVoid S o 2)
    (hn : a2 n = 1) (hr : 0 < r) (hε : 0 < ε) (N : ℝ) (hy : Clear S o n r N)
    (hh : ∀ v, a2 v = 1 → dist v n < r → ∀ t, N ≤ t → hard S o t v ≤ -ε)
    (hM : 0 < M) :
    ∃ c γ L : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧ 0 < L ∧ ∀ᶠ U in atTop,
      c*U ≤ volumeCost S o U - volumeCost S o (γ*U) ∨ Boost S o n r (L/U) M := by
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

  let c₀ := c*(ε/2)
  have h₀ : 0 < c₀ := by unfold c₀; positivity
  let H := 12*M*L*unitSize + 1
  have hH : 0 < H := by have := unitSize_nonneg; unfold H; positivity
  let D := 16+32*H/c₀
  have hD : 16 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD₀ : 0 < D := by linarith
  have hDc : 32*H ≤ c₀*D := by
    have hh := (div_le_iff₀ h₀).mp (show 32*H/c₀ ≤ D from le_add_of_nonneg_left (by norm_num))
    linarith
  let γ := min (1/2) (r/(32*D))
  have hg : 0 < γ := by unfold γ; positivity
  have hg' : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let Z := 8*m*(1+D)
  have hZ : 0 < Z := by unfold Z; positivity
  have hτ : Tendsto (fun U : ℝ => Z*volumeCost S o N / U) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨c₀/16/Z,γ,8*D,by positivity,hg,hg',by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (16*D),eventually_ge_atTop (2*N),
    hτ.eventually (gt_mem_nhds (show 0 < c₀/16 by positivity))] with U hU' hN hcost
  refine or_iff_not_imp_right.mpr ?_
  intro hnB
  have hU : 0 < U := by linarith
  let R := U/2
  have hR : 0 < R := half_pos hU
  have hR' : N ≤ R := by unfold R; linarith
  obtain ⟨d',hd',hne⟩ := near_bound h hn (zero_lt_one.trans_le he) hp hr hx hε hR
    (o := o) (fun v hv hw t ht => hh v hv hw t (hR'.trans ht))
  let s := 4/R
  let w := 8*D/U
  have hsw : w = D*s := by unfold w s R; ring
  have hs₀ : 0 < s := by unfold s; positivity
  have hw : 16*s ≤ w := hsw.symm ▸ mul_le_mul_of_nonneg_right hD hs₀.le
  have hw' : 2*w < 1 := by
    unfold w
    rw [← mul_div_assoc,div_lt_one hU]
    linarith
  have hws : s ≤ w := by linarith
  have hw₀ := hs₀.trans_le hws
  let δ := min (min d d') s
  have hδ : 0 < δ := lt_min (lt_min hd hd') hs₀
  have hδ' : δ ≤ s := min_le_right _ _
  have hP : γ*(2*R) ≤ 2*R := mul_le_of_le_one_left (by positivity) hg'.le
  have hxP : γ*(2*R)*(2*w) < r := by
    rw [show γ*(2*R)*(2*w) = γ*(16*D) by unfold w R; field_simp; ring]
    have h₅ := (le_div_iff₀ (show 0 < 32*D by positivity)).mp
      (show γ ≤ r/(32*D) from min_le_right _ _)
    linarith
  obtain ⟨j,hj,hj',hj₂⟩ := mixing hδ hδ' hw hH.le (c:=c₀) (by
    rw [hsw,← mul_assoc c₀]
    exact mul_le_mul_of_nonneg_right hDc hs₀.le)
  obtain ⟨i₁,e₁⟩ := piece_integral h hc hs hz o hp (cap_deriv_reg n a) hR hδ hδ'
  obtain ⟨i₂,e₂⟩ := piece_integral h hc hs hz o hp (cap_deriv_reg n a) hR hδ (hδ'.trans hws)
  have hm' := mix_charge h hn (zero_lt_one.trans_le he) hr hx hy hP hxP hm hp hB'
    hL hL' hG (hG' R hR) hR hδ hδ' hws hj hj₂ i₁ i₂
  have hu₁ : Hollow S o (R*s) := by
    rw [show R*s = 2*2 by unfold s; rw [mul_div_cancel₀ _ hR.ne']; norm_num]
    exact hollow_of_void hu
  have hu₂ : Hollow S o (R*w) :=
    fun p hz => hu₁ p ((mul_le_mul_of_nonneg_left hws hR.le).trans_lt hz)
  have he₁ := innerEdge_nonnegative h ha hp hR hs₀ hu₁
  have he₂ := innerEdge_nonnegative h ha hp hR hw₀ hu₂
  have h₁ := inner_ceiling h hn (zero_lt_one.trans_le he) hr hx hp hL hL' hR hw₀ hw' hu₂ hM hnB
  have h₂ := hne δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := mul_le_mul_of_nonpos_right
    (hl δ hδ ((min_le_left _ _).trans (min_le_left _ _))) (show -(ε/2) ≤ 0 by linarith)
  have hh' := forced h₀ (hI:=he₁) (hJ:=he₂)
    (hH:=h₁.trans (le_add_of_nonneg_right zero_le_one))
    (hj:=hj) (hj':=hj') (h₁:=e₁) (h₂:=e₂) (ht:=hm') (by unfold c₀; linarith only [h₂,h₃])
  rw [show 2*R = U from by unfold R; ring] at hh'
  have hf : c₀/8 ≤ Z*volumeCost S o N/U +
      Z*(volumeCost S o U-volumeCost S o (γ*U))/U := by
    apply hh'.trans_eq
    unfold Z m w s R
    ring
  have hf' : c₀/16 ≤ Z*(volumeCost S o U-volumeCost S o (γ*U))/U := by
    linarith only [hf,hcost]
  rw [le_div_iff₀ hU] at hf'
  rw [div_mul_eq_mul_div,div_le_iff₀ hZ,mul_comm (_ - _)]
  exact hf'

theorem capped_floor (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hz : TraceFree S) (hu : InteriorVoid S o 2)
    (hn : a2 n = 1) (hr : 0 < r) (hε : 0 < ε) (N : ℝ) (hy : Clear S o n r N)
    (hh : ∀ v, a2 v = 1 → dist v n < r → ∀ t, N ≤ t → hard S o t v ≤ -ε)
    (hb : Capped S o n r) : BandFloor S o := by
  obtain ⟨M,d,hM,hd,hb⟩ := hb
  obtain ⟨c,γ,L,hc₀,hγ,hγ',hL,hU⟩ := boost_choice h hc hs ha hz hu hn hr hε N hy hh hM
  refine ⟨c,γ,hc₀,hγ,hγ',?_⟩
  filter_upwards [hU,eventually_gt_atTop (2*L/d),eventually_gt_atTop (0:ℝ)] with U hu h₀ h₁
  apply hu.resolve_right
  have he : 2*(L/U) < d := by
    rw [← mul_div_assoc,div_lt_iff₀ h₁,mul_comm d]
    exact (div_lt_iff₀ hd).mp h₀
  unfold Boost
  rw [not_frequently]
  filter_upwards [hb] with v hv
  rintro ⟨ha',h₁',h₂',h₃'⟩
  exact h₃'.not_ge (hv ha' (lt_trans (by positivity) h₁') (h₂'.trans he))

/-! Coordinate time enters the narrow speed layers. The physical response
is taken in proper time and with unit future timelike tangent. -/

def lorentz (v : Vel) := (Real.sqrt (gap v))⁻¹
def observer (v : Vel) := lorentz v • driver v
def proper (S : Tensor) (o : Pt) (v : Vel) :=
  ∫ τ : ℝ, reading S (affine o (observer v) τ) (observer v)

theorem observer_unit (hv : a2 v < 1) :
    Future (observer v) ∧ (observer v 0)^2 - Gravity.QEI.Cone.sq (observer v) = 1 := by
  have hg : 0 < gap v := sub_pos.mpr hv
  have hg' : 0 < lorentz v := by unfold lorentz; positivity
  have ht : observer v 0 = lorentz v := by simp [observer]
  have hs : Gravity.QEI.Cone.sq (observer v) = (lorentz v)^2 * a2 v := by
    simp [Gravity.QEI.Cone.sq,observer,a2,mul_pow,Finset.mul_sum]
  have he : (observer v 0)^2 - Gravity.QEI.Cone.sq (observer v) = 1 := by
    rw [ht,hs,show (lorentz v)^2-(lorentz v)^2*a2 v = (lorentz v)^2*(1-a2 v) by ring]
    change (lorentz v)^2 * gap v = 1
    rw [lorentz,inv_pow,Real.sq_sqrt hg.le,inv_mul_cancel₀ hg.ne']
  exact ⟨⟨by rwa [ht],by linarith⟩,he⟩

private lemma proper_eval (S : Tensor) (o : Pt) (v : Vel) (t : ℝ) :
    reading S (affine o (observer v) t) (observer v) =
      (lorentz v)^2 * W S o (lorentz v * t,v) := by
  have hq : affine o (observer v) t = ray o (lorentz v*t,v) := by
    funext i
    simp only [affine,observer,Pi.smul_apply,smul_eq_mul,ray]
    ring
  rw [hq,W]
  simp only [reading,observer,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem proper_response (S : Tensor) (o : Pt) (hv : a2 v < 1) :
    proper S o v = lorentz v * response S o v := by
  have hg : 0 < gap v := sub_pos.mpr hv
  have hp : 0 < lorentz v := by unfold lorentz; positivity
  unfold proper
  simp_rw [proper_eval]
  rw [integral_const_mul]
  have he := Measure.integral_comp_mul_left (fun x => W S o (x,v)) (lorentz v)
  rw [abs_inv,smul_eq_mul,abs_of_pos hp] at he
  rw [he,response]
  field_simp

theorem boost_proper {w M : ℝ} (hw : 0 < w) (hb : Boost S o n r w M) :
    ∃ᶠ v in ae (volume : Measure Vel), dist v n < r ∧ w < gap v ∧
      gap v < 2*w ∧ Future (observer v) ∧ (observer v 0)^2 - Gravity.QEI.Cone.sq (observer v) = 1 ∧
        M * lorentz v < proper S o v := by
  apply hb.mono
  intro v hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hv
  have hx : 0 < gap v := hw.trans h₂
  have hy : a2 v < 1 := sub_pos.mp hx
  refine ⟨h₁,h₂,h₃,(observer_unit hy).1,(observer_unit hy).2,?_⟩
  rw [proper_response S o hy,mul_comm M]
  exact mul_lt_mul_of_pos_left h₄ (by unfold lorentz; positivity)

theorem response_integrable (h : C1 S) (hu : InteriorVoid S o 2) (hv : a2 v < 1) :
    Integrable (fun t => W S o (t,v)) ∧
    Integrable (fun τ => reading S (affine o (observer v) τ) (observer v)) := by
  have hg : 0 < gap v := sub_pos.mpr hv
  have hp : 0 < lorentz v := by unfold lorentz; positivity
  have hi : Integrable (fun t => W S o (t,v)) := by
    apply (h.one_cont o v).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2*2/gap v)) (b := 2*2/gap v))
    intro t ht
    apply abs_le.mp
    exact le_of_not_gt (fun hn => ht (hollow_of_void hu (t,v) ((div_lt_iff₀ hg).mp hn)))
  refine ⟨hi,?_⟩
  simp_rw [proper_eval]
  exact ((hi.comp_smul hp.ne').const_mul ((lorentz v)^2))

#print axioms response_integrable
#print axioms boost_choice
#print axioms capped_floor
#print axioms observer_unit
#print axioms proper_response
#print axioms boost_proper

end Gravity.QEI.Flux.Virial
