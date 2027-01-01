import Gpt.GravityAuditTraceScale

/-!
A full late annulus bound without a pointwise upper bound. The extra
hypotheses are exact timelike component cancellation and a common open
tube on which the late light rays vanish. The first removes the part
of the virial remainder away from the boundary of the velocity ball.
The second removes the intermediate time range in the remaining layer.
-/

noncomputable section
namespace Gravity.QEI.Flux.Virial
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {b : Vel → ℝ} {v n : Vel}
variable {t δ R ε N P r ρ κ γ A B L G : ℝ}

def ZeroLines (S : Tensor) (o : Pt) :=
  ∀ v, a2 v < 1 → ∀ i j,
    Integrable (fun t => F S o i j (t,v)) ∧ (∫ t, F S o i j (t,v)) = 0

def Clear (S : Tensor) (o : Pt) (n : Vel) (r N : ℝ) :=
  ∀ (t : ℝ) (v : Vel), N < |t| → a2 v < 1 → dist v n < r →
    |t| * gap v < r → ∀ i j, F S o i j (t,v) = 0

def BandFloor (S : Tensor) (o : Pt) :=
  ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧ ∀ᶠ U in atTop,
    c*U ≤ volumeCost S o U - volumeCost S o (γ*U)


/-- The second alternative measures only negative trace at late times and
only within a speed gap 16/U of the light cone. -/
def lateFee (S : Tensor) (o : Pt) (U P : ℝ) :=
  (∫ p, leak S o U (4*4/U) p) - ∫ p, leak S o P (4*4/U) p

def BandChoice (S : Tensor) (o : Pt) :=
  ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧ ∀ᶠ U in atTop,
    c*U ≤ volumeCost S o U - volumeCost S o (γ*U) ∨ c ≤ lateFee S o U (γ*U)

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

lemma leak_local_vanish (h : C1 S) (o : Pt) (N : ℝ) :
    Tendsto (fun U : ℝ => ∫ p, leak S o N (4*4/U) p) atTop (𝓝 0) := by
  refine (skin_vanish (shadow_local h o N) 4).congr' ?_
  filter_upwards [eventually_ge_atTop N] with U hU
  apply integral_congr_ae
  filter_upwards with p
  by_cases hx : p ∈ window N
  · have hh : p ∈ window U := ⟨abs_le.mp ((abs_le.mpr hx.1).trans hU),hx.2⟩
    simp [leak,skin,hx,hh,confined,shadow_value,Set.indicator]
  have hh : p ∉ skin N (4*4/U) := fun h => hx h.1
  rw [leak,Set.indicator_of_notMem hh]
  by_cases hu : p ∈ skin U (4*4/U)
  · rw [Set.indicator_of_mem hu,confined,Set.indicator_of_notMem hx]
  rw [Set.indicator_of_notMem hu]

theorem lateFee_mass {P U : ℝ} (h : C1 S) (o : Pt) (hp : P ≤ U) :
    lateFee S o U P ≤ volumeCost S o U - volumeCost S o P := by
  rw [lateFee,← confined_mass h,← confined_mass h,
    ← integral_sub (leak_int h o _ _) (leak_int h o _ _),
    ← integral_sub (confined_int h o _) (confined_int h o _)]
  apply integral_mono ((leak_int h o _ _).sub (leak_int h o _ _))
    ((confined_int h o _).sub (confined_int h o _))
  intro p
  simp only [Pi.sub_apply]
  by_cases hv : p ∈ window P
  · have hu : p ∈ window U := ⟨abs_le.mp ((abs_le.mpr hv.1).trans hp),hv.2⟩
    simp [leak,skin,hv,hu,confined,Set.indicator]
  have hx : p ∉ skin P (4*4/U) := fun hn => hv hn.1
  unfold confined leak
  rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem hx,sub_zero,sub_zero]
  by_cases hu : p ∈ skin U (4*4/U)
  · have hh := shadow_bound S o p
    have hi : p ∈ inside := hu.1.2
    rw [mask,mask,shadow_value,Set.indicator_of_mem hi,Set.indicator_of_mem hi] at hh
    rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu.1]
    exact hh
  rw [Set.indicator_of_notMem hu]
  exact Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _

theorem BandChoice.tight (h : C1 S) (hf : BandChoice S o) (ht : TraceTight S o) :
    BandFloor S o := by
  obtain ⟨c,γ,hc,hγ,hγ',hu⟩ := hf
  refine ⟨c,γ,hc,hγ,hγ',?_⟩
  filter_upwards [hu,(ht.vanish h (by norm_num : (0:ℝ) < 4)).eventually
    (gt_mem_nhds hc)] with U hU hu'
  apply hU.resolve_right
  have hp := integral_nonneg (μ := volume) (leak_pos S o (γ*U) (4*4/U))
  unfold charge at hu'
  unfold lateFee
  linarith

theorem BandChoice.area (h : C1 S) (hf : BandChoice S o) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧ ∀ᶠ U in atTop,
      c ≤ volumeCost S o U - volumeCost S o (γ*U) := by
  obtain ⟨c,γ,hc,hγ,hγ',hu⟩ := hf
  refine ⟨c,γ,hc,hγ,hγ',?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ)] with U hU hu'
  exact hU.elim ((le_mul_of_one_le_right hc.le hu').trans) (fun hb => hb.trans
    (lateFee_mass h o (mul_le_of_le_one_left (zero_le_one.trans hu') hγ'.le)))

private lemma time_full (hR : 0 < R) (ht : |t| < R) :
    η R t = 1 ∧ ts (η R) t = 0 ∧ ts (ts (η R)) t = 0 := by
  have h : η R =ᶠ[𝓝 t] (fun _ => 1) :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono
      (fun _ hu => η_core hR hu.le)
  have h' : ts (η R) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [h.eventuallyEq_nhds] with x hx
    rw [ts,hx.deriv_eq]
    simp
  refine ⟨h.self_of_nhds,h'.self_of_nhds,?_⟩
  rw [ts,h'.deriv_eq]
  simp

private def Vanishing (f : ℝ → ℝ) : Prop := Integrable f ∧ (∫ p, f p) = 0

private lemma Vanishing.plus {f g : ℝ → ℝ} (hf : Vanishing f) (hg : Vanishing g) :
    Vanishing (fun p => f p + g p) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]⟩

private lemma Vanishing.total {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, Vanishing (f i)) :
    Vanishing (fun p => ∑ i, f i p) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (hf i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hf i).1)]
  exact Finset.sum_eq_zero fun i _ => (hf i).2


private lemma Vanishing.scale {f : ℝ → ℝ} (hf : Vanishing f) (c : ℝ) :
    Vanishing (fun t => c * f t) :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul,hf.2,mul_zero]⟩

private lemma vanish_stream (hz : ZeroLines S o) (hv : a2 v < 1) (i : Fin 3) (j : Fin 4) :
    Vanishing (fun t => stream S o i j (t,v)) := by
  have hf (i j) : Vanishing (fun t => F S o i j (t,v)) := hz v hv i j
  exact (hf _ _).plus ((hf _ _).scale (v i))

private lemma vanish_ang (hz : ZeroLines S o) (hv : a2 v < 1) (b : Vel → ℝ) :
    Vanishing (fun t => ang S o b (t,v)) :=
  Vanishing.total (fun i => (vanish_stream hz hv i 0).scale (dx b i v))

private lemma vanish_bent (hz : ZeroLines S o) (hv : a2 v < 1) (b : Vel → ℝ) :
    Vanishing (fun t => bent S o b (t,v)) :=
  Vanishing.total (fun j => Vanishing.total (fun i =>
    ((vanish_stream hz hv i j.succ).plus ((vanish_stream hz hv i 0).scale (v j))).scale
      (dx (dx b j) i v)))

theorem empty_chart (hu : InteriorVoid S o r) (ht : 2*r < |t| * gap v) :
    ∀ i j, F S o i j (t,v) = 0 := by
  have hx : |t| * Real.sqrt (a2 v) + r < |t| := by
    have hh := mul_nonneg (abs_nonneg t) (sq_nonneg (1-Real.sqrt (a2 v)))
    unfold gap at ht
    nlinarith only [ht,hh,congrArg (fun w => |t| * w) (Real.sq_sqrt (a2_pos v))]
  have hy : Real.sqrt (a2 (t • v)) + r < |t| := by
    rw [a2_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
    exact hx
  have he : ray o (t,v) = o + Fin.cases t (t • v) := by
    funext j
    cases j using Fin.cases <;> simp [ray,affine]
  simp only [F,he]
  exact hu _ _ hy

private def term (S : Tensor) (o : Pt) (b : Vel → ℝ) (R δ ε : ℝ) (z : Chart) :=
  remnant S o (η R) b (low δ ε) (mid δ ε) (high δ ε) z +
    η R z.1 * b z.2 * mid δ ε z.2 * skew S o z

private lemma term_off {p : Chart} (he : ∀ i j, F S o i j p = 0) :
    term S o b R δ ε p = 0 := by
  simp [term,remnant,ang,bent,C,stream,skew,he]

private lemma deep_line (hz : ZeroLines S o) (hu : InteriorVoid S o 2)
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) (hk : R*ε = 4)
    (hv : 2*ε ≤ gap v) :
    (∫ t, term S o b R δ ε (t,v)) = 0 := by
  have hp := hd.trans_le he
  have hi : a2 v < 1 := sub_pos.mp (show 0 < gap v by linarith)
  have hm : mid δ ε v = 0 := by rw [mid,spread_out hd he (Or.inr hv),mul_zero]
  have hb : broad ε v = 0 := by
    by_contra hn
    exact hv.not_gt (broad_live hp hn).2
  have hg : high δ ε v = 0 := by
    unfold gap at hv
    rw [high,hb,K_core hd (by linarith),sub_zero]
  have hf : Vanishing (fun t => F S o 0 0 (t,v)) := hz v hi 0 0
  have hx := ((hf.scale (2*low δ ε v*b v)).plus
    ((vanish_ang hz hi b).scale (4*low δ ε v))).plus
    ((vanish_bent hz hi b).scale (low δ ε v))
  refine Eq.trans ?_ hx.2
  apply integral_congr_ae
  filter_upwards with t
  rcases lt_or_ge |t| R with ht|ht
  · obtain ⟨h₁,h₂,h₃⟩ := time_full hr ht
    simp only [term,remnant,hm,hg,h₁,h₂,h₃]
    ring
  have h₀ : 2*2 < |t| * gap v := by
    have hh := mul_le_mul ht hv (by positivity) (abs_nonneg _)
    linarith
  have hh := empty_chart hu h₀
  rw [term_off hh]
  simp [ang,bent,C,stream,hh]

private def deep (ε : ℝ) : Set Chart := {z | 2*ε ≤ gap z.2}

private lemma remove_deep (hz : ZeroLines S o) (hu : InteriorVoid S o 2)
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) (hk : R*ε = 4)
    (hm : Integrable (term S o b R δ ε)) :
    Integrable ((deep ε)ᶜ.indicator (term S o b R δ ε)) ∧
    (∫ p, (deep ε)ᶜ.indicator (term S o b R δ ε) p) = ∫ p, term S o b R δ ε p := by
  have hx : MeasurableSet (deep ε) := measurableSet_le measurable_const
    (gap_reg.continuous.comp continuous_snd).measurable
  have hi := hm.indicator hx.compl
  refine ⟨hi,?_⟩
  rw [chart_integral hi,chart_integral hm]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : 2*ε ≤ gap v
  · have hh (t : ℝ) : (t,v) ∉ (deep ε)ᶜ := fun h => h hv
    simp only [Set.indicator_of_notMem (hh _),integral_zero,deep_line hz hu hr hd he hk hv]
  have hh (t : ℝ) : (t,v) ∈ (deep ε)ᶜ := hv
  simp only [Set.indicator_of_mem (hh _)]

private lemma dx_off (hf : b =ᶠ[𝓝 v] (fun _ => 0)) (i : Fin 3) : dx b i v = 0 := by
  rw [dx,D,hf.fderiv_eq]
  simp

private lemma term_far {a : ℝ} (hn : a2 n = 1) (ha : 0 < a) (hr : 0 < r)
    (hs : 2 ≤ a*(r/2)^2) (hv : a2 v < 1) (hh : r ≤ dist v n) :
    term S o (cap n a) R δ ε (t,v) = 0 := by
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
  simp [term,remnant,hc.self_of_nhds,ang,bent,dx_off hc,hd]

set_option maxHeartbeats 600000 in
private lemma band_compare {a : ℝ} (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hz : ZeroLines S o) (hu : InteriorVoid S o 2)
    (hn : a2 n = 1) (ha' : 0 < a) (hv : 0 < r) (hs' : 2 ≤ a*(r/2)^2)
    (hy : Clear S o n r N) (hP : P ≤ 2*R) (hxP : P*(2*ε) < r)
    (hyA : 0 < allowance A B L G) (hb : Angular (cap n a) A) (hx : ∀ j, ContDiff ℝ 1 (dx (cap n a) j))
    (hB : ∀ v, a2 v ≤ 1 → gradSize (cap n a) v ≤ B)
    (hL : 1 ≤ L) (hl : ∀ t, slope t ≤ L) (hG : 1 ≤ G)
    (ht : ∀ t, |t| ≤ 2*R →
      |η R t| ≤ G ∧ |ts (η R) t| ≤ G ∧ |ts (ts (η R)) t| ≤ G)
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) (hk : R*ε = 4) :
    -(2 * allowance A B L G * ε * 
      (volumeCost S o N + (volumeCost S o (2*R) - volumeCost S o P))) -
      ((∫ p, leak S o N (2*ε) p) + ((∫ p, leak S o (2*R) (2*ε) p) -
        ∫ p, leak S o P (2*ε) p)) ≤
      ∫ p, edge S o (η R) (cap n a) δ p := by
  let m := term S o (cap n a) R δ ε
  have hp := hd.trans_le he
  have hi := edge_int h o (η_smooth R) (η_compact hr) hb.smooth hd
  have hj := innerEdge_int h o hb hr hp
  have hz' := signed_cancellation h hc hs o (η_smooth R) (ts_reg R) (η_compact hr) hb.smooth hx
    (low_rad hd he) (mid_rad hd he)
  let q := fun z : Chart => η R z.1 * (cap n a) z.2 * high δ ε z.2 * W S o z
  have heq : q = fun z => (edge S o (η R) (cap n a) δ z - innerEdge S o R (cap n a) ε z) * (1/2:ℝ) := by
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
  obtain ⟨il,el⟩ := remove_deep hz hu hr hd he hk im
  have hu' : Hollow S o (R*ε) := by
    rw [hk]
    rw [show (4:ℝ) = 2*2 by norm_num]
    exact hollow_of_void hu
  have hxl : 0 ≤ allowance A B L G * ε := (mul_pos hyA hp).le
  have hk' : -(allowance A B L G * ε) *
      (volumeCost S o N + (volumeCost S o (2*R) - volumeCost S o P)) +
      -(1/2) * ((∫ p, leak S o N (2*ε) p) + ((∫ p, leak S o (2*R) (2*ε) p) -
        ∫ p, leak S o P (2*ε) p)) ≤ ∫ z, m z := by
    rw [← el,← confined_mass h,← confined_mass h,← confined_mass h,
      ← integral_sub' (confined_int h o _) (confined_int h o _),
      ← integral_add (confined_int h o _) ((confined_int h o _).sub (confined_int h o _)),
      ← integral_sub' (leak_int h o _ _) (leak_int h o _ _),
      ← integral_add (leak_int h o _ _) ((leak_int h o _ _).sub (leak_int h o _ _)),
      ← integral_const_mul,← integral_const_mul]
    simp only [Pi.sub_apply]
    have hf : Integrable (fun p => -(allowance A B L G * ε) *
        (confined S o N p + (confined S o (2*R) p - confined S o P p))) :=
      ((confined_int h o _).add ((confined_int h o _).sub (confined_int h o _))).const_mul _
    have hzL : Integrable (fun p => -(1/2) * (leak S o N (2*ε) p +
          (leak S o (2*R) (2*ε) p - leak S o P (2*ε) p))) :=
      ((leak_int h o _ _).add ((leak_int h o _ _).sub (leak_int h o _ _))).const_mul _
    rw [← integral_add hf hzL]
    apply integral_mono (hf.add hzL) il
    intro p
    have hN : 0 ≤ confined S o N p := Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _
    have hR : 0 ≤ confined S o (2*R) p := Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _
    have hPR : confined S o P p ≤ confined S o (2*R) p := by
      by_cases hw : p ∈ window P
      · rw [confined,Set.indicator_of_mem hw,confined,Set.indicator_of_mem
          (show p ∈ window (2*R) from ⟨abs_le.mp ((abs_le.mpr hw.1).trans hP),hw.2⟩)]
      rw [confined,Set.indicator_of_notMem hw]
      exact hR
    have hzero := add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hxl) (add_nonneg hN (sub_nonneg.mpr hPR)))
      (mul_nonpos_of_nonpos_of_nonneg (show -(1/2:ℝ) ≤ 0 by norm_num) (add_nonneg
        (leak_pos S o N (2*ε) p) (sub_nonneg.mpr (leak_mono S o (2*ε) hP p))))
    by_cases hw : p ∈ (deep ε)ᶜ
    · rw [Set.indicator_of_mem hw]
      by_cases hcut : p ∈ window P ∧ N < |p.1|
      · have hv' : a2 p.2 < 1 := hcut.1.2
        have hdist : |p.1| * gap p.2 < r := by
          have hd' : gap p.2 < 2*ε := lt_of_not_ge hw
          exact (mul_le_mul (abs_le.mpr hcut.1.1) hd'.le
            (sub_pos.mpr hv').le (le_trans (abs_nonneg _) (abs_le.mpr hcut.1.1))).trans_lt hxP
        rcases lt_or_ge (dist p.2 n) r with hvn|hvn
        · rw [term_off (hy p.1 p.2 hcut.2 hv' hvn hdist)]
          exact hzero
        rw [term_far hn ha' hv hs' hv' hvn]
        exact hzero
      have hPN : confined S o P p ≤ confined S o N p := by
        by_cases hx : p ∈ window P
        · have htN : |p.1| ≤ N := le_of_not_gt fun hw' => hcut ⟨hx,hw'⟩
          rw [confined,Set.indicator_of_mem hx,confined,Set.indicator_of_mem
            (show p ∈ window N from ⟨abs_le.mp htN,hx.2⟩)]
        rw [confined,Set.indicator_of_notMem hx]
        exact hN
      have hb₀ := mul_le_mul_of_nonpos_left
        (a := leak S o N (2*ε) p + (leak S o (2*R) (2*ε) p - leak S o P (2*ε) p))
        (b := leak S o (2*R) (2*ε) p)
        (by linarith only [leak_window S o (2*ε) N P p hcut])
        (show -(1/2:ℝ) ≤ 0 by norm_num)
      apply add_le_add _ (hb₀.trans (signed_bound S o hb hr hd he p))
      apply le_trans _ (abs_le.mp (remnant_bound S o hb hB hL hl hG ht hr hd he p)).1
      dsimp only
      rw [neg_mul,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (by linarith only [hPN]) hxl
    rw [Set.indicator_of_notMem hw]
    exact hzero
  linarith only [hh,hk',innerEdge_nonnegative h ha hb hr hp hu']

theorem band_choice (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : AWEC S o) (hz : ZeroLines S o) (hu : InteriorVoid S o 2)
    (hn : a2 n = 1) (hr : 0 < r) (hε : 0 < ε) (N : ℝ) (hy : Clear S o n r N)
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
  have hτ : Tendsto (fun U : ℝ => 16*m*volumeCost S o N / U + (∫ p, leak S o N (4*4/U) p)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun U : ℝ => 16*m*volumeCost S o N / U) atTop (𝓝 0)).add
        (leak_local_vanish h o N)
  refine ⟨min (c₀/4/(16*m)) (c₀/4),γ,by positivity,hg,hg',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*N),
    hτ.eventually (gt_mem_nhds (half_pos h₀))] with U hU hN hcost
  let R := U/2
  have hR : 0 < R := half_pos hU
  have hR' : N ≤ R := by unfold R; linarith
  obtain ⟨d',hd',hne⟩ := near_bound h hn (zero_lt_one.trans_le he) hp hr hx hε hR
    (o := o) (fun v hv hw t ht => hh v hv hw t (hR'.trans ht))
  let δ := min (min d d') (4/R)
  have hδ : 0 < δ := lt_min (lt_min hd hd') (by positivity)
  have hP : γ*(2*R) ≤ 2*R := mul_le_of_le_one_left (by positivity) hg'.le
  have hxP : γ*(2*R)*(2*(4/R)) < r := by
    rw [show γ*(2*R)*(2*(4/R)) = 16*γ by field_simp; ring]
    have h₅ : γ ≤ r/32 := min_le_right _ _
    linarith
  have h₁ := band_compare h hc hs ha hz hu hn (zero_lt_one.trans_le he) hr hx hy hP hxP hm
    hp (cap_deriv_reg n a) hB' hL hL' hG
    (hG' R hR) hR hδ (min_le_right _ _) (mul_div_cancel₀ _ hR.ne')
  have h₂ := hne δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := mul_le_mul_of_nonpos_right
    (hl δ hδ ((min_le_left _ _).trans (min_le_left _ _)))
    (show -(ε/2) ≤ 0 by linarith)
  let E := volumeCost S o N + (volumeCost S o (2*R) - volumeCost S o (γ*(2*R)))
  have h₄ : c₀ ≤ 2*m*(4/R)*E + ((∫ p, leak S o N (2*(4/R)) p) +
      ((∫ p, leak S o (2*R) (2*(4/R)) p) - ∫ p, leak S o (γ*(2*R)) (2*(4/R)) p)) := by
    unfold E m c₀
    linarith only [h₁,h₂,h₃]
  unfold E at h₄
  rw [show 2*R = U from by unfold R; ring, show 2*(4/R) = 4*4/U by unfold R; ring] at h₄
  have hh' : c₀ ≤ 16*m*volumeCost S o N / U + (∫ p, leak S o N (4*4/U) p) +
      lateFee S o U (γ*U) +
      16*m*(volumeCost S o U - volumeCost S o (γ*U))/U := by
    unfold lateFee
    apply h₄.trans_eq
    unfold R
    ring
  rcases le_or_gt (c₀/4) (lateFee S o U (γ*U)) with hf|hf
  · exact Or.inr ((min_le_right _ _).trans hf)
  left
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hU.le).trans
  have h₅ : c₀/4 ≤ 16*m*(volumeCost S o U - volumeCost S o (γ*U))/U := by
    linarith only [hh',hcost,hf]
  rw [le_div_iff₀ hU] at h₅
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (_ - _)]
  exact h₅

def BandPeaks (S : Tensor) (o : Pt) :=
  ∃ c b γ : ℝ, 0 < c ∧ 0 < b ∧ 0 < γ ∧ ∀ᶠ U in atTop,
    ∃ t, γ*U < |t| ∧ |t| ≤ U ∧ HighSlice S o 2 c b t


private lemma high_mass {q U : ℝ} (h : C1 S) (hq : 0 < q) (hU₀ : 0 < U)
    (hU : 2*U*q < volumeCost S o U - volumeCost S o (γ*U)) :
    ∃ t, γ*U < |t| ∧ |t| ≤ U ∧ q < massChart S o t := by
  by_contra! hlow
  have hm := hlow
  let g := (Icc (-U) U).indicator (fun _ => q)
  have ig : Integrable g :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have eg : (∫ t, g t) = 2*U*(q) := by
    unfold g
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      smul_eq_mul,max_eq_left (by linarith)]
    ring
  have hl (t : ℝ) : boxMass S o U t ≤ boxMass S o (γ*U) t + g t := by
    have hg : 0 ≤ g t := Set.indicator_nonneg (fun _ _ => by positivity) _
    have hv : 0 ≤ boxMass S o (γ*U) t :=
      Set.indicator_nonneg (fun _ _ => massChart_pos _ _ _) _
    by_cases ht : t ∈ Icc (-U) U
    · rw [boxMass,Set.indicator_of_mem ht]
      by_cases hw : t ∈ Icc (-(γ*U)) (γ*U)
      · rw [boxMass,Set.indicator_of_mem hw]
        exact le_add_of_nonneg_right hg
      exact (hm t (lt_of_not_ge (mt abs_le.mp hw)) (abs_le.mpr ht)).trans
        (by rw [show g t = q from Set.indicator_of_mem ht _]
            exact le_add_of_nonneg_left hv)
    rw [boxMass,Set.indicator_of_notMem ht]
    exact add_nonneg hv hg
  obtain ⟨ia,ea⟩ := boxMass_int h o U
  obtain ⟨ib,eb⟩ := boxMass_int h o (γ*U)
  have hv := integral_mono ia (ib.add ig) hl
  rw [ea,integral_add' ib ig,eb,eg] at hv
  linarith only [hv,hU]

theorem BandChoice.mass_peaks (h : C1 S) (hf : BandChoice S o) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ U in atTop,
      ∃ t, γ*U < |t| ∧ |t| ≤ U ∧ c/U < massChart S o t := by
  obtain ⟨c,γ,hc,hγ,_,hx⟩ := hf.area h
  refine ⟨c/4,γ,by positivity,hγ,?_⟩
  filter_upwards [hx,eventually_gt_atTop (0:ℝ)] with U hU hU₀
  apply high_mass h (by positivity) hU₀
  rw [show 2*U*(c/4/U) = c/2 by field_simp; ring]
  exact (half_lt_self hc).trans_le hU

theorem BandFloor.peaks (h : C1 S) (hu : InteriorVoid S o 2) (hf : BandFloor S o) :
    BandPeaks S o := by
  obtain ⟨c,γ,hc,hγ,_,hx⟩ := hf
  obtain ⟨b,hb,hb'⟩ := high_slice h (by norm_num) hu (show 0 < c/4 by positivity)
  refine ⟨c/4,b,γ,by positivity,hb,hγ,?_⟩
  filter_upwards [hx,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (2/γ)] with U hU hU₀ hγU
  have hh : 2 < γ*U := by rw [mul_comm]; exact (div_lt_iff₀ hγ).mp hγU
  obtain ⟨t,ht,ht',hg⟩ := high_mass h (o:=o) (γ:=γ) (show 0 < c/4 by positivity)
    hU₀ (by linarith only [hU,mul_pos hc hU₀])
  exact ⟨t,ht,ht',hb' t (hh.trans ht) hg⟩

#print axioms BandChoice.mass_peaks
#print axioms band_choice
#print axioms BandChoice.area
#print axioms BandChoice.tight
#print axioms BandFloor.peaks

end Gravity.QEI.Flux.Virial
