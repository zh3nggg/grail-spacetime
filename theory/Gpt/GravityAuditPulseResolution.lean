import Gpt.GravityAuditPulseNull

/-!
Physical interpretation and joint inverse theorem. For the weak
hypotheses we recover integrability of exactly the probes that are
compared. For the explicit witnesses the full timelike moment order
and the three null subspaces are certified together with the two
optimal budget scales. These are external conserved classical tensors.
-/
noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone

variable {S T : Field} {o U X : Event} {v : Vel}

/-- No common timelike cutoff up to the null boundary is inferred. -/
theorem ScalarShell.interior_response (h : ScalarShell S) (ho : o ∈ patch)
    (hv : a2 v < 1) :
    ContinuousAt (response (coords S o) 0) v ∧ 0 ≤ response (coords S o) 0 v := by
  let R := 8 / gap v
  have hp : 0 < gap v := sub_pos.mpr hv
  have hr : 0 < R := by unfold R; positivity
  have hc : Continuous gap := continuous_const.sub a2_cont
  have he : ∀ᶠ u in 𝓝 v, gap v/2 < gap u := hc.continuousAt.eventually
    (lt_mem_nhds (by linarith : gap v/2 < gap v))
  have hi : response (coords S o) 0 =ᶠ[𝓝 v] hard (coords S o) 0 R := by
    filter_upwards [he] with u hu
    have hz (t : ℝ) (ht : t ∉ Ioc (-R) R) : W (coords S o) 0 (t,u) = 0 := by
      have ht' : R ≤ |t| := le_of_not_gt fun hh => ht ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩
      have hx := (div_le_iff₀ hp).mp ht'
      have hy := mul_lt_mul_of_pos_left hu (hr.trans_le ht')
      apply hollow_of_void (core_transfer (h.core ho)) (t,u)
      change 2*2 < |t| * gap u
      linarith
    rw [hard,Gravity.QEI.Flux.primitive,intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    rfl
  have hd := ((h.regular.c1 o).hard_cont 0 R).continuousAt.congr hi.symm
  refine ⟨hd,?_⟩
  by_contra! hh
  have ht := (a2_cont.continuousAt.eventually (gt_mem_nhds hv)).and
    (hd.eventually (gt_mem_nhds hh))
  obtain ⟨u,hu,ha⟩ := (Measure.dense_of_ae (h.observers o ho)).inter_open_nonempty
    (interior {w | a2 w < 1 ∧ response (coords S o) 0 w < 0}) isOpen_interior
    ⟨v,mem_interior_iff_mem_nhds.mpr ht⟩
  have hh' := interior_subset hu
  exact hh'.2.not_ge (ha hh'.1)

/-- For each fixed sky direction every nonempty open time interval of
allowed vertices contains a subinterval with a common null cutoff.
This is the test excluded by Fewster–Olum–Pfenning, Theorem II.1,
under their independent field, state and geometry assumptions. -/
theorem ScalarShell.translated_interval (h : ScalarShell S) (hv : a2 v = 1)
    (o : Event) {O : Set ℝ} (hop : IsOpen O) (hne : O.Nonempty)
    (hs : ∀ t ∈ O, o+t • clock ∈ patch) :
    ∃ t r R : ℝ, 0 < r ∧ 0 < R ∧ Ioo (t-r) (t+r) ⊆ O ∧
      ∀ s ∈ Ioo (t-r) (t+r),
        let B := coords S (o+s • clock)
        (∀ u : ℝ, R ≤ |u| → W B 0 (u,v) = 0) ∧
        response B 0 v < 0 ∧ ∀ L ≥ R, hard B 0 L v = response B 0 v := by
  let A (k : ℕ) := Oᶜ ∪ ⋂ u : ℝ, ⋂ (_ : (k : ℝ) ≤ |u|),
    {s : ℝ | W (coords S (o+s • clock)) 0 (u,v) = 0}
  have ha (k : ℕ) : IsClosed (A k) := by
    refine hop.isClosed_compl.union (isClosed_iInter fun u => isClosed_iInter fun _ => ?_)
    apply isClosed_eq _ continuous_const
    simp_rw [read_line]
    exact (h.regular.smooth _ _).continuous.comp
      (show Continuous (fun s : ℝ => Gravity.Flash.ray (o+s • clock) (1,spatialVec v) u)
        by unfold Gravity.Flash.ray; fun_prop)
  have he : ⋃ k, A k = univ := by
    apply eq_univ_of_forall
    intro s
    apply mem_iUnion.mpr
    by_cases hz : s ∈ O
    · have hq : IsCompact (tsupport (fun u => W (coords S (o+s • clock)) 0 (u,v))) :=
        (h.null _ (hs s hz) v hv).1
      obtain ⟨C,hb⟩ := hq.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
      obtain ⟨k,hk⟩ := exists_nat_gt C
      refine ⟨k,Or.inr ?_⟩
      simp only [mem_iInter,mem_ofPred_eq]
      intro u hu
      by_contra hm
      have hh := hb u (subset_closure (show u ∈ Function.support
        (fun u => W (coords S (o+s • clock)) 0 (u,v)) from hm))
      rw [id,Real.norm_eq_abs] at hh
      exact hk.not_ge (hu.trans hh)
    exact ⟨0,Or.inl hz⟩
  obtain ⟨t,ht,ht'⟩ := (dense_iUnion_interior_of_closed ha he).inter_open_nonempty O hop hne
  obtain ⟨k,hk⟩ := mem_iUnion.mp ht'
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hop.mem_nhds ht) (mem_interior_iff_mem_nhds.mp hk))
  rw [Real.ball_eq_Ioo] at hb
  refine ⟨t,r,k+1,hr,by positivity,fun _ hu => (hb hu).1,?_⟩
  intro s hu
  have hz : ∀ u : ℝ, (k:ℝ)+1 ≤ |u| → W (coords S (o+s • clock)) 0 (u,v) = 0 := by
    have hh := (hb hu).2.resolve_left (notMem_compl_iff.mpr (hb hu).1)
    simp only [mem_iInter,mem_ofPred_eq] at hh
    exact fun u hx => hh u (by linarith)
  refine ⟨hz,(h.null _ (hs s (hb hu).1) v hv).2,?_⟩
  intro L hL
  have h₀ (u : ℝ) (h : u ∉ Ioc (-L) L) : W (coords S (o+s • clock)) 0 (u,v) = 0 :=
    hz u (hL.trans (le_of_not_gt fun hx => h ⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩))
  rw [hard,Gravity.QEI.Flux.primitive,intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero h₀]
  rfl

theorem ScalarShell.negative_cap (h : ScalarShell S) (ho : o ∈ patch) :
    NegativeCap (coords S o) 0 := by
  have hn : ![1,0,0] ∈ sky := by
    change a2 ![1,0,0] = 1
    norm_num [a2,Fin.sum_univ_succ]
  refine ⟨univ,isOpen_univ,⟨⟨_,hn⟩,mem_univ _⟩,?_⟩
  intro n _
  obtain ⟨hc,hl⟩ := h.null o ho n.val n.property
  refine ⟨_,hl,?_⟩
  exact intervalIntegral_tendsto_integral
    (((h.regular.c1 o).one_cont 0 n.val).integrable_of_hasCompactSupport hc)
    tendsto_neg_atTop_atBot tendsto_id

theorem ScalarShell.single_vertex (h : ScalarShell S) (ho : o ∈ patch)
    (ht : TraceTight (coords S o) 0) :
    Floored (coords S o) 0 ∧ PeakCost (coords S o) 0 2 :=
  tight_shell_peaks (h.regular.c1 o) (h.regular.cons o) (h.regular.symm o)
    ht (h.observers o ho) (by norm_num) (core_transfer (h.core ho)) (h.negative_cap ho)

theorem Observed.tightly (h : Observed S) (o : Event) : TraceTight (coords S o) 0 := by
  apply trace_small_tight (h.regular.c1 o)
  intro ε he
  refine ⟨0,fun p _ _ => ?_⟩
  rw [deficit_cart,h.traceless,neg_zero,max_self]
  exact he.le

theorem Observed.exact (h : Observed S) (hl : LinearBound S) (ho : o ∈ patch) :
    ExactCost S o := by
  have hf := (h.scalar.single_vertex ho (h.tightly o)).1
  have hc := h.ceiling hl ho
  have hr := frequent_of_floor (h.regular.c1 o) (by norm_num) (core_transfer (h.core ho)) hf hc
  obtain ⟨c,hc',h₀⟩ := hf
  obtain ⟨M,hm,h₁,h₂⟩ := hc.upper (h.regular.c1 o)
  refine ⟨hr,c,M,hc',hm,h₁,?_⟩
  filter_upwards [h₀,eventually_ge_atTop (0:ℝ)] with u hu hu'
  exact ⟨hu,h₂ u hu'⟩

namespace Twins

theorem Uniform.no_tight (hu : Uniform S) (h : ScalarShell S) : tightSet S = ∅ := by
  choose C hc hf using hu
  let M := ∑ i, ∑ j, C (axis i) (axis j)
  have hm (i j) : C (axis i) (axis j) ≤ M := by
    refine (Finset.single_le_sum (f:=fun a => C (axis i) (axis a))
      (fun a _ => hc _ _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f:=fun a => ∑ j, C (axis a) (axis j))
      (fun a _ => Finset.sum_nonneg fun b _ => hc _ _) (Finset.mem_univ i)
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨_,b,_,hb,he⟩ := (h.single_vertex hp.1 hp.2).2
  obtain ⟨t,ht,_,x,_,_,i,j,hx⟩ := he (M/b)
  have h₀ := (hf (axis i) (axis j) (p+cart (0+Fin.cases t x))).trans (hm i j)
  have hw := (div_lt_iff₀ hb).mp ht
  rw [mul_comm] at hw
  exact (not_lt_of_ge h₀) (hw.trans hx)

/-- Even in the original weak inverse proposition the actually compared
mixed readings cannot be default zeros of a nonintegrable function. -/
theorem SameFlux.integrable (h : SameFlux S T) (ht : Observed T) (ho : o ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (hx : η U X = 0) :
    Integrable (fun t => S (Gravity.Flash.ray o U t) U X) := by
  obtain ⟨hl,hh⟩ := ht.light o ho U hu hn
  have he (Y : Event) (hy : η U Y = 0) (hh : scanAlong T o U U Y ≠ 0) :
      Integrable (fun t => S (Gravity.Flash.ray o U t) U Y) := by
    by_contra hf
    apply hh
    rw [← h o ho U hu hn Y hy,scanAlong,integral_undef hf]
  have h₀ : η U U = 0 := by simp [η,hn,pow_two]
  have hneg : scanAlong T o U U U < 0 :=
    hh.trans_lt (mul_neg_of_neg_of_pos (by norm_num) (abs_pos.mpr hu))
  by_cases hf : scanAlong T o U U X = 0
  · have hy : η U (X+U) = 0 := by
      have hh' : η U (X+U) = η U X + η U U := by
        simp only [η,Prod.snd_add,Prod.fst_add,inner_add_right]
        ring
      rw [hh',h₀,hx,zero_add]
    have hz : scanAlong T o U U (X+U) ≠ 0 := by
      simp only [scanAlong,map_add]
      rw [integral_add (hl U X).2 (hl U U).2]
      change scanAlong T o U U X + scanAlong T o U U U ≠ 0
      rw [hf,zero_add]
      exact hneg.ne
    simpa only [Pi.sub_def,map_add,add_sub_cancel_right] using!
      (he (X+U) hy hz).sub (he U h₀ hneg.ne)
  exact he X hx hf

theorem SameFlux.genuine (h : SameFlux S T) (hs : ScalarShell S) (ht : Observed T) :
    (∀ p U : Event, ‖U.2‖ < |U.1| → ∀ X Y : Event,
      Integrable (fun t => S (Gravity.Flash.ray p U t) X Y) ∧
      Integrable (fun t => T (Gravity.Flash.ray p U t) X Y)) ∧
    (∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| → ∀ X : Event, η U X = 0 →
      Integrable (fun t => S (Gravity.Flash.ray p U t) U X) ∧
      Integrable (fun t => T (Gravity.Flash.ray p U t) U X)) := by
  refine ⟨?_,fun p hp _ hu hn X hx => ⟨h.integrable ht hp hu hn hx,
    (((ht.light p hp _ hu hn).1 _ X).2)⟩⟩
  intro p U hu X Y
  have hc : Continuous (Gravity.Flash.ray p U) := by unfold Gravity.Flash.ray; fun_prop
  exact ⟨((hs.regular.smooth X Y).continuous.comp hc).integrable_of_hasCompactSupport
    (time_compact p hu (F:=fun q => S q X Y) fun q hq => hs.shell_support q hq X Y),
    ((ht.time p U hu).1 X Y).2⟩

/-- Repeated negative trace on every sufficiently late annulus, allowing
the sign of time to vary. The normalization is in velocity coordinates. -/
def TraceBands (S : Field) (o : Event) :=
  ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧ ∀ᶠ u in atTop,
    c ≤ lateFee (coords S o) 0 u (γ*u)

private lemma Uniform.bound (hu : Uniform S) :
    ∃ B : ℝ, 0 < B ∧ ∀ q i j, |S q (axis i) (axis j)| ≤ B := by
  choose C hc hf using hu
  let M := ∑ i, ∑ j, C (axis i) (axis j)
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hc _ _
  refine ⟨M+1,by positivity,?_⟩
  intro q i j
  apply (hf _ _ _).trans
  apply le_trans _ (le_add_of_nonneg_right (a:=M) zero_le_one)
  refine (Finset.single_le_sum (f:=fun a => C (axis i) (axis a))
    (fun a _ => hc _ _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f:=fun a => ∑ j, C (axis a) (axis j))
    (fun a _ => Finset.sum_nonneg fun b _ => hc _ _) (Finset.mem_univ i)

/-- The normalized mass has vanishing Cesàro average for bounded shells. -/
theorem Uniform.small_average (hu : Uniform S) (h : ScalarShell S) (ho : o ∈ patch)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ u in atTop, volumeCost (coords S o) 0 u ≤ ε*u := by
  let Z := coords S o
  have hc : C1 Z := h.regular.c1 o
  obtain ⟨B,hB,hb⟩ := hu.bound
  let A := 96 * B * unitSize
  let N := max 3 (4*A/ε)
  have hN : 2 < N := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hm (t : ℝ) (ht : N < |t|) : massChart Z 0 t ≤ ε/4 := by
    have hp : 0 < |t| := by linarith
    have hl := shell_size hc (by norm_num) (core_transfer (h.core ho)) (hN.trans ht)
      (M:=B/|t|) (by positivity) (fun v _ i j => by
        rw [div_mul_cancel₀ _ hp.ne']
        exact hb _ _ _)
    have ht' := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt ht)
    apply hl.trans
    rw [show 48*(B/|t|)*2*unitSize = A/|t| by unfold A; ring,
      div_le_div_iff₀ hp (by norm_num)]
    linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (2*volumeCost Z 0 N/ε)] with u h₀ h₁
  let w := (Icc (-u) u).indicator (fun _ => ε/4)
  have hi : Integrable w :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hw : (∫ t, w t) = 2*u*(ε/4) := by
    unfold w
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      smul_eq_mul,max_eq_left (by linarith)]
    ring
  obtain ⟨h₂,h₃⟩ := boxMass_int hc 0 u
  obtain ⟨h₄,h₅⟩ := boxMass_int hc 0 N
  have h₆ (t : ℝ) : boxMass Z 0 u t ≤ (boxMass Z 0 N+w) t := by
    have h₇ : 0 ≤ boxMass Z 0 N t :=
      Set.indicator_nonneg (fun _ _ => massChart_pos _ _ _) _
    have h₈ : 0 ≤ w t := Set.indicator_nonneg (fun _ _ => by positivity) _
    rw [Pi.add_apply,boxMass]
    by_cases ht : t ∈ Icc (-u) u
    · rw [Set.indicator_of_mem ht]
      by_cases hg : t ∈ Icc (-N) N
      · rw [boxMass,Set.indicator_of_mem hg]; linarith
      have hh : N < |t| := lt_of_not_ge fun hx => hg (abs_le.mp hx)
      unfold w
      rw [Set.indicator_of_mem ht]
      exact (hm t hh).trans (le_add_of_nonneg_left h₇)
    rw [Set.indicator_of_notMem ht]
    exact add_nonneg h₇ h₈
  have hx := integral_mono h₂ (h₄.add hi) h₆
  rw [h₃,integral_add' h₄ hi,h₅,hw] at hx
  change volumeCost Z 0 u ≤ _
  linarith [(div_lt_iff₀ he).mp h₁]

private lemma Uniform.leak_bound (hu : Uniform S) (h : ScalarShell S) (o : Event) :
    ∃ M : ℝ, 0 < M ∧ ∀ γ : ℝ, 0 < γ → ∀ u : ℝ, 16 < u →
      (∫ p, leak (coords S o) 0 (γ*u) (4*4/u) p) ≤ γ*M := by
  obtain ⟨B,hB,hb⟩ := hu.bound
  have hx := unitSize_nonneg
  let M := 4*B*96*unitSize
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨M+1,by positivity,?_⟩
  intro γ hγ u hu
  have he (p : Chart) : deficit (coords S o) 0 p ≤ 4*B := by
    apply max_le _ (by positivity)
    have hh (i : Fin 4) : |F (coords S o) 0 i i p| ≤ B := hb _ _ _
    rw [skew,Fin.sum_univ_three]
    linarith [(abs_le.mp (hh 0)).2,(abs_le.mp (hh (0:Fin 3).succ)).1,
      (abs_le.mp (hh (1:Fin 3).succ)).1,(abs_le.mp (hh (2:Fin 3).succ)).1]
  obtain ⟨g,hg,hg₀,hg₁,hg₂⟩ := skin_weight (κ:=4*γ) (U:=γ*u) (by positivity)
    (by nlinarith only [mul_lt_mul_of_pos_left hu hγ])
  rw [show 4*(4*γ)/(γ*u) = 4*4/u by field_simp] at hg₁
  have hi (p : Chart) : leak (coords S o) 0 (γ*u) (4*4/u) p ≤ 4*B*g p := by
    unfold leak
    by_cases hp : p ∈ skin (γ*u) (4*4/u)
    · rw [Set.indicator_of_mem hp,hg₁ p hp,mul_one]
      exact he p
    rw [Set.indicator_of_notMem hp]
    exact mul_nonneg (by positivity) (hg₀ _)
  have hl := integral_mono (leak_int (h.regular.c1 o) _ _ _) (hg.const_mul (4*B)) hi
  rw [integral_const_mul] at hl
  apply hl.trans
  apply (mul_le_mul_of_nonneg_left hg₂ (show 0 ≤ 4*B by positivity)).trans
  unfold M
  linarith

theorem Uniform.trace_bands (hu : Uniform S) (h : ScalarShell S) (ho : o ∈ patch) :
    TraceBands S o := by
  have hx := negative_charge (h.regular.c1 o) (h.regular.cons o) (h.regular.symm o)
    (h.observers o ho) (by norm_num) (hollow_of_void (core_transfer (h.core ho)))
    (h.negative_cap ho)
  rw [show (2:ℝ)*2 = 4 by norm_num] at hx
  obtain ⟨c,D,hc,hD,hh⟩ := hx
  obtain ⟨M,hM,hm⟩ := hu.leak_bound h o
  let γ := min (1/2) (c/(4*M))
  have hg : 0 < γ := by unfold γ; positivity
  have hg' : γ < 1 := (min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hz : γ*M ≤ c/4 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 4*M)).mp
      (show γ ≤ c/(4*M) from min_le_right _ _)
    linarith
  refine ⟨c/2,γ,by positivity,hg,hg',?_⟩
  filter_upwards [hh,hu.small_average h ho (c/(4*D)) (by positivity),
    eventually_gt_atTop (16:ℝ)] with u hs ht h₀
  have ht' : D*volumeCost (coords S o) 0 u/u ≤ c/4 := by
    rw [div_le_iff₀ (by linarith : 0 < u)]
    apply (mul_le_mul_of_nonneg_left ht hD.le).trans
    apply le_of_eq
    field_simp
  unfold charge at hs
  unfold lateFee
  linarith only [hs,hz,ht',hm γ hg u h₀]

theorem TraceBands.choice (h : TraceBands S o) : BandChoice (coords S o) 0 := by
  obtain ⟨c,γ,hc,hγ,hg,he⟩ := h
  exact ⟨c,γ,hc,hγ,hg,he.mono fun _ ht => Or.inr ht⟩

/-- A nonzero amount of velocity-time volume has a strictly negative
trace, at a uniform depth, in every sufficiently large outer band.
The constants can depend on the tested vertex. -/
def NegativeExposure (S : Field) (o : Event) :=
  ∃ ε c γ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < γ ∧ γ < 1 ∧ ∀ᶠ u in atTop,
    ∃ E : Set Chart, MeasurableSet E ∧ c ≤ volume.real E ∧
      ∀ p ∈ E, γ*u < |p.1| ∧ |p.1| ≤ u ∧ a2 p.2 < 1 ∧ gap p.2 < 16/u ∧
        Trace S (o+cart (Gravity.QEI.Flux.ray 0 p)) < -ε

theorem Uniform.exposure (hu : Uniform S) (h : ScalarShell S) (ho : o ∈ patch) :
    NegativeExposure S o := by
  let Z := coords S o
  have hc : C1 Z := h.regular.c1 o
  obtain ⟨B,hB,hb⟩ := hu.bound
  have he (p : Chart) : deficit Z 0 p ≤ 4*B := by
    apply max_le _ (by positivity)
    have hh (i : Fin 4) : |F Z 0 i i p| ≤ B := hb _ _ _
    rw [skew,Fin.sum_univ_three]
    linarith [(abs_le.mp (hh 0)).2,(abs_le.mp (hh (0:Fin 3).succ)).1,
      (abs_le.mp (hh (1:Fin 3).succ)).1,(abs_le.mp (hh (2:Fin 3).succ)).1]
  obtain ⟨c,γ,hc',hγ,hγ',hf⟩ := hu.trace_bands h ho
  have hp := unitSize_nonneg
  let ε := (c/2)/(24*4*unitSize+1)
  have he' : 0 < ε := by unfold ε; positivity
  have ht : ε*(24*4*unitSize) ≤ c/2 := by
    have hh : ε*(24*4*unitSize+1) = c/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨ε,c/(8*B),γ,he',by positivity,hγ,hγ',?_⟩
  filter_upwards [hf,eventually_gt_atTop (4*4:ℝ)] with u h₀ h₁
  obtain ⟨g,hg,hg₀,hg₁,hg₂⟩ := skin_weight (by norm_num : (0:ℝ) < 4) h₁
  let E := skin u (4*4/u) ∩ ({p : Chart | γ*u < |p.1|} ∩ {p | ε < deficit Z 0 p})
  have hm : MeasurableSet E :=
    (skin_meas _ _).inter ((measurableSet_lt measurable_const continuous_fst.abs.measurable).inter
      (measurableSet_lt measurable_const (deficit_cont hc 0).measurable))
  have hi := hg.indicator hm
  have ht' : (∫ p, E.indicator g p) = volume.real E := by
    rw [integral_indicator hm]
    calc
      _ = ∫ _ in E, (1:ℝ) := setIntegral_congr_fun hm (fun p h => hg₁ p h.1)
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]
  refine ⟨E,hm,?_,?_⟩
  · have hh (p : Chart) :
        leak Z 0 u (4*4/u) p - leak Z 0 (γ*u) (4*4/u) p ≤ ε*g p + 4*B * E.indicator g p := by
      have h₃ : 0 ≤ E.indicator g p := Set.indicator_nonneg (fun _ _ => hg₀ _) _
      have h₄ : 0 ≤ ε*g p + 4*B * E.indicator g p :=
        add_nonneg (mul_nonneg he'.le (hg₀ _)) (mul_nonneg (by positivity) h₃)
      have h₅ := leak_pos Z 0 (γ*u) (4*4/u) p
      by_cases hw : p ∈ skin u (4*4/u)
      · rw [leak,Set.indicator_of_mem hw,hg₁ _ hw,mul_one]
        by_cases hz : γ*u < |p.1|
        · by_cases hx : ε < deficit Z 0 p
          · rw [Set.indicator_of_mem (show p ∈ E from ⟨hw,hz,hx⟩),hg₁ _ hw,mul_one]
            linarith [he p]
          linarith only [h₅,le_of_not_gt hx,mul_nonneg (show 0 ≤ 4*B by positivity) h₃]
        have hj : p ∈ skin (γ*u) (4*4/u) :=
          ⟨⟨abs_le.mp (le_of_not_gt hz),hw.1.2⟩,hw.2⟩
        rw [leak,Set.indicator_of_mem hj,sub_self]
        exact add_nonneg he'.le (mul_nonneg (by positivity) h₃)
      rw [leak,Set.indicator_of_notMem hw]
      exact (sub_nonpos_of_le h₅).trans h₄
    have hx := integral_mono ((leak_int hc 0 u (4*4/u)).sub (leak_int hc 0 (γ*u) (4*4/u)))
      ((hg.const_mul ε).add (hi.const_mul (4*B))) hh
    rw [integral_sub' (leak_int hc 0 _ _) (leak_int hc 0 _ _),
      integral_add' (hg.const_mul ε) (hi.const_mul _),integral_const_mul,integral_const_mul,ht'] at hx
    change c ≤ lateFee Z 0 u (γ*u) at h₀
    unfold lateFee at h₀
    rw [div_le_iff₀ (by positivity : 0 < 8*B)]
    linarith only [h₀,hx,ht,mul_le_mul_of_nonneg_left hg₂ he'.le]
  intro p hq
  have hx : ε < deficit (coords S o) 0 p := hq.2.2
  rw [deficit_cart,lt_max_iff] at hx
  refine ⟨hq.2.1,abs_le.mpr hq.1.1.1,hq.1.1.2,?_,?_⟩
  · rw [show (16:ℝ) = 4*4 by norm_num]; exact hq.1.2
  linarith [hx.resolve_right he'.not_gt]

variable {A B C D : ℝ → ℝ}

theorem Uniform.area_iff (hu : Uniform S) (h : ScalarShell S) (ho : o ∈ patch)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    Budget S o A B ↔ AreaCosts A B := by
  refine ⟨?_,fun hx => hu.area h ho hx⟩
  intro hx
  have hf := (hu.trace_bands h ho).choice
  obtain ⟨C,hC,hbgt⟩ := hx
  obtain ⟨c,γ,hc,hγ,hU⟩ := hf.mass_peaks (h.regular.c1 o)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hbgt
  let b := c*γ/(96*(unitSize+1))
  have hs₀ := unitSize_nonneg
  have hb₀ : 0 < b := by unfold b; positivity
  have hb₁ : 96*b*unitSize ≤ c*γ := by
    have hh : b*(96*(unitSize+1)) = c*γ := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨b/C,c*γ^3/C,by positivity,by positivity,?_⟩
  filter_upwards [hU,eventually_gt_atTop (N/γ),eventually_gt_atTop (2/γ),
    eventually_gt_atTop (0:ℝ)] with U hu hR h₂ hU₀
  obtain ⟨t,ht,ht',hm⟩ := hu
  have h₁ : N ≤ |t| := le_trans ((div_lt_iff₀ hγ).mp hR).le (by rw [mul_comm]; exact ht.le)
  have ht₂ : 2 < |t| := lt_trans ((div_lt_iff₀ hγ).mp h₂) (by rw [mul_comm]; exact ht)
  have ht₀ := lt_trans (show (0:ℝ) < 2 by norm_num) ht₂
  obtain ⟨hs,hi⟩ := hN |t| h₁ t rfl
  have hA := ha (mem_Ici.mpr ht₀.le) (mem_Ici.mpr hU₀.le) ht'
  have hB := hb (mem_Ici.mpr ht₀.le) (mem_Ici.mpr hU₀.le) ht'
  constructor
  · rw [div_le_iff₀ hC,mul_comm (A U)]
    by_contra! hsmall
    have hs' (v : Vel) (_ : a2 v < 1) (i j : Fin 4) :
        |F (coords S o) 0 i j (t,v)| ≤ b/|t| * |t| := by
      rw [div_mul_cancel₀ _ ht₀.ne']
      let p := cart (Gravity.QEI.Flux.ray 0 (t,v))
      have he : p.1 = t := by
        change Gravity.QEI.Flux.ray 0 (t,v) 0 = t
        simp [Gravity.QEI.Flux.ray,Gravity.QEI.Cone.affine]
      change |S (o+p) (axis i) (axis j)| ≤ _
      have hq := hs p.2 i j
      rw [← he,Prod.mk.eta,he] at hq
      exact hq.trans ((mul_le_mul_of_nonneg_left hA hC.le).trans hsmall.le)
    have hq := shell_size (h.regular.c1 o) (by norm_num) (core_transfer (h.core ho)) ht₂
      (M:=b/|t|) (by positivity) hs'
    apply hm.not_ge
    apply hq.trans
    rw [show 48 * (b/|t|) * 2 * unitSize = 96*b*unitSize/|t| by ring]
    rw [div_le_div_iff₀ ht₀ hU₀]
    exact (mul_le_mul_of_nonneg_right hb₁ hU₀.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht.le hc.le)
  rw [mass_identity _ _ (abs_pos.mp ht₀),lt_div_iff₀ (by positivity)] at hm
  rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm (B U)]
  calc
    _ = c/U * (γ*U)^3 := by field_simp
    _ ≤ c/U * |t|^3 := by gcongr
    _ ≤ _ := (hm.le.trans hi).trans (mul_le_mul_of_nonneg_left hB hC.le)


theorem single_upper (h : Observed T) (hl : LinearBound T) (ho : o ∈ patch)
    (hc : MonotoneOn C (Ici 0)) (hd : MonotoneOn D (Ici 0)) :
    Budget T o C D ↔ CoversCosts C D :=
  ⟨fun hx => hx.necessary (h.exact hl ho).1 hc hd,h.budget hl ho⟩

/-- All statements concern a single ordered pair. The two budget
vertices are arbitrary and need not agree. -/
structure Resolution (S T : Field) : Prop where
  bounded : Uniform S
  high : ¬ Uniform T
  distinct : S ≠ T
  low_trace : tightSet S = ∅
  high_trace : tightSet T = patch
  late : ∀ o ∈ patch, NegativeExposure S o
  frequency : ∀ o ∈ patch, ExactCost T o
  single : ∀ p ∈ patch, ∀ q ∈ patch, ∀ A B C D : ℝ → ℝ,
    MonotoneOn A (Ici 0) → MonotoneOn B (Ici 0) →
    MonotoneOn C (Ici 0) → MonotoneOn D (Ici 0) →
    ((Budget S p A B ∧ Budget T q C D) ↔ AreaCosts A B ∧ CoversCosts C D)
  shared : Same S T ∧ SameFlux S T
  finite : SharpFlux S T
  null : NullOrder S T
  time : TimeOrder S T

private theorem combine (h : ScalarShell S) (hu : Uniform S) (ht : Observed T)
    (hl : LinearBound T) (hs : Same S T) (hf : SameFlux S T) (hp : SharpFlux S T)
    (hn : NullOrder S T) (hm : TimeOrder S T) : Resolution S T := by
  refine ⟨hu,unbounded ht,fun e => unbounded ht (e ▸ hu),hu.no_tight h,?_,
    fun _ ho => hu.exposure h ho,fun _ ho => ht.exact hl ho,?_,⟨hs,hf⟩,hp,hn,hm⟩
  · ext p
    exact ⟨fun hh => hh.1,fun hh => ⟨hh,ht.tightly p⟩⟩
  intro p h₀ q h₁ _ _ _ _ ha hb hc hd
  rw [hu.area_iff h h₀ ha hb,single_upper ht hl h₁ hc hd]

/-- At every admissible pair of budget scales one and the same
base pair works for arbitrarily small common positive perturbations. -/
def Resolved (S T : Field) (A B C D : ℝ → ℝ) :=
  Family S T A B C D ∧ Resolution S T ∧ ∀ ε > (0:ℝ), ∃ c ∈ Ioo (0:ℝ) ε,
    PositivePair (augmented S c) (augmented T c) ε ∧
    Fits (augmented S c) (augmented T c) A B C D ∧
    Resolution (augmented S c) (augmented T c)

theorem resolved_pair (K : Mollifier) (ha : AreaCosts A B) (hc : CoversCosts C D) :
    Resolved (companion K) (field K) A B C D := by
  have he := realization K ha hc
  have hh (c : ℝ) : SharpFlux (augmented (companion K) c) (augmented (field K) c) :=
    fun _ hu hn X => ⟨fun _ _ hp h₁ h₂ ha hz => ⟨response_bound K c hp h₁ h₂ hu hn ha X,
      response_iff K c hp h₁ h₂ hu hn ha hz X⟩,fun _ ho hx hs => open_flux_iff K c hu hn X ho hx hs⟩
  have h₀ : SharpFlux (companion K) (field K) := by simpa [augmented] using hh 0
  have h₁ : NullOrder (companion K) (field K) := by simpa [augmented] using null_order K 0
  have h₂ : TimeOrder (companion K) (field K) := by simpa [augmented] using time_order K 0
  refine ⟨he,combine (shell K).scalar (bounded K) (model K).observed (linear K)
    (same K) (same_flux K) h₀ h₁ h₂,?_⟩
  intro ε hε
  obtain ⟨c,hc',hp,hf⟩ := he.positive ε hε
  exact ⟨c,hc',hp,hf,combine hp.lower.scalar hp.bounded hp.higher.1 hp.linear hp.same hp.flux
    (hh c) (null_order K c) (time_order K c)⟩

/-- Exact budget equivalences. The last line has only two single-vertex
budget assumptions, with global bounded and linear growth hypotheses. -/
theorem resolution_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0))
    (hc : MonotoneOn C (Ici 0)) (hd : MonotoneOn D (Ici 0)) :
    ((∃ S T, Resolved S T A B C D) ↔ AreaCosts A B ∧ CoversCosts C D) ∧
    (∀ ε > (0:ℝ), (∃ S T, PositivePair S T ε ∧ Fits S T A B C D ∧ Resolution S T) ↔
      AreaCosts A B ∧ CoversCosts C D) ∧
    (∀ p ∈ patch, ∀ q ∈ patch,
      (∃ S T, ScalarShell S ∧ Uniform S ∧ Observed T ∧ LinearBound T ∧
        Same S T ∧ SameFlux S T ∧ Budget S p A B ∧ Budget T q C D) ↔
          AreaCosts A B ∧ CoversCosts C D) := by
  have hw (h : AreaCosts A B ∧ CoversCosts C D) : ∃ S T, Resolved S T A B C D := by
    obtain ⟨K⟩ := mollifier_exists
    exact ⟨_,_,resolved_pair K h.1 h.2⟩
  refine ⟨⟨?_,hw⟩,?_,?_⟩
  · rintro ⟨S,T,h,_,_⟩
    exact (inverse_iff ha hb hc hd).1.mp ⟨S,T,h⟩
  · intro ε hε
    constructor
    · rintro ⟨S,T,h,hf,_⟩
      exact (inverse_iff ha hb hc hd).2.2 ε hε |>.mp ⟨S,T,h,hf⟩
    intro h
    obtain ⟨_,_,_,_,hp⟩ := hw h
    obtain ⟨_,_,h₁,h₂,h₃⟩ := hp ε hε
    exact ⟨_,_,h₁,h₂,h₃⟩
  intro p hp q hq
  constructor
  · rintro ⟨_,_,h,hu,ht,hl,_,_,hp',hq'⟩
    exact ⟨(hu.area_iff h hp ha hb).mp hp',(single_upper ht hl hq hc hd).mp hq'⟩
  intro hx
  obtain ⟨S,T,h,_,_⟩ := hw hx
  exact ⟨S,T,h.base.1.scalar,h.base.2.1,h.base.2.2.1.observed,h.base.2.2.2.1,
    h.base.2.2.2.2,h.flux,(h.fits _ hp).1,(h.fits _ hq).2⟩

#print axioms ScalarShell.interior_response
#print axioms ScalarShell.translated_interval
#print axioms ScalarShell.single_vertex
#print axioms Observed.exact
#print axioms SameFlux.genuine
#print axioms Uniform.no_tight
#print axioms Uniform.small_average
#print axioms Uniform.trace_bands
#print axioms Uniform.exposure
#print axioms Uniform.area_iff
#print axioms single_upper
#print axioms resolved_pair
#print axioms resolution_iff

end Twins
end Gravity.Flash.Pulse
