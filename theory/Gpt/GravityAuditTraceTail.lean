import Gpt.GravityAuditTraceGap

/-!
Sharp trace control is one-sided. The local layer bound uses only the
negative trace and allows removal of any integrable contribution. A large
positive trace has no cost. The tensor named shadow is just a container
for its scalar mass, not another assumed solution of the field equations.
-/

noncomputable section
namespace Gravity.QEI.Flux.Virial
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {r κ t β ε U : ℝ}

def shadow (S : Tensor) : Tensor := fun x i j =>
  if i = 0 ∧ j = 0 then max (S x 0 0 - ∑ k : Fin 3, S x k.succ k.succ) 0 else 0

def TraceTight (S : Tensor) (o : Pt) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : Chart → ℝ, Integrable f ∧
    ∀ p ∈ inside, deficit S o p ≤ f p + ε

def TraceSmall (S : Tensor) (o : Pt) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ p ∈ inside, N < |p.1| → deficit S o p ≤ ε

theorem shadow_value (S : Tensor) (o : Pt) : gross (shadow S) o = deficit S o := by
  funext p
  simp [gross,shadow,F,Fin.sum_univ_succ,deficit,skew,abs_of_nonneg (le_max_right _ (0:ℝ))]

theorem shadow_spatial (S : Tensor) (o : Pt) (t : ℝ) (x : Vel) :
    spatial (shadow S) o t x = max (S (o + Fin.cases t x) 0 0 -
      ∑ k : Fin 3, S (o + Fin.cases t x) k.succ k.succ) 0 := by
  simp [spatial,shadow,Fin.sum_univ_succ,abs_of_nonneg (le_max_right _ (0:ℝ))]

theorem shadow_bound (S : Tensor) (o : Pt) (p : Chart) :
    mask (shadow S) o p ≤ mask S o p := by
  by_cases hp : p ∈ inside
  · rw [mask,mask,Set.indicator_of_mem hp,Set.indicator_of_mem hp,shadow_value]
    have hi (i : Fin 4) : |F S o i i p| ≤ ∑ j, |F S o i j p| :=
      Finset.single_le_sum (f := fun j => |F S o i j p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ _)
    apply max_le _ (gross_pos _ _ _)
    unfold skew gross
    rw [Fin.sum_univ_succ (f := fun i => ∑ j, |F S o i j p|),sub_eq_add_neg,← Finset.sum_neg_distrib]
    apply add_le_add ((le_abs_self _).trans (hi 0))
    exact Finset.sum_le_sum (fun i _ => (neg_le_abs _).trans (hi i.succ))
  simp [mask,hp]

theorem shadow_mask_meas (h : C1 S) (o : Pt) : StronglyMeasurable (mask (shadow S) o) := by
  rw [mask,shadow_value]
  exact (deficit_cont h o).stronglyMeasurable.indicator inside_open.measurableSet

theorem shadow_mask_int (h : C1 S) (o : Pt) (t : ℝ) :
    Integrable (fun v : Vel => mask (shadow S) o (t,v)) := by
  apply (h.mask_int o t).mono'
  · exact ((shadow_mask_meas h o).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (mask_pos _ _ _)]
  exact shadow_bound S o _

theorem shadow_mass (h : C1 S) (o : Pt) (t : ℝ) :
    massChart (shadow S) o t ≤ massChart S o t :=
  integral_mono (shadow_mask_int h o t) (h.mask_int o t) (fun _ => shadow_bound S o _)

theorem shadow_local (h : C1 S) (o : Pt) (N : ℝ) :
    Integrable (confined (shadow S) o N) := by
  rw [confined,shadow_value]
  have hi : IntegrableOn (deficit S o) (window N) :=
    ((deficit_cont h o).continuousOn.integrableOn_compact
      (isCompact_Icc.prod unit_ball)).mono_set
        (fun _ hx => ⟨hx.1,(show _ < (1:ℝ) from hx.2).le⟩)
  exact hi.integrable_indicator (measurableSet_Icc.prod
    (isOpen_lt a2_cont continuous_const).measurableSet)

theorem trace_small_tight (h : C1 S) (ht : TraceSmall S o) : TraceTight S o := by
  intro ε he
  obtain ⟨N,hN⟩ := ht ε he
  refine ⟨_,shadow_local h o N,?_⟩
  intro p hp
  rcases le_or_gt |p.1| N with hv|hv
  · rw [confined,shadow_value,Set.indicator_of_mem
      (show p ∈ window N from ⟨abs_le.mp hv,hp⟩)]
    exact le_add_of_nonneg_right he.le
  exact (hN p hp hv).trans (le_add_of_nonneg_left
    (Set.indicator_nonneg (fun _ _ => gross_pos _ _ _) _))

theorem trace_finite_tight (ht : FiniteCone (shadow S) o) : TraceTight S o := by
  intro ε he
  refine ⟨_,ht,?_⟩
  intro p hp
  rw [mask,shadow_value,Set.indicator_of_mem hp]
  exact le_add_of_nonneg_right he.le

theorem shadow_finite (h : C1 S)
    (ht : IntegrableOn (massChart (shadow S) o) distant) : FiniteCone (shadow S) o := by
  have he := integrable_prod_iff (μ := volume) (ν := volume)
    (f := mask (shadow S) o) (shadow_mask_meas h o).aestronglyMeasurable
  have hh : ∀ᵐ t : ℝ, Integrable (fun v : Vel => mask (shadow S) o (t,v)) :=
    Eventually.of_forall (shadow_mask_int h o)
  have hn (p : Chart) : ‖mask (shadow S) o p‖ = mask (shadow S) o p := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mask_pos _ _ _)]
  have hi : Integrable (confined (shadow S) o 1)
      ((volume : Measure ℝ).prod (volume : Measure Vel)) := shadow_local h o 1
  have hk : Integrable (boxMass (shadow S) o 1) := by
    rw [boxMass_eq]
    exact hi.integral_prod_left
  have hu : Icc (-1:ℝ) 1 ∪ distant = univ := by
    ext t
    simpa [distant,← abs_le] using le_or_gt |t| 1
  have hl := ((integrable_indicator_iff measurableSet_Icc).mp hk).union ht
  rw [hu,integrableOn_univ] at hl
  apply he.mpr
  simpa only [hh,true_and,hn,massChart] using! hl

theorem trace_physical_tight (h : C1 S) (ht : Physical (shadow S) o) : TraceTight S o := by
  apply trace_finite_tight
  apply shadow_finite h
  exact (integrableOn_congr_fun (fun t ht =>
    mass_identity _ _ (abs_pos.mp (zero_lt_one.trans ht))) distant_open.measurableSet).mpr ht

theorem trace_growth_tight (h : C1 S) (hg : Growth (shadow S) o β) (hb : β < 2) :
    TraceTight S o := by
  obtain ⟨C,_,hb'⟩ := hg
  have he := (power_tail (show β-3 < -1 by linarith)).const_mul C
  apply trace_finite_tight
  apply shadow_finite h
  refine Integrable.mono' he (shadow_mask_meas h o).integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem distant_open.measurableSet] with t ht
  have hx : 0 < |t| := zero_lt_one.trans ht
  rw [Real.norm_eq_abs,abs_of_nonneg (massChart_pos _ _ _),mass_identity _ _ (abs_pos.mp hx)]
  change interiorMass (shadow S) o t / |t|^3 ≤ C * |t|^(β-3)
  rw [Real.rpow_sub hx,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact (div_le_div_of_nonneg_right (hb' t ht) (by positivity)).trans_eq (mul_div_assoc _ _ _)

/-! Each moving speed layer has uniformly bounded four-volume and
eventually misses every fixed strictly timelike velocity. -/

lemma skin_weight (hk : 0 < κ) (hU : 4*κ < U) :
    ∃ g : Chart → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      (∀ p ∈ skin U (4*κ/U), g p = 1) ∧
      (∫ p, g p) ≤ 24*κ*unitSize := by
  have hp : 0 < U := lt_trans (by positivity) hU
  let c := 1-4*κ/U
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hp).mpr hU)
  have hc' : c < 1 := sub_lt_self _ (by positivity)
  have hc₂ : c^2 ≤ c := by nlinarith
  obtain ⟨hb,he⟩ := ball_scaled hc
  let w := (Icc (-U) U).indicator (fun _ => (1:ℝ))
  have hi : Integrable w :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hw : (∫ t, w t) = 2*U := by
    unfold w
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      smul_eq_mul,max_eq_left (by linarith)]
    ring
  refine ⟨_,hi.mul_prod (ballWeight_int.sub hb),?_,?_,?_⟩
  · intro p
    have hw' : 0 ≤ w p.1 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    apply mul_nonneg hw'
    apply sub_nonneg.mpr
    by_cases hz : a2 (c⁻¹ • p.2) < 1
    · have h' := (((inner_ball hc _).mp hz).trans_le hc₂).trans hc'
      simp [ballWeight,hz,h']
    simp only [ballWeight,Set.indicator_of_notMem
      (show c⁻¹ • p.2 ∉ {v | a2 v < 1} from hz)]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · intro p hz
    have hx : c < a2 p.2 := by
      have hh : 1 - a2 p.2 < 4*κ/U := hz.2
      unfold c
      linarith
    have hv : a2 p.2 < 1 := hz.1.2
    have hz' : ¬ a2 (c⁻¹ • p.2) < 1 :=
      mt (inner_ball hc _).mp (hc₂.trans hx.le).not_gt
    simp [w,hz.1.1,ballWeight,hv,hz']
  · have eq : (∫ p : Chart, w p.1 * (ballWeight - fun z => ballWeight (c⁻¹ • z)) p.2) =
        (∫ t, w t) * (∫ z, ballWeight z - ballWeight (c⁻¹ • z)) :=
      integral_prod_mul (μ := volume) (ν := volume) w (ballWeight - fun z => ballWeight (c⁻¹ • z))
    rw [eq,hw,integral_sub ballWeight_int hb,he]
    change 2*U*(unitSize-c^3*unitSize) ≤ _
    have hz : 1-c^3 ≤ 3*(1-c) := by
      nlinarith only [mul_nonneg (sq_nonneg (1-c)) (show 0 ≤ c+2 by linarith)]
    have hu : U*(1-c) = 4*κ := by
      unfold c
      rw [sub_sub_cancel,mul_div_cancel₀ _ hp.ne']
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hp.le) unitSize_nonneg
    linarith only [hv,congrArg (fun t => t * unitSize) hu]

lemma skin_vanish {f : Chart → ℝ} (hf : Integrable f) (κ : ℝ) :
    Tendsto (fun U => ∫ p, (skin U (4*κ/U)).indicator f p) atTop (𝓝 0) := by
  have hh (U : ℝ) := hf.indicator (skin_meas U (4*κ/U))
  rw [← integral_zero Chart ℝ]
  apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
    (Eventually.of_forall (fun U => (hh U).aestronglyMeasurable)) _ hf.norm
  · filter_upwards with p
    refine tendsto_const_nhds.congr' ?_
    by_cases hp : p ∈ inside
    · have hd : 0 < gap p.2 := sub_pos.mpr hp
      have he : Tendsto (fun U => 4*κ/U) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      filter_upwards [he.eventually (gt_mem_nhds hd)] with U hu
      exact (Set.indicator_of_notMem
        (show p ∉ skin U (4*κ/U) from fun hw => hu.not_gt hw.2) _).symm
    filter_upwards with U
    exact (Set.indicator_of_notMem
      (show p ∉ skin U (4*κ/U) from fun hw => hp hw.1.2) _).symm
  filter_upwards with U
  filter_upwards with p
  exact norm_indicator_le_norm_self _ _

theorem TraceTight.vanish (ht : TraceTight S o) (h : C1 S) (hk : 0 < κ) :
    Tendsto (charge S o κ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let C := 24*κ*unitSize
  have hc : 0 ≤ C := by have := unitSize_nonneg; unfold C; positivity
  let e := (ε/2)/(C+1)
  have he' : 0 < e := by unfold e; positivity
  have hh : e*C ≤ ε/2 := by
    have hu : e*(C+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨f,hf,hb⟩ := ht e he'
  filter_upwards [eventually_gt_atTop (4*κ),
    (skin_vanish hf κ).eventually (gt_mem_nhds (half_pos he))] with U hU h₁
  obtain ⟨g,hg,hg₀,hg₁,hg₂⟩ := skin_weight hk hU
  have hi := hf.indicator (skin_meas U (4*κ/U))
  have hz : (∫ p, leak S o U (4*κ/U) p) ≤
      (∫ p, (skin U (4*κ/U)).indicator f p) + e * (∫ p, g p) := by
    rw [← integral_const_mul,← integral_add hi (hg.const_mul e)]
    apply integral_mono (leak_int h o _ _) (hi.add (hg.const_mul e))
    intro p
    by_cases hp : p ∈ skin U (4*κ/U)
    · simp only [leak,Pi.add_apply,Set.indicator_of_mem hp,hg₁ p hp,mul_one]
      exact hb p hp.1.2
    simp only [leak,Pi.add_apply,Set.indicator_of_notMem hp,zero_add]
    exact mul_nonneg he'.le (hg₀ _)
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ charge S o κ U from integral_nonneg (leak_pos _ _ _ _))]
  exact hz.trans_lt ((add_lt_add_of_lt_of_le h₁
    ((mul_le_mul_of_nonneg_left hg₂ he'.le).trans hh)).trans_eq (add_halves ε))

theorem tight_shell_peaks (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ht : TraceTight S o) (ha : AWEC S o) (hr : 0 < r) (hu : InteriorVoid S o r)
    (hn : NegativeCap S o) : Floored S o ∧ PeakCost S o r := by
  have hk : 0 < 2*r := by positivity
  have hf := (negative_charge h hc hs ha hk (hollow_of_void hu) hn).floor (ht.vanish h hk)
  exact ⟨hf,peaks_of_floor h hr hu hf⟩

#print axioms shadow_spatial
#print axioms trace_physical_tight
#print axioms trace_growth_tight
#print axioms trace_small_tight
#print axioms skin_weight
#print axioms TraceTight.vanish
#print axioms tight_shell_peaks

end Gravity.QEI.Flux.Virial
