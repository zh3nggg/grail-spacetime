import Gpt.GravityAuditPulseStrict

/-!
Independent endpoints in spacetime. The future estimates can be
supplied at any earlier vertex and the past estimates at any later
vertex. Trace and component/mass data can use different endpoints.
The transfer by chronological inclusion follows the independent review
of the V2 manuscript. The frozen hypotheses of V2 and V3 are unchanged.
-/

noncomputable section
namespace Gravity.Flash.Pulse.Vertex
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone

variable {S : Field} {a b p q : Event} {A B : ℝ → ℝ} {g : Event → ℝ}
variable {t u ε : ℝ} {i : Bool}

/-- A future estimate shifts to a later vertex. A past estimate
shifts to an earlier one. -/
def precedes (i : Bool) (a q : Event) :=
  if i then ‖q.2-a.2‖ < q.1-a.1 else ‖q.2-a.2‖ < a.1-q.1

def wing (i : Bool) : Set ℝ := if i then Ioi 1 else Iio (-1)

lemma wing_open (i : Bool) : IsOpen (wing i) := by
  cases i
  · exact isOpen_Iio
  · exact isOpen_Ioi

lemma wing_far (ht : t ∈ wing i) : 1 < |t| := by
  cases i
  · change t < -1 at ht
    linarith [neg_le_abs t]
  exact lt_of_lt_of_le ht (le_abs_self t)

lemma shifted (hp : precedes i a q) (ht : t ∈ wing i) :
    (q.1-a.1)+t ∈ wing i ∧ |(q.1-a.1)+t| = |q.1-a.1|+|t| ∧
      ‖q.2-a.2‖ ≤ |q.1-a.1| := by
  cases i
  · change ‖q.2-a.2‖ < a.1-q.1 at hp
    change t < -1 at ht
    have hh : q.1-a.1 < 0 := by linarith [norm_nonneg (q.2-a.2)]
    refine ⟨show (q.1-a.1)+t < -1 by linarith,?_,?_⟩
    · rw [abs_of_neg (show (q.1-a.1)+t < 0 by linarith),abs_of_neg hh,
        abs_of_neg (show t < 0 by linarith),neg_add]
    rw [abs_of_neg hh]
    linarith
  change ‖q.2-a.2‖ < q.1-a.1 at hp
  change 1 < t at ht
  have hh : 0 < q.1-a.1 := (norm_nonneg _).trans_lt hp
  refine ⟨show 1 < (q.1-a.1)+t by linarith,?_,hp.le.trans (le_abs_self _)⟩
  rw [abs_of_pos (show 0 < (q.1-a.1)+t by linarith),abs_of_pos hh,
    abs_of_pos (show 0 < t by linarith)]

def average (g : Event → ℝ) (p : Event) (t : ℝ) :=
  ∫ v : Vel, ({v : Vel | a2 v < 1}).indicator
    (fun z => g (p+(t,spatialVec (t • z)))) v

def mass (g : Event → ℝ) (p : Event) (t : ℝ) :=
  ∫ z : Vel in {v | a2 v < t^2}, g (p+(t,spatialVec z))

def pull (g : Event → ℝ) (p : Event) (z : Chart) :=
  g (p + (z.1,spatialVec (z.1 • z.2)))

lemma pull_cont (hg : Continuous g) (p : Event) : Continuous (pull g p) := by
  apply hg.comp
  unfold spatialVec
  fun_prop

lemma average_nonneg (hn : ∀ q, 0 ≤ g q) (p : Event) (t : ℝ) : 0 ≤ average g p t :=
  integral_nonneg (Set.indicator_nonneg (fun _ _ => hn _))

lemma average_eq (g : Event → ℝ) (p : Event) (ht : t ≠ 0) :
    average g p t = mass g p t / |t|^3 := by
  let f := {z : Vel | a2 z < t^2}.indicator (fun z => g (p+(t,spatialVec z)))
  have he (v : Vel) :
      ({z : Vel | a2 z < 1}).indicator (fun z => g (p+(t,spatialVec (t • z)))) v =
      f (t • v) := by
    have hh : a2 (t • v) < t^2 ↔ a2 v < 1 := by
      rw [a2_smul]
      simpa only [mul_one] using
        (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero ht) (b:=a2 v) (c:=1))
    by_cases hv : a2 v < 1
    · exact (indicator_of_mem (show v ∈ {z : Vel | a2 z < 1} from hv) _).trans
        (indicator_of_mem (show t • v ∈ {z : Vel | a2 z < t^2} from hh.mpr hv)
          (fun z => g (p+(t,spatialVec z)))).symm
    rw [indicator_of_notMem (show v ∉ {z : Vel | a2 z < 1} from hv)]
    exact (indicator_of_notMem (show t • v ∉ {z : Vel | a2 z < t^2} from mt hh.mp hv) _).symm
  unfold average
  simp_rw [he]
  rw [Measure.integral_comp_smul volume f t]
  have hr : Module.finrank ℝ Vel = 3 := by simp [Vel]
  rw [hr,abs_inv,abs_pow,smul_eq_mul,← div_eq_inv_mul]
  unfold f mass
  rw [integral_indicator (isOpen_lt a2_cont continuous_const).measurableSet]

private lemma compact_disk (t : ℝ) : IsCompact {v : Vel | a2 v ≤ t^2} := by
  refine (isCompact_closedBall (0 : Vel) |t|).of_isClosed_subset
    (isClosed_le a2_cont continuous_const) ?_
  intro v hv
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro j
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp ((Gravity.QEI.Flux.coord_sq v j).trans hv)

private lemma integrable_disk (hg : Continuous g) (p : Event) (t : ℝ) :
    Integrable ({z : Vel | a2 z < t^2}.indicator (fun z => g (p+(t,spatialVec z)))) := by
  have hc : Continuous (fun z => g (p+(t,spatialVec z))) := by
    unfold spatialVec
    fun_prop
  apply IntegrableOn.integrable_indicator _ (isOpen_lt a2_cont continuous_const).measurableSet
  exact (hc.continuousOn.integrableOn_compact (compact_disk t)).mono_set
    fun v hv => (show a2 v < t^2 from hv).le

lemma translated (a q : Event) (t : ℝ) (z : Space) :
    q + (t,z) = a + ((q.1-a.1)+t,(q.2-a.2)+z) := by
  apply Prod.ext
  · change q.1 + t = a.1 + ((q.1-a.1)+t)
    ring
  change q.2 + z = a.2 + ((q.2-a.2)+z)
  abel

lemma mass_shift (hg : Continuous g) (hn : ∀ q, 0 ≤ g q)
    (hp : precedes i a q) (ht : t ∈ wing i) :
    mass g q t ≤ mass g a ((q.1-a.1)+t) := by
  let b := (q.1-a.1)+t
  let d : Vel := WithLp.ofLp (q.2-a.2)
  have he : |b| = |q.1-a.1|+|t| := (shifted hp ht).2.1
  have hd : spatialVec d = q.2-a.2 := rfl
  have sub (v : Vel) (hv : a2 v < t^2) : a2 (d+v) < b^2 := by
    have hu : ‖spatialVec v‖ < |t| := by
      rw [norm_spatial,Real.sqrt_lt (a2_pos v) (abs_nonneg t),sq_abs]
      exact hv
    suffices hx : ‖spatialVec (d+v)‖ < |b| by
      rwa [norm_spatial,Real.sqrt_lt (a2_pos _) (abs_nonneg b),sq_abs] at hx
    rw [show spatialVec (d+v) = spatialVec d + spatialVec v from rfl,hd,he]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt (shifted hp ht).2.2 hu)
  change mass g q t ≤ mass g a b
  rw [mass,mass,← integral_indicator (isOpen_lt a2_cont continuous_const).measurableSet,
    ← integral_indicator (isOpen_lt a2_cont continuous_const).measurableSet,
    ← integral_add_left_eq_self ({z : Vel | a2 z < b^2}.indicator
      (fun z => g (a+(b,spatialVec z)))) d]
  apply integral_mono (integrable_disk hg q t) ((integrable_disk hg a b).comp_add_left d)
  intro v
  by_cases hv : a2 v < t^2
  · simp only [Set.indicator_of_mem
      (show v ∈ {z : Vel | a2 z < t^2} from hv),Set.indicator_of_mem
      (show d+v ∈ {z : Vel | a2 z < b^2} from sub v hv)]
    rw [translated a q t (spatialVec v)]
    exact le_rfl
  rw [indicator_of_notMem (show v ∉ {z : Vel | a2 z < t^2} from hv)]
  exact Set.indicator_nonneg (fun _ _ => hn _) _

lemma average_shift (hg : Continuous g) (hn : ∀ q, 0 ≤ g q)
    (hp : precedes i a q) (ht : t ∈ wing i) :
    average g q t ≤ (1+|q.1-a.1|)^3 * average g a ((q.1-a.1)+t) := by
  let b := (q.1-a.1)+t
  have he : |b| = |q.1-a.1|+|t| := (shifted hp ht).2.1
  have h₀ : 0 < |t| := zero_lt_one.trans (wing_far ht)
  have h₁ : 0 < |b| := zero_lt_one.trans (wing_far (shifted hp ht).1)
  have hb : |b| ≤ (1+|q.1-a.1|)*|t| := by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (wing_far ht).le (abs_nonneg (q.1-a.1))]
  have hh : mass g a b = average g a b * |b|^3 :=
    ((eq_div_iff (by positivity)).mp (average_eq g a (abs_pos.mp h₁))).symm
  rw [average_eq g q (abs_pos.mp h₀),div_le_iff₀ (by positivity)]
  calc
    _ ≤ mass g a b := mass_shift hg hn hp ht
    _ = average g a b * |b|^3 := hh
    _ ≤ average g a b * ((1+|q.1-a.1|)*|t|)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le hb 3) (average_nonneg hn _ _)
    _ = _ := by change _ = _ * average g a b * _; ring

private lemma chart_mask (g : Event → ℝ) (p : Event) (t : ℝ) :
    (fun v => inside.indicator (pull g p) (t,v)) =
      ({v : Vel | a2 v < 1}).indicator (fun z => g (p+(t,spatialVec (t • z)))) := by
  funext v
  by_cases hv : a2 v < 1 <;> simp [inside,pull,hv]

private lemma chart_meas (hg : Continuous g) (p : Event) :
    StronglyMeasurable (inside.indicator (pull g p)) :=
  (pull_cont hg p).stronglyMeasurable.indicator inside_open.measurableSet

lemma chart_average (g : Event → ℝ) (p : Event) :
    average g p = fun t => ∫ v : Vel, inside.indicator (pull g p) (t,v) := by
  funext t
  exact congrArg (fun f : Vel → ℝ => ∫ v, f v) (chart_mask g p t).symm

lemma average_meas (hg : Continuous g) (p : Event) : StronglyMeasurable (average g p) := by
  rw [chart_average]
  exact (chart_meas hg p).integral_prod_right'

lemma chart_int (hg : Continuous g) (hn : ∀ q, 0 ≤ g q) (p : Event) :
    Integrable (inside.indicator (pull g p)) ↔ Integrable (average g p) := by
  have hi (t : ℝ) : Integrable (fun v => inside.indicator (pull g p) (t,v)) := by
    rw [chart_mask]
    have hc : Continuous (fun z : Vel => g (p+(t,spatialVec (t • z)))) := by
      unfold spatialVec
      fun_prop
    apply IntegrableOn.integrable_indicator _ (isOpen_lt a2_cont continuous_const).measurableSet
    exact (hc.continuousOn.integrableOn_compact unit_ball).mono_set
      fun v hv => (show a2 v < 1 from hv).le
  have he := integrable_prod_iff (μ := volume) (ν := volume)
    (f := inside.indicator (pull g p)) (chart_meas hg p).aestronglyMeasurable
  have hx (z : Chart) : ‖inside.indicator (pull g p) z‖ = inside.indicator (pull g p) z := by
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hn _) _)
  rw [chart_average]
  simpa only [Eventually.of_forall hi,true_and,hx] using! he

lemma average_local (hg : Continuous g) (p : Event) :
    IntegrableOn (average g p) (Icc (-1) 1) := by
  let Z := Icc (-1:ℝ) 1
  let B := {v | a2 v < 1}
  have hm : MeasurableSet B := (isOpen_lt a2_cont continuous_const).measurableSet
  have hh : IntegrableOn (pull g p) (Z ×ˢ B) :=
    ((pull_cont hg p).continuousOn.integrableOn_compact
      ((show IsCompact Z from isCompact_Icc).prod unit_ball)).mono_set
        (fun _ hx => ⟨hx.1,(show _ < (1:ℝ) from hx.2).le⟩)
  have he : Integrable ((Z ×ˢ B).indicator (pull g p))
      ((volume : Measure ℝ).prod (volume : Measure Vel)) :=
    hh.integrable_indicator (measurableSet_Icc.prod hm)
  suffices hx : Z.indicator (average g p) =
      fun t => ∫ v : Vel, (Z ×ˢ B).indicator (pull g p) (t,v) by
    apply (integrable_indicator_iff measurableSet_Icc).mp
    rw [hx]
    exact he.integral_prod_left
  rw [chart_average]
  funext t
  by_cases ht : t ∈ Z
  · rw [indicator_of_mem ht]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : a2 v < 1 <;> simp [inside,B,ht,hv]
  simp [ht]

lemma average_translate (hg : Continuous g) (hn : ∀ q, 0 ≤ g q)
    (hp : precedes i a q) (hi : IntegrableOn (average g a) (wing i)) :
    IntegrableOn (average g q) (wing i) := by
  have hm := (wing_open i).measurableSet
  have hu := ((hi.integrable_indicator hm).comp_add_left (q.1-a.1)).const_mul
    ((1+|q.1-a.1|)^3)
  apply (integrable_indicator_iff hm).mp
  apply hu.mono' ((average_meas hg q).indicator hm).aestronglyMeasurable
  filter_upwards with s
  change ‖(wing i).indicator (average g q) s‖ ≤
    _ * (wing i).indicator (average g a) ((q.1-a.1)+s)
  by_cases hs : s ∈ wing i
  · rw [indicator_of_mem hs,indicator_of_mem (shifted hp hs).1,
      Real.norm_eq_abs,abs_of_nonneg (average_nonneg hn _ _)]
    exact average_shift hg hn hp hs
  rw [indicator_of_notMem hs,norm_zero]
  exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => average_nonneg hn _ _) _)

/-! The exact one-sided integrable excess associated with TraceTight. -/

def excess (S : Field) (ε : ℝ) (q : Event) :=
  max (max (-Trace S q) 0 - ε) 0

def TailTight (S : Field) (i : Bool) (p : Event) :=
  ∀ ε : ℝ, 0 < ε → IntegrableOn (average (excess S ε) p) (wing i)

lemma excess_nonneg (S : Field) (ε : ℝ) (q : Event) : 0 ≤ excess S ε q := le_max_right _ _

lemma excess_cont (h : Regular S) (ε : ℝ) : Continuous (excess S ε) := by
  have hc : Continuous (Trace S) :=
    (h.smooth (1,0) (1,0)).continuous.neg.add
      (continuous_finsetSum _ fun i _ => (h.smooth (0,axes i) (0,axes i)).continuous)
  exact ((hc.neg.max continuous_const).sub continuous_const).max continuous_const

lemma pull_excess (S : Field) (ε : ℝ) (p : Event) (z : Chart) :
    pull (excess S ε) p z = max (deficit (coords S p) 0 z - ε) 0 := by
  have he : Gravity.QEI.Flux.ray (0:Pt) z = z.1 • driver z.2 := by
    funext j
    simp [Gravity.QEI.Flux.ray,affine]
  rw [deficit_cart,he,map_smul,cart_driver]
  have hx : z.1 • ((1,spatialVec z.2):Event) = (z.1,spatialVec (z.1 • z.2)) := by
    apply Prod.ext
    · change z.1 * 1 = z.1
      rw [mul_one]
    rfl
  rw [hx]
  rfl

theorem tight_iff (h : Regular S) (p : Event) :
    TraceTight (coords S p) 0 ↔ ∀ i, TailTight S i p := by
  constructor
  · intro ht i ε he
    obtain ⟨f,hf,hh⟩ := ht ε he
    suffices hx : Integrable (average (excess S ε) p) from hx.integrableOn
    apply (chart_int (excess_cont h ε) (excess_nonneg S ε) p).mp
    apply hf.abs.mono' (chart_meas (excess_cont h ε) p).aestronglyMeasurable
    filter_upwards with z
    by_cases hz : z ∈ inside
    · rw [indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg
        (show 0 ≤ pull (excess S ε) p z from excess_nonneg S ε _),pull_excess]
      exact max_le ((sub_le_iff_le_add.mpr (hh z hz)).trans (le_abs_self _)) (abs_nonneg _)
    rw [indicator_of_notMem hz,norm_zero]
    exact abs_nonneg _
  intro ht ε he
  have h₀ := average_local (excess_cont h ε) p
  have hu : Icc (-1:ℝ) 1 ∪ wing true ∪ wing false = univ := by
    apply eq_univ_of_forall
    intro s
    rcases lt_or_ge s (-1) with hs|hs
    · exact Or.inr hs
    rcases le_or_gt s 1 with hx|hx
    · exact Or.inl (Or.inl ⟨hs,hx⟩)
    exact Or.inl (Or.inr hx)
  have hi := (h₀.union (ht true ε he)).union (ht false ε he)
  rw [hu,integrableOn_univ] at hi
  refine ⟨_,(chart_int (excess_cont h ε) (excess_nonneg S ε) p).mpr hi,?_⟩
  intro z hz
  rw [indicator_of_mem hz,pull_excess]
  exact sub_le_iff_le_add.mp (le_max_left _ _)

lemma TailTight.move (ht : TailTight S i a) (h : Regular S) (hp : precedes i a q) :
    TailTight S i q :=
  fun ε he => average_translate (excess_cont h ε) (excess_nonneg S ε) hp (ht ε he)

def Flanks (P : Bool → Event → Prop) (q : Event) := ∀ i, ∃ a, precedes i a q ∧ P i a

lemma precedes_open_left (i : Bool) (q : Event) : IsOpen {a | precedes i a q} := by
  cases i <;> apply isOpen_lt <;> fun_prop

lemma precedes_open_right (i : Bool) (a : Event) : IsOpen {q | precedes i a q} := by
  cases i <;> apply isOpen_lt <;> fun_prop

lemma flanks_open (P : Bool → Event → Prop) : IsOpen {q | Flanks P q} := by
  have he : {q | Flanks P q} = ⋂ i : Bool, ⋃ a, ⋃ (_ : P i a), {q | precedes i a q} := by
    ext q
    simp only [mem_ofPred_eq,Flanks,mem_iInter,mem_iUnion,exists_prop,and_comm]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iUnion fun a =>
    isOpen_iUnion fun _ => precedes_open_right i a

def DenseOn (P : Event → Prop) :=
  ∀ O : Set Event, IsOpen O → O.Nonempty → O ⊆ patch → ∃ p ∈ O, P p

lemma flanks_of_dense {P : Bool → Event → Prop} (h : ∀ i, DenseOn (P i)) (hp : p ∈ patch) :
    Flanks P p := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp patch_open p hp
  intro i
  have hx : (patch ∩ {a | precedes i a p}).Nonempty := by
    let s := if i then -(r/2) else r/2
    refine ⟨p + (s,0),hb ?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Prod.norm_def]
      change max ‖s‖ ‖(0:Space)‖ < r
      rw [norm_zero,Real.norm_eq_abs]
      exact max_lt (by cases i <;> simp [s,abs_of_pos (half_pos hr),half_lt_self hr]) hr
    change precedes i (p+(s,0)) p
    cases i <;> simp [precedes,s] <;> linarith
  obtain ⟨a,ha,ha'⟩ := h i _ (patch_open.inter (precedes_open_left i p)) hx inter_subset_left
  exact ⟨a,ha.2,ha'⟩

theorem tight_of_flanks (h : Regular S) (hp : Flanks (TailTight S) p) :
    TraceTight (coords S p) 0 := by
  refine (tight_iff h p).mpr fun i => ?_
  obtain ⟨a,ha,ht⟩ := hp i
  exact ht.move h ha

theorem tight_of_dense (h : Regular S) (ht : DenseOn (fun q => TraceTight (coords S q) 0))
    (hp : p ∈ patch) : TraceTight (coords S p) 0 := by
  apply tight_of_flanks h
  apply flanks_of_dense _ hp
  intro i O ho hx hu
  obtain ⟨q,hq,ht'⟩ := ht O ho hx hu
  exact ⟨q,hq,(tight_iff h q).mp ht' i⟩

theorem necessary_separate (h : ShellModel S)
    (ht : DenseOn (fun q => TraceTight (coords S q) 0)) (hbgt : OftenBudget S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    CoversCosts A B := by
  refine h.tight_budget ?_ ha hb
  intro O ho hx hu
  obtain ⟨q,hq,hc⟩ := hbgt O ho hx hu
  exact ⟨q,hq,tight_of_dense h.regular ht (hu hq),hc⟩

/-! The two budgets can also be supplied separately at one vertex
per time direction. Only the time of the observation shifts. -/

def sumAbs (S : Field) (p : Event) := ∑ i, ∑ j, |S p (axis i) (axis j)|

lemma sumAbs_cont (h : Regular S) : Continuous (sumAbs S) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (h.smooth (axis i) (axis j)).continuous.abs

lemma sumAbs_nonneg (S : Field) (p : Event) : 0 ≤ sumAbs S p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma sumAbs_mass (S : Field) (p : Event) (t : ℝ) :
    mass (sumAbs S) p t = interiorMass (coords S p) 0 t := by
  simp only [mass,sumAbs,interiorMass,Gravity.QEI.Flux.spatial,coords,zero_add,cart_split]

lemma interior_nonneg (S : Field) (p : Event) (t : ℝ) :
    0 ≤ interiorMass (coords S p) 0 t := by
  rw [← sumAbs_mass,mass]
  exact integral_nonneg (fun _ => sumAbs_nonneg S _)

def TailBudget (S : Field) (A B : ℝ → ℝ) (i : Bool) (p : Event) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in atTop, ∀ t : ℝ, |t| = u → t ∈ wing i →
    (∀ x j k, |S (p+(t,x)) (axis j) (axis k)| ≤ C * A u) ∧
    interiorMass (coords S p) 0 t ≤ C * B u

lemma tail_of_budget (hb : Budget S p A B) (i : Bool) : TailBudget S A B i p := by
  obtain ⟨C,hC,hb⟩ := hb
  exact ⟨C,hC,hb.mono fun _ h t ht _ => h t ht⟩

lemma monotone_sample {x y u v C D : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ C*u)
    (hc : 0 < C) (hcd : C ≤ D) (hu : u ≤ v) : x ≤ D*v := by
  have hn : 0 ≤ u := nonneg_of_mul_nonneg_right (hx.trans (hxy.trans hy)) hc
  exact hxy.trans (hy.trans (mul_le_mul hcd hu hn (hc.le.trans hcd)))

theorem shifted_budget (h : Regular S) (hx : Flanks (TailBudget S A B) q)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    ∃ r : ℝ, 0 ≤ r ∧ Budget S q (fun u => A (r+u)) (fun u => B (r+u)) := by
  choose p hp hbud using hx
  choose C hC hcut using hbud
  let d := fun i => |q.1-(p i).1|
  let r := max (d true) (d false)
  let D := max (C true) (C false)
  have hd (i : Bool) : d i ≤ r := by
    cases i
    · exact le_max_right _ _
    exact le_max_left _ _
  have hD (i : Bool) : C i ≤ D := by
    cases i
    · exact le_max_right _ _
    exact le_max_left _ _
  have hr : 0 ≤ r := (abs_nonneg _).trans (hd true)
  have hf := eventually_all.mpr fun i =>
    (tendsto_atTop_add_const_left atTop (d i) tendsto_id).eventually (hcut i)
  refine ⟨r,hr,D,(hC true).trans_le (hD true),?_⟩
  filter_upwards [hf,eventually_gt_atTop (1:ℝ)] with u hu hu'
  intro t ht
  have hw : ∃ i : Bool, t ∈ wing i := by
    rcases lt_or_ge t 0 with ht'|ht'
    · rw [abs_of_neg ht'] at ht
      exact ⟨false,show t < -1 by linarith⟩
    rw [abs_of_nonneg ht'] at ht
    exact ⟨true,show 1 < t by linarith⟩
  obtain ⟨i,hi⟩ := hw
  obtain ⟨hw,he,_⟩ := shifted (hp i) hi
  rw [ht] at he
  obtain ⟨h₁,h₂⟩ := hu i _ he hw
  have hu₀ : 0 < u := zero_lt_one.trans hu'
  have hu₁ : d i + u ∈ Ici (0:ℝ) := mem_Ici.mpr (add_nonneg (abs_nonneg _) hu₀.le)
  have hu₂ : r + u ∈ Ici (0:ℝ) := mem_Ici.mpr (add_nonneg hr hu₀.le)
  have h₃ := add_le_add_left (hd i) u
  constructor
  · intro x j k
    rw [translated (p i) q t x]
    exact monotone_sample (abs_nonneg _) le_rfl (h₁ _ _ _) (hC i) (hD i) (ha hu₁ hu₂ h₃)
  have hm := mass_shift (sumAbs_cont h) (sumAbs_nonneg S) (hp i) hi
  rw [sumAbs_mass,sumAbs_mass] at hm
  exact monotone_sample (interior_nonneg _ _ _) hm h₂ (hC i) (hD i) (hb hu₁ hu₂ h₃)

lemma shifted_mono (ha : MonotoneOn A (Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (fun u => A (r+u)) (Ici 0) := by
  intro u hu v hv h
  exact ha (mem_Ici.mpr (add_nonneg hr hu)) (mem_Ici.mpr (add_nonneg hr hv))
    (add_le_add_right h _)

lemma unshift (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) {r : ℝ} (hr : 0 ≤ r)
    (hc : CoversCosts (fun u => A (r+u)) (fun u => B (r+u))) : CoversCosts A B := by
  obtain ⟨a,b,ha',hb',hc⟩ := hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  refine ⟨a/2,b/8,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (2*N),eventually_gt_atTop (2*r)] with u hu hu'
  have ht : 0 ≤ u := by linarith
  obtain ⟨h₁,h₂⟩ := hN (u/2) (by linarith)
  have h₃ : r + u/2 ∈ Ici (0:ℝ) := mem_Ici.mpr (by positivity)
  have h₄ : r + u/2 ≤ u := by linarith
  rw [show a/2*u = a*(u/2) by ring,show b/8*u^3 = b*(u/2)^3 by ring]
  exact ⟨h₁.trans (ha h₃ ht h₄),h₂.trans (hb h₃ ht h₄)⟩

lemma unshift_area (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) {r : ℝ} (hr : 0 ≤ r)
    (hc : AreaCosts (fun u => A (r+u)) (fun u => B (r+u))) : AreaCosts A B := by
  obtain ⟨a,b,ha',hb',hc⟩ := hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  refine ⟨a,b/4,ha',by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (2*N),eventually_gt_atTop (2*r)] with u hu hu'
  have ht : 0 ≤ u := by linarith
  obtain ⟨h₁,h₂⟩ := hN (u/2) (by linarith)
  have h₃ : r + u/2 ∈ Ici (0:ℝ) := mem_Ici.mpr (by positivity)
  have h₄ : r + u/2 ≤ u := by linarith
  rw [show b/4*u^2 = b*(u/2)^2 by ring]
  exact ⟨h₁.trans (ha h₃ ht h₄),h₂.trans (hb h₃ ht h₄)⟩

/-! The vertices may lie outside the open observation patch. The
chronological interval where all relevant estimates meet must overlap it. -/

def Split (S : Field) (A B : ℝ → ℝ) :=
  ∃ q ∈ patch, Flanks (TailBudget S A B) q

def SplitTight (S : Field) (A B : ℝ → ℝ) :=
  ∃ q ∈ patch, Flanks (TailBudget S A B) q ∧ Flanks (TailTight S) q

lemma split_of_often (h : OftenBudget S A B) (hp : p ∈ patch) :
    Flanks (TailBudget S A B) p := by
  apply flanks_of_dense _ hp
  intro i O ho hx hu
  obtain ⟨q,hq,hb⟩ := h O ho hx hu
  exact ⟨q,hq,tail_of_budget hb i⟩

lemma split_tight_of_separate (h : Regular S) (ht : DenseOn (fun q => TraceTight (coords S q) 0))
    (hbud : OftenBudget S A B) : SplitTight S A B := by
  refine ⟨_,patch_zero,split_of_often hbud patch_zero,flanks_of_dense ?_ patch_zero⟩
  intro i O ho hx hu
  obtain ⟨q,hq,hq'⟩ := ht O ho hx hu
  exact ⟨q,hq,(tight_iff h q).mp hq' i⟩

theorem area_of_split (h : ShellModel S) (hx : Split S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : AreaCosts A B := by
  obtain ⟨q,hq,hf⟩ := hx
  let O := patch ∩ {p | Flanks (TailBudget S A B) p}
  have ho : IsOpen O := patch_open.inter (flanks_open _)
  obtain ⟨Q,_,⟨p,hp⟩,hs,hh⟩ := h.choice_patch ho ⟨q,hq,hf⟩ inter_subset_left
  obtain ⟨r,hr,hb'⟩ := shifted_budget h.regular (hs hp).2 ha hb
  exact unshift_area ha hb hr (hb'.area (hh p hp) h (hs hp).1
    (shifted_mono ha hr) (shifted_mono hb hr))

theorem costs_of_split (h : ShellModel S) (hx : SplitTight S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B := by
  obtain ⟨q,hq,hf,ht⟩ := hx
  let O := patch ∩ ({p | Flanks (TailBudget S A B) p} ∩ {p | Flanks (TailTight S) p})
  have ho : IsOpen O := patch_open.inter ((flanks_open _).inter (flanks_open _))
  obtain ⟨Q,_,⟨p,hp⟩,hs,hh⟩ := h.band_patch ho ⟨q,hq,hf,ht⟩ inter_subset_left
  obtain ⟨r,hr,hb'⟩ := shifted_budget h.regular (hs hp).2.1 ha hb
  have hh' := (hh p hp (tight_of_flanks h.regular (hs hp).2.2)).2
  exact unshift ha hb hr (hb'.of_band hh' (shifted_mono ha hr) (shifted_mono hb hr))

theorem observed_of_split (h : Observed S) (hc : DenseOn (ResponseCap S)) (hx : Split S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B := by
  obtain ⟨q,hq,hf⟩ := hx
  let O := patch ∩ {p | Flanks (TailBudget S A B) p}
  have ho : IsOpen O := patch_open.inter (flanks_open _)
  obtain ⟨Q,hQ,hQ',hs,n,ρ,N,hn,hr,hN,hz⟩ := h.tube ho ⟨q,hq,hf⟩ inter_subset_left
  obtain ⟨p,hp,hc'⟩ := hc Q hQ hQ' (hs.trans inter_subset_left)
  obtain ⟨r,hr',hb'⟩ := shifted_budget h.regular (hs hp).2 ha hb
  have hh := (h.band (hs hp).1 hn hr hN (hz p hp) hc').2
  exact unshift ha hb hr' (hb'.of_band hh (shifted_mono ha hr') (shifted_mono hb hr'))

lemma dense_of_all {P : Event → Prop} (h : ∀ q ∈ patch, P q) : DenseOn P := by
  intro O _ hx hu
  obtain ⟨q,hq⟩ := hx
  exact ⟨q,hq,h q (hu hq)⟩

theorem strict_of_split (h : Strict S) (hx : Split S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B :=
  observed_of_split h.1 (dense_of_all (fun q hq => (h.2.2 q hq).cap)) hx ha hb

theorem endpoint_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    ((∃ S, ShellModel S ∧ Split S A B) ↔ AreaCosts A B) ∧
    ((∃ S, ShellModel S ∧ DenseOn (fun q => TraceTight (coords S q) 0) ∧
      OftenBudget S A B) ↔ CoversCosts A B) ∧
    ((∃ S, ShellModel S ∧ SplitTight S A B) ↔ CoversCosts A B) ∧
    ((∃ S, Observed S ∧ DenseOn (ResponseCap S) ∧ Split S A B) ↔ CoversCosts A B) ∧
    ((∃ S, Strict S ∧ Split S A B) ↔ CoversCosts A B) := by
  have he (hc : CoversCosts A B) : ∃ S, ShellModel S ∧
      DenseOn (fun q => TraceTight (coords S q) 0) ∧ OftenBudget S A B := by
    obtain ⟨S,h,hh⟩ := (monotone_iff ha hb).1.mpr hc
    exact ⟨_,h.shell,dense_of_all (fun q _ => h.trace_tight q),dense_of_all (P:=fun q => Budget S q A B) hh⟩
  have hs (hc : CoversCosts A B) : ∃ S, Strict S ∧ Split S A B := by
    obtain ⟨S,h,hh⟩ := (observer_iff ha hb).2.1.mpr hc
    exact ⟨S,h,_,patch_zero,split_of_often hh patch_zero⟩
  refine ⟨⟨?_,?_⟩,⟨?_,he⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,hs⟩⟩
  · rintro ⟨_,h,hx⟩
    exact area_of_split h hx ha hb
  · intro hc
    obtain ⟨S,h,hh⟩ := (area_iff ha hb).2.mpr hc
    exact ⟨S,h,_,patch_zero,split_of_often hh patch_zero⟩
  · rintro ⟨_,h,ht,hx⟩
    exact necessary_separate h ht hx ha hb
  · rintro ⟨_,h,hx⟩
    exact costs_of_split h hx ha hb
  · intro hc
    obtain ⟨S,h,ht,hx⟩ := he hc
    exact ⟨S,h,split_tight_of_separate h.regular ht hx⟩
  · rintro ⟨_,h,ht,hx⟩
    exact observed_of_split h ht hx ha hb
  · intro hc
    obtain ⟨S,h,hx⟩ := hs hc
    exact ⟨S,h.1,dense_of_all (fun q hq => (h.2.2 q hq).cap),hx⟩
  rintro ⟨_,h,hx⟩
  exact strict_of_split h hx ha hb

#print axioms mass_shift
#print axioms average_shift
#print axioms tight_iff
#print axioms tight_of_flanks
#print axioms tight_of_dense
#print axioms necessary_separate
#print axioms shifted_budget
#print axioms area_of_split
#print axioms costs_of_split
#print axioms observed_of_split
#print axioms strict_of_split
#print axioms endpoint_iff

end Gravity.Flash.Pulse.Vertex
