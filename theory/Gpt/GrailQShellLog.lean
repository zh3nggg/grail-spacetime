import Gpt.GrailQShellSigns
import Mathlib.Topology.Order.MonotoneConvergence

/-! Classical rates need only have a smooth, sufficiently slow,
nonintegrable tail. Their values near the singularities of iterated
logarithms play no role. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

structure Late (l : ℝ → ℝ) : Prop where
  smooth : ∀ᶠ x in atTop, ContDiffAt ℝ ∞ l x
  pace : ∀ᶠ x in atTop, 0 ≤ l x ∧ l x ≤ 1/x
  grow : ∃ f : ℝ → ℝ, Tendsto f atTop atTop ∧ ∀ᶠ x in atTop, HasDerivAt f (l x) x

lemma gain {l f : ℝ → ℝ} (hc : Continuous l) (ht : Tendsto f atTop atTop)
    (hh : ∀ᶠ x in atTop, HasDerivAt f (l x) x) :
    Tendsto (fun x => ∫ t in (0:ℝ)..x, l t) atTop atTop := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 hh
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop A,
    ht.eventually (eventually_ge_atTop (M+f A-(∫ t in (0:ℝ)..A, l t)))] with x hx he
  change M ≤ ∫ t in (0:ℝ)..x, l t
  have hd : (∫ t in A..x, l t) = f x-f A :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h =>
      hA t (show t ∈ Icc A x from uIcc_of_le hx ▸ h).1) (hc.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 A) (hc.intervalIntegrable A x),hd]
  linarith only [he]

lemma Late.extend {l : ℝ → ℝ} (h : Late l) : ∃ g, Rate g ∧ g =ᶠ[atTop] l := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 h.smooth
  let ζ (t : ℝ) := A+clip (t-A)
  let g (t : ℝ) := l (ζ t)
  have hc : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 (fun t => (hA (ζ t) ?_).comp t ?_)
    · exact le_add_of_nonneg_right (clip_pos _).le
    exact (show ContDiff ℝ ∞ ζ by unfold ζ; fun_prop).contDiffAt
  have he (t : ℝ) (ht : A+2 < t) : g t = l t := by
    unfold g ζ
    rw [clip_eq (by linarith only [ht] : 2 ≤ t-A)]
    ring_nf
  have hu : g =ᶠ[atTop] l := (eventually_gt_atTop (A+2)).mono he
  refine ⟨g,⟨hc,?_,?_⟩,hu⟩
  · filter_upwards [h.pace,eventually_gt_atTop (A+2)] with t ht ht'
    rw [he t ht']
    exact ht
  obtain ⟨f,hf,hh⟩ := h.grow
  refine gain hc.continuous hf ?_
  filter_upwards [hh,hu] with x hx hd
  rwa [hd]

lemma first_late : Late (fun x : ℝ => 1/x) := by
  refine ⟨?_,?_,log,Real.tendsto_log_atTop,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact contDiffAt_const.div contDiffAt_id hx.ne'
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact ⟨by positivity,le_rfl⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  simpa only [one_div] using Real.hasDerivAt_log hx.ne'

lemma Late.step {l : ℝ → ℝ} (h : Late l) : Late (fun x => l (log x)/x) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually h.smooth]
      with x hx hs
    exact (hs.comp x (Real.contDiffAt_log.mpr hx.ne')).div contDiffAt_id hx.ne'
  · filter_upwards [eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      Real.tendsto_log_atTop.eventually h.pace] with x hx hl hh
    obtain ⟨hp,hu⟩ := hh
    exact ⟨div_nonneg hp hx.le,div_le_div_of_nonneg_right
      (hu.trans (one_div_le_one_div_of_le zero_lt_one hl |>.trans_eq (by norm_num))) hx.le⟩
  obtain ⟨f,hf,hh⟩ := h.grow
  refine ⟨fun x => f (log x),hf.comp Real.tendsto_log_atTop,?_⟩
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually hh] with x hx hs
  simpa only [div_eq_mul_inv] using! hs.comp x (Real.hasDerivAt_log hx.ne')

def iterated : ℕ → ℝ → ℝ
  | 0 => fun x => 1/x
  | n+1 => fun x => iterated n (log x)/x

theorem iterated_late (n : ℕ) : Late (iterated n) := by
  induction n with
  | zero => exact first_late
  | succ n ih => exact ih.step

theorem Late.clock {l : ℝ → ℝ} (h : Late l) : ∃ K : Clock, K.l =ᶠ[atTop] l := by
  obtain ⟨g,hg,he⟩ := h.extend
  obtain ⟨K,hK⟩ := hg.exists_clock
  exact ⟨K,hK ▸ he⟩

#print axioms Late.clock
#print axioms iterated_late

end Gravity.QEI.Shell

/-! Equivalence between the primitive condition and divergence of the
ordinary nonnegative integral on every sufficiently late half-axis. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

structure Regular (l : ℝ → ℝ) : Prop where
  smooth : ∀ᶠ x in atTop, ContDiffAt ℝ ∞ l x
  pace : ∀ᶠ x in atTop, 0 ≤ l x ∧ l x ≤ 1/x

def Exhaust (l : ℝ → ℝ) : Prop := ∀ a : ℝ, ¬ IntegrableOn l (Ioi a)

variable {f : ℝ → ℝ}

lemma regular_extension (hf : Regular f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 ≤ g t) ∧ g =ᶠ[atTop] f := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hf.smooth.and hf.pace)
  let ζ (t : ℝ) := A+clip (t-A)
  have he (t : ℝ) : A ≤ ζ t := le_add_of_nonneg_right (clip_pos _).le
  refine ⟨fun t => f (ζ t),?_,fun t => (hA _ (he t)).2.1,?_⟩
  · exact contDiff_iff_contDiffAt.2 (fun t => (hA _ (he t)).1.comp t
      (show ContDiff ℝ ∞ ζ by unfold ζ; fun_prop).contDiffAt)
  filter_upwards [eventually_gt_atTop (A+2)] with t ht
  unfold ζ
  rw [clip_eq (by linarith only [ht] : 2 ≤ t-A)]
  ring_nf

lemma Regular.late (hf : Regular f) (hn : Exhaust f) : Late f := by
  obtain ⟨g,hg,hp,he⟩ := regular_extension hf
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, g t
  have hd (x : ℝ) : HasDerivAt F (g x) x := intervalIntegral.integral_hasDerivAt_right
    (hg.continuous.intervalIntegrable _ _)
    hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hm : Monotone F := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) (fun t => (hp t).trans_eq (hd t).deriv.symm)
  refine ⟨hf.smooth,hf.pace,F,?_,?_⟩
  · refine (tendsto_atTop_of_monotone hm).resolve_right ?_
    rintro ⟨l,hl⟩
    obtain ⟨A,hA⟩ := eventually_atTop.1 he
    have hu := integrableOn_Ioi_deriv_of_nonneg' (a := A) (fun t _ => hd t)
      (fun t _ => hp t) hl
    exact hn A (hu.congr_fun (fun t ht => hA t ht.le) measurableSet_Ioi)
  filter_upwards [he] with x hx
  exact (hd x).congr_deriv hx

lemma Late.regular (hf : Late f) : Regular f := ⟨hf.smooth,hf.pace⟩

lemma Late.exhaust (hf : Late f) : Exhaust f := by
  obtain ⟨K,hK⟩ := hf.clock
  intro a hi
  obtain ⟨L,hl⟩ := eventually_atTop.1 (hK.and (eventually_ge_atTop a))
  have ha := (hl L le_rfl).2
  have he : IntegrableOn K.l (Ioi L) :=
    (hi.mono_set (Ioi_subset_Ioi ha)).congr_fun (fun t ht => (hl t ht.le).1.symm) measurableSet_Ioi
  have ht := intervalIntegral_tendsto_integral_Ioi _ he tendsto_id
  have hu : Tendsto (fun t => ∫ x in (0:ℝ)..t, K.l x) atTop
      (𝓝 ((∫ x in (0:ℝ)..L, K.l x)+(∫ x in Ioi L, K.l x))) :=
    (ht.const_add _).congr (fun t => intervalIntegral.integral_add_adjacent_intervals
      (K.cont.intervalIntegrable 0 L) (K.cont.intervalIntegrable L t))
  exact not_tendsto_nhds_of_tendsto_atTop K.grow _ hu

theorem late_iff (hf : Regular f) : Late f ↔ Exhaust f :=
  ⟨Late.exhaust,hf.late⟩

end Gravity.QEI.Shell

/-! No smallness or continuity of the comparison budget is required
for the obstruction. The physical dimension supplies the power two. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
variable {S : Tensor} {o : Pt} {l : ℝ → ℝ}

def Bound (S : Tensor) (o : Pt) (l : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
    interiorMass S o t+interiorMass S o (-t) ≤ C*t^2*l (log t)

lemma bounded_chart (h : C1 S) (o : Pt) (r : ℝ) :
    IntegrableOn (massChart S o) (Icc (-r) r) := by
  let Z := Icc (-r) r
  let B := {v | a2 v < 1}
  have hm : MeasurableSet B := (isOpen_lt a2_cont continuous_const).measurableSet
  have hh : IntegrableOn (gross S o) (Z ×ˢ B) :=
    ((h.total_cont o).continuousOn.integrableOn_compact
      ((show IsCompact Z from isCompact_Icc).prod unit_ball)).mono_set
        (fun _ hx => ⟨hx.1,(show _ < (1:ℝ) from hx.2).le⟩)
  have he : Integrable ((Z ×ˢ B).indicator (gross S o))
      ((volume : Measure ℝ).prod (volume : Measure Vel)) :=
    hh.integrable_indicator (measurableSet_Icc.prod hm)
  have hf : Z.indicator (massChart S o) =
      fun t => ∫ v : Vel, (Z ×ˢ B).indicator (gross S o) (t,v) := by
    funext t
    by_cases ht : t ∈ Z
    · rw [Set.indicator_of_mem ht,massChart]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : v ∈ B
      · rw [Set.indicator_of_mem (show (t,v) ∈ Z ×ˢ B from ⟨ht,hv⟩),
          mask,Set.indicator_of_mem (show (t,v) ∈ inside from hv)]
      rw [Set.indicator_of_notMem (show (t,v) ∉ Z ×ˢ B from fun hx => hv hx.2),
        mask,Set.indicator_of_notMem (show (t,v) ∉ inside from hv)]
    have hn (v : Vel) : (t,v) ∉ Z ×ˢ B := fun hx => ht hx.1
    simp [ht,hn]
  apply (integrable_indicator_iff (show MeasurableSet Z from measurableSet_Icc)).mp
  rw [hf]
  exact he.integral_prod_left


lemma Bound.normal (h : Bound S o l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      massChart S o t+massChart S o (-t) ≤ C*(t⁻¹*l (log t)) := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with t ht hp
  rw [mass_identity _ _ hp.ne',mass_identity _ _ (neg_ne_zero.mpr hp.ne'),abs_neg,
    abs_of_pos hp,← add_div]
  refine (div_le_div_of_nonneg_right ht (pow_pos hp _).le).trans_eq ?_
  field_simp

lemma Bound.finite (h : C1 S) (hb : Bound S o l) (hi : IntegrableOn l (Ioi a)) : FiniteCone S o := by
  obtain ⟨C,_,he⟩ := hb.normal
  obtain ⟨T,ht⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop (exp a)))
  have hp := (Real.exp_pos a).trans_le (ht T le_rfl).2
  have hh : IntegrableOn l (Ioi (log T)) :=
    hi.mono_set (Ioi_subset_Ioi ((Real.le_log_iff_exp_le hp).mpr (ht T le_rfl).2))
  have hg := ((integrableOn_comp_log_Ioi l hp).mpr hh).const_mul C
  have hd : IntegrableOn (massChart S o) (Ioi T) := by
    refine hg.mono' (h.mass_meas o).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h₁
    rw [Real.norm_eq_abs,abs_of_nonneg (massChart_pos _ _ _)]
    exact (le_add_of_nonneg_right (massChart_pos S o (-t))).trans (ht t h₁.le).1
  have hf : IntegrableOn (fun t => massChart S o (-t)) (Ioi T) := by
    refine hg.mono' ((h.mass_meas o).comp_measurable measurable_neg).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h₁
    rw [Real.norm_eq_abs,abs_of_nonneg (massChart_pos _ _ _)]
    exact (le_add_of_nonneg_left (massChart_pos S o t)).trans (ht t h₁.le).1
  have hl : IntegrableOn (massChart S o) (Iio (-T)) := by
    rw [← integrable_indicator_iff measurableSet_Iio]
    have hn := (hf.integrable_indicator measurableSet_Ioi).comp_neg
    refine hn.congr ?_
    filter_upwards with t
    simp [indicator,lt_neg]
  have hu : Icc (-T) T ∪ Ioi T ∪ Iio (-T) = univ := by
    ext t
    simp only [mem_union,mem_Icc,mem_Ioi,mem_Iio,mem_univ,iff_true]
    grind
  have hu' := ((bounded_chart h o T).union hd).union hl
  rwa [hu,integrableOn_univ,← finite_iff h] at hu'

theorem necessary (h : C1 S) (hc : Conserved S) (ha : AWEC S o)
    (hn : NegativeCap S o) (hb : Bound S o l) : Exhaust l :=
  fun _ hi => obstruction h hc ha hn ((finite_physical h o).mp (hb.finite h hi))

end Gravity.QEI.Shell
