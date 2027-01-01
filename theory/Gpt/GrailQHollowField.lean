import Gpt.GrailQHollowCalibration

/-! Compact annular pressure in physical coordinates. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

namespace Clock
variable (K : Clock)

def bandA (t u : ℝ) := K.amp t*crest (K.rad t u)
def bandJ (t u : ℝ) := K.amp t*(edge (K.rad t u)*K.slopeR t)

lemma band_d (t u : ℝ) : HasDerivAt (K.bandA t) (K.bandJ t u) u := by
  have hd : HasDerivAt (K.rad t) (K.slopeR t) u := by
    refine ((((hasDerivAt_id' u).div_const ((clip t)^2)).const_sub 1).const_mul
      (K.y (log (clip t)))).congr_deriv ?_
    unfold slopeR
    ring
  exact ((crest_d _).comp _ hd).const_mul _

def band : Law :=
  ⟨K.bandA,K.bandJ,(K.amp_smooth.comp contDiff_fst).mul (crest_smooth.comp K.rad_smooth),
    (K.amp_smooth.comp contDiff_fst).mul
      ((edge_smooth.comp K.rad_smooth).mul (K.slopeR_smooth.comp contDiff_fst)),K.band_d⟩

lemma band_off (p : Pt) (ht : p 0 ≤ exp K.X) (i j : Fin 4) : K.band.field p i j = 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Law.entry,band,bandA,bandJ,K.off ht]

lemma band_outside (p : Pt) (ht : exp K.X ≤ p 0) (hu : (p 0)^2 ≤ Cone.sq p) (i j : Fin 4) :
    K.band.field p i j = 0 := by
  have h := K.exp_start.trans ht
  have hh : K.rad (p 0) (Cone.sq p) ≤ 1 := by
    rw [rad,clip_eq h]
    refine (mul_nonpos_of_nonneg_of_nonpos (K.y_pos _).le ?_).trans zero_le_one
    exact sub_nonpos.mpr ((one_le_div (by nlinarith : 0 < (p 0)^2)).mpr hu)
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Law.entry,band,bandA,bandJ,crest_zero hh,edge_zero hh]

end Clock

def toll (K : Clock) (x s : ℝ) :=
  K.gate x*K.l x*(crest s+2*K.y x*|edge s|)

lemma toll_bound (K : Clock) (hc : K.Control) (hx : K.X ≤ x) (s : ℝ) :
    0 ≤ toll K x s ∧ toll K x s ≤ 1 := by
  have hh := K.lp hx
  have he := K.y_pos x
  have ha := K.gate_pos x
  have hp := crest_pos s
  unfold toll
  constructor
  · positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hh (K.gate_le x))
    (by positivity : 0 ≤ crest s+2*K.y x*|edge s|)).trans ?_
  have hi := mul_le_mul (K.ly hx) (hc.slope s) (abs_nonneg _) (one_div_nonneg.mpr K.start.le)
  rw [show (1/K.X)*(K.X/64) = 1/64 by have := K.start; field_simp] at hi
  linarith only [hi,mul_le_of_le_one_right hh (crest_le s),K.tiny hx]

namespace Clock
variable (K : Clock)

lemma entryC_scaled (p : Pt) (hx : K.X ≤ x) (ht : p 0 = exp x)
    (hu : Cone.sq p ≤ (exp x)^2) :
    exp x * (|K.band.A (p 0) (Cone.sq p)|+2*Cone.sq p*|K.band.J (p 0) (Cone.sq p)|)
      ≤ toll K x (K.rad (exp x) (Cone.sq p)) := by
  have he := Real.exp_pos x
  have hl := K.lp hx
  have hy := K.y_pos x
  have ha := K.gate_pos x
  rw [ht]
  simp only [band,bandA,bandJ,K.wall_amp hx,K.wall_slope hx]
  let q := K.rad (exp x) (Cone.sq p)
  have hh : 0 ≤ K.gate x*K.l x/exp x := by positivity
  rw [abs_mul,abs_mul (K.gate x*K.l x/exp x),abs_mul,abs_div (-K.y x),
    abs_of_nonneg hh,abs_of_nonneg (crest_pos _),abs_neg,abs_of_pos hy,
    abs_of_nonneg (sq_nonneg (exp x))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ K.gate x*K.l x/exp x*(|edge q| * (K.y x/(exp x)^2))))) he.le).trans_eq ?_
  unfold toll
  dsimp only [q]
  field_simp

lemma band_scaled (hc : K.Control) (p : Pt) (hx : K.X ≤ x) (ht : p 0 = exp x) (i j : Fin 4) :
    |exp x*K.band.field p i j| ≤ toll K x (K.rad (exp x) (Cone.sq p)) := by
  have hh := (toll_bound K hc hx (K.rad (exp x) (Cone.sq p))).1
  rcases le_or_gt ((p 0)^2) (Cone.sq p) with he|he
  · rw [K.band_outside p (by rw [ht]; exact Real.exp_le_exp.mpr hx) he,mul_zero,abs_zero]
    exact hh
  rw [ht] at he
  cases i using Fin.cases with
  | zero => simpa using hh
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa using hh
    | succ j =>
      rw [Law.space,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (K.band.bound_entry p i j)
        (Real.exp_pos x).le).trans (K.entryC_scaled p hx ht he.le)

lemma band_bounded (hc : K.Control) (p : Pt) (i j : Fin 4) : |K.band.field p i j| ≤ 1 := by
  rcases le_or_gt (p 0) (exp K.X) with h|h
  · simp [K.band_off _ h]
  have hp := (Real.exp_pos _).trans h
  have ht := (Real.lt_log_iff_exp_lt hp).mpr h
  have he := (K.band_scaled hc p ht.le (Real.exp_log hp).symm i j).trans (toll_bound K hc ht.le _).2
  rw [Real.exp_log hp,abs_mul,abs_of_pos hp] at he
  exact (le_mul_of_one_le_left (abs_nonneg _)
    (by linarith only [h,K.exp_start] : 1 ≤ p 0)).trans he

lemma band_quiet (p : Pt) (he : K.rad (p 0) (Cone.sq p) ≤ 1 ∨ 33 ≤ K.rad (p 0) (Cone.sq p))
    (i j : Fin 4) : K.band.field p i j = 0 := by
  rcases he with h|h
  · cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Law.entry,band,bandA,bandJ,crest_zero h,edge_zero h]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Law.entry,band,bandA,bandJ,crest_late h,edge_late h]

end Clock

end Gravity.QEI.Shell

/-! Compact restrictions and signs, with both time orientations. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

def TimeSupport (S : Tensor) : Prop :=
  ∀ p U : Pt, Cone.sq U < (U 0)^2 →
    ∀ i j, HasCompactSupport (fun t => S (affine p U t) i j)

namespace Clock
variable (K : Clock) (b v : Vel)

lemma band_absent (hv : a2 v ≤ 1) (hx : K.X ≤ x)
    (hs : (data b v hv).sig K x ≤ 1 ∨ 33 ≤ (data b v hv).sig K x)
    (i j : Fin 4) : K.band.field (chart b v (exp x)) i j = 0 := by
  refine K.band_quiet _ ?_ i j
  rwa [chart_time,K.sig_real b v hv hx]

lemma band_compact (hv : a2 v ≤ 1) (i j : Fin 4) :
    HasCompactSupport (fun t => K.band.field (chart b v t) i j) := by
  have he : ∀ᶠ x in atTop, (data b v hv).sig K x ≤ 1 ∨ 33 ≤ (data b v hv).sig K x := by
    rcases hv.eq_or_lt with hg|hg
    · exact ((data b v hv).bound_light K (sub_eq_zero.mpr hg.symm)).mono fun _ h => .inl h
    exact ((data b v hv).leaves K (sub_pos.mpr hg)).mono fun _ h => .inr h
  obtain ⟨L,hl⟩ := eventually_atTop.1 ((eventually_ge_atTop K.X).and he)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := exp K.X) (b := exp L)) ?_
  intro t ht
  change K.band.field (chart b v t) i j ≠ 0 at ht
  refine ⟨le_of_not_gt (fun h => ht (K.band_off _ h.le i j)),le_of_not_gt ?_⟩
  intro h
  have hp := (Real.exp_pos _).trans h
  obtain ⟨hx,hs⟩ := hl _ ((Real.lt_log_iff_exp_lt hp).mpr h).le
  apply ht
  simpa only [Real.exp_log hp] using K.band_absent b v hv hx hs i j

lemma entries_band (hv : a2 v ≤ 1) : Entries K.band.field b v :=
  fun i j => ((K.band.smooth i j).continuous.comp
    (chart_cont b v)).integrable_of_hasCompactSupport (K.band_compact b v hv i j)

lemma gain_real (hv : a2 v ≤ 1) (hx : K.X ≤ x) :
    exp x * along K.band.field b v (exp x) = a2 v*(data b v hv).gainC K x := by
  rw [along,reading_chart b v _ hv,Ray.gainC,Ray.income,Ray.charge]
  simp only [band,bandA,bandJ,K.sig_real b v hv hx,K.wall_amp hx,K.wall_slope hx,
    Ray.H,Real.exp_neg]
  field_simp
  ring

lemma band_line (hv : a2 v ≤ 1) :
    line K.band.field b v = a2 v * ∫ t in Ioi K.X, (data b v hv).gainC K t := by
  have he (t : ℝ) (ht : t ∉ Ioi (exp K.X)) : along K.band.field b v t = 0 := by
    have hh : chart b v t 0 ≤ exp K.X := le_of_not_gt ht
    simp [along,reading,K.band_off _ hh]
  rw [line,← setIntegral_eq_integral_of_forall_compl_eq_zero he,← integral_comp_exp_Ioi,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => K.gain_real b v hv hx.le

lemma band_sign (hc : K.Control) (hv : a2 v < 1) : 0 ≤ line K.band.field b v := by
  rw [K.band_line b v hv.le]
  exact mul_nonneg (a2_pos v) ((data b v hv.le).all_sign K hc (sub_pos.mpr hv))

lemma band_near (hc : K.Control) (hv : a2 v < 1) (hb : a2 b ≤ 4) :
    a2 v*(1/16) ≤ line K.band.field b v := by
  rw [K.band_line b v hv.le]
  exact mul_le_mul_of_nonneg_left ((data b v hv.le).close_intercept K hc (sub_pos.mpr hv) hb) (a2_pos v)

lemma band_void (hv : a2 v = 1) (hb : a2 b ≤ 1) (t : ℝ) (i j : Fin 4) :
    K.band.field (chart b v t) i j = 0 := by
  rcases le_or_gt t (exp K.X) with h|h
  · exact K.band_off _ h i j
  have hg : (data b v hv.le).gap = 0 := sub_eq_zero.mpr hv.symm
  have hc : -1 ≤ (data b v hv.le).c := by
    have hh := (data b v hv.le).cb.trans hb
    nlinarith only [hh]
  have hp := (Real.exp_pos _).trans h
  have hx := (Real.lt_log_iff_exp_lt hp).mpr h
  simpa only [Real.exp_log hp] using K.band_absent b v hv.le hx.le
    (.inl ((data b v hv.le).small_null K hg hc hx.le)) i j

end Clock

namespace Clock
variable (K : Clock)

def cloud : Tensor := (merge K.band core).field

lemma cloud_entry (p : Pt) (i j : Fin 4) :
    K.cloud p i j = K.band.field p i j + core.field p i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [cloud,merge,Law.zero_col,Law.zero_row,Law.space,Law.entry] <;> ring

lemma cloud_smooth : Smooth K.cloud := (merge K.band core).smooth
lemma cloud_symm : Symmetric K.cloud := (merge K.band core).symmetry
lemma cloud_conserved : Conserved K.cloud := (merge K.band core).conserved

lemma cloud_bound (hc : K.Control) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Pt) (i j : Fin 4), |K.cloud p i j| ≤ C := by
  obtain ⟨M,hm,h⟩ := core_bound
  refine ⟨1+M,by positivity,?_⟩
  intro p i j
  rw [cloud_entry]
  exact (abs_add_le _ _).trans (add_le_add (K.band_bounded hc _ _ _) (h _ _ _))

variable (b v : Vel)

lemma cloud_entries (hv : a2 v ≤ 1) : Entries K.cloud b v := by
  intro i j
  simp only [cloud_entry]
  exact (K.entries_band b v hv i j).add (core_entries b v i j)

lemma compact_cloud (hv : a2 v ≤ 1) (i j : Fin 4) :
    HasCompactSupport (fun t => K.cloud (chart b v t) i j) := by
  simp only [cloud_entry]
  exact (K.band_compact b v hv i j).add (core_compact b v i j)

lemma line_cloud (hv : a2 v ≤ 1) :
    line K.cloud b v = line K.band.field b v + line core.field b v := by
  have he (t : ℝ) : along K.cloud b v t =
      along K.band.field b v t + along core.field b v t := by
    simp only [along,reading,cloud_entry,mul_add,add_mul,Finset.sum_add_distrib]
  unfold line
  simp only [he]
  exact integral_add (K.entries_band b v hv).along_int (core_entries b v).along_int

lemma light_cloud (hv : a2 v = 1) (hb : a2 b ≤ 1/16) :
    line K.cloud b v = -1/32 := by
  have he : line K.band.field b v = 0 := by
    simp [line,along,reading,K.band_void b v hv (by linarith only [hb])]
  rw [K.line_cloud b v hv.le,he,zero_add,core_light b v hv hb]

lemma time_cloud (hc : K.Control) (hv : a2 v < 1) : 0 ≤ line K.cloud b v := by
  rw [K.line_cloud b v hv.le]
  rcases le_or_gt 4 (a2 b) with h|h
  · rw [core_far b v hv.le h,add_zero]
    exact K.band_sign b v hc hv
  linarith only [K.band_near b v hc hv h.le,core_lower b v hv.le,a2_pos v]

theorem global_cloud (hc : K.Control) : GlobalTime K.cloud := by
  intro p U hu
  obtain ⟨hn,hv⟩ := time_data hu
  have he := K.cloud_entries (origin p U) (vel U) hv.le
  refine ⟨raw_components p hn he,raw_integrable p hn he,?_⟩
  rw [raw_average p K.cloud hn]
  exact mul_nonneg (abs_nonneg _) (K.time_cloud _ _ hc hv)

theorem light_compact_cloud : LightSupport K.cloud := by
  intro p U hu i j
  exact raw_support p hu.1 (K.compact_cloud _ _ (light_speed hu).le _ _)

theorem light_entries_cloud (p U : Pt) (hu : Light U) (i j : Fin 4) :
    Integrable (fun t => K.cloud (affine p U t) i j) :=
  raw_components p hu.1 (K.cloud_entries _ _ (light_speed hu).le) i j

theorem cloud_negative : Negative K.cloud := by
  intro p hp U hu
  refine ⟨raw_integrable p hu.1 (K.cloud_entries _ _ (light_speed hu).le),?_⟩
  rw [raw_average p K.cloud hu.1,
    K.light_cloud _ _ (light_speed hu) (near_origin _ hp hu)]
  ring

theorem time_compact_cloud : TimeSupport K.cloud := by
  intro p U hu i j
  obtain ⟨hn,hv⟩ := time_data hu
  exact raw_support p hn (K.compact_cloud _ _ hv.le _ _)

end Clock

#print axioms Clock.time_compact_cloud
#print axioms Clock.global_cloud
#print axioms Clock.cloud_negative

end Gravity.QEI.Shell
