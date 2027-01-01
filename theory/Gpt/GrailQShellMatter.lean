import Gpt.GrailQShellSigns
import Mathlib.MeasureTheory.Group.Integral

/-! Transforming the scalar estimate into an ordinary integral along
every line. The logarithm is only used on a positive physical half-axis. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

def along (S : Tensor) (b v : Vel) (t : ℝ) := reading S (chart b v t) (driver v)

def line (S : Tensor) (b v : Vel) := ∫ t : ℝ, along S b v t

def Entries (S : Tensor) (b v : Vel) : Prop :=
  ∀ i j, Integrable (fun t => S (chart b v t) i j)

lemma Entries.along_int {S : Tensor} {b v : Vel} (h : Entries S b v) :
    Integrable (along S b v) := by
  unfold along reading
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((h i j).const_mul _).mul_const _

lemma int_from {f : ℝ → ℝ} (h : ∀ t, t ≤ x → f t = 0)
    (hi : IntegrableOn f (Ioi x)) : Integrable f := by
  have he : (Ioi x).indicator f = f := by
    funext t
    by_cases ht : x < t
    · exact indicator_of_mem ht f
    exact (indicator_of_notMem ht f).trans (h t (not_lt.mp ht)).symm
  exact he ▸ hi.integrable_indicator measurableSet_Ioi

namespace Clock
variable (K : Clock) (b v : Vel)

lemma sig_real (hv : a2 v ≤ 1) (hx : K.X ≤ x) :
    K.rad (exp x) (Cone.sq (chart b v (exp x))) = (data b v hv).sig K x := by
  rw [K.wall_rad hx,normalized b v hv]
  rfl

lemma entries_tail (hv : a2 v ≤ 1) : Entries K.tail.field b v := by
  intro i j
  refine int_from (fun t ht => K.off_field (chart b v t) ht i j)
    ((integrableOn_comp_exp_Ioi _ K.X).mp ?_)
  have hc : Continuous (fun x => exp x • K.tail.field (chart b v (exp x)) i j) :=
    Real.continuous_exp.smul ((K.tail.smooth i j).continuous.comp
      ((chart_cont b v).comp Real.continuous_exp))
  refine ((data b v hv).budget_int K K.X).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,smul_eq_mul,← K.sig_real b v hv hx.le]
  exact K.field_scaled (chart b v (exp x)) hx.le rfl i j

lemma read_real (hv : a2 v ≤ 1) (hx : K.X ≤ x) :
    exp x * along K.tail.field b v (exp x) = a2 v*(data b v hv).read K x := by
  rw [along,reading_chart b v _ hv,(data b v hv).read_def K]
  simp only [tail,tailA,tailJ,K.sig_real b v hv hx,K.wall_amp hx,K.wall_slope hx,
    Ray.H,Real.exp_neg]
  field_simp
  ring

lemma tail_line (hv : a2 v ≤ 1) :
    line K.tail.field b v = a2 v * ∫ t in Ioi K.X, (data b v hv).read K t := by
  have he (t : ℝ) (ht : t ∉ Ioi (exp K.X)) : along K.tail.field b v t = 0 := by
    have hh : chart b v t 0 ≤ exp K.X := le_of_not_gt ht
    simp [along,reading,K.off_field _ hh]
  rw [line,← setIntegral_eq_integral_of_forall_compl_eq_zero he,← integral_comp_exp_Ioi,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => K.read_real b v hv hx.le

lemma time_sign (hv : a2 v < 1) : 0 ≤ line K.tail.field b v := by
  rw [K.tail_line b v hv.le]
  exact mul_nonneg (a2_pos v) ((data b v hv.le).timelike K (sub_pos.mpr hv))

lemma time_near (hv : a2 v < 1) (hb : a2 b ≤ 4) :
    a2 v*(1/16) ≤ line K.tail.field b v := by
  rw [K.tail_line b v hv.le]
  exact mul_le_mul_of_nonneg_left ((data b v hv.le).near K (sub_pos.mpr hv) hb) (a2_pos v)

lemma absent (hv : a2 v ≤ 1) (hx : K.X ≤ x) (hs : (data b v hv).sig K x ≤ 1)
    (i j : Fin 4) : K.tail.field (chart b v (exp x)) i j = 0 := by
  have ht := K.field_scaled (chart b v (exp x)) hx rfl i j
  rw [K.sig_real b v hv hx] at ht
  simp only [budget,pulse_zero hs,slopeP_zero hs,abs_zero,mul_zero,add_zero] at ht
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp ht)).resolve_left (Real.exp_pos _).ne'

lemma light_near (hv : a2 v = 1) (hb : a2 b ≤ 1) (t : ℝ) (i j : Fin 4) :
    K.tail.field (chart b v t) i j = 0 := by
  rcases le_or_gt t (exp K.X) with h|h
  · exact K.off_field _ h i j
  have hg : (data b v hv.le).gap = 0 := sub_eq_zero.mpr hv.symm
  have hc : -1 ≤ (data b v hv.le).c := by
    have hh := (data b v hv.le).cb.trans hb
    nlinarith only [hh]
  have hp := (Real.exp_pos _).trans h
  have hx := (Real.lt_log_iff_exp_lt hp).mpr h
  simpa only [Real.exp_log hp] using K.absent b v hv.le hx.le
    ((data b v hv.le).small_null K hg hc hx.le) i j

lemma light_compact (hv : a2 v = 1) (i j : Fin 4) :
    HasCompactSupport (fun t => K.tail.field (chart b v t) i j) := by
  obtain ⟨L,hl⟩ := eventually_atTop.1 ((eventually_ge_atTop K.X).and
    ((data b v hv.le).bound_light K (show (data b v hv.le).gap = 0 from
      sub_eq_zero.mpr hv.symm)))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := exp K.X) (b := exp L)) ?_
  intro t ht
  change K.tail.field (chart b v t) i j ≠ 0 at ht
  refine ⟨le_of_not_gt (fun h => ht (K.off_field _ h.le i j)),le_of_not_gt ?_⟩
  intro h
  have hp := (Real.exp_pos _).trans h
  obtain ⟨hx,hs⟩ := hl _ ((Real.lt_log_iff_exp_lt hp).mpr h).le
  apply ht
  simpa only [Real.exp_log hp] using K.absent b v hv.le hx hs i j

end Clock

end Gravity.QEI.Shell

/-! A negative compact core. Its spatial derivative term has the
favorable sign on all affine timelike lines. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
open Real.smoothTransition

def kick (t : ℝ) := 4*Flux.slope (4*t+1/2)
def ramp (u : ℝ) := θ (2-4*u)
def prime (u : ℝ) := -4*Flux.slope (2-4*u)

@[fun_prop] lemma smooth_slope : ContDiff ℝ ∞ Flux.slope :=
  (contDiff_infty_iff_deriv.mp (show ContDiff ℝ ∞ θ from Real.smoothTransition.contDiff)).2

@[fun_prop] lemma kick_smooth : ContDiff ℝ ∞ kick := by unfold kick; fun_prop
@[fun_prop] lemma ramp_smooth : ContDiff ℝ ∞ ramp :=
  (show ContDiff ℝ ∞ θ from Real.smoothTransition.contDiff).comp
    (show ContDiff ℝ ∞ (fun t : ℝ => 2-4*t) by fun_prop)
@[fun_prop] lemma prime_smooth : ContDiff ℝ ∞ prime := by unfold prime; fun_prop

lemma kick_pos (t : ℝ) : 0 ≤ kick t := mul_nonneg (by norm_num) (slope_pos _)
lemma prime_nonpos (u : ℝ) : prime u ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by norm_num) (slope_pos _)

lemma kick_off (ht : 1/4 ≤ |t|) : kick t = 0 := by
  rw [kick]
  rcases le_abs.mp ht with h|h
  · rw [slope_right (by linarith : 1 ≤ 4*t+1/2),mul_zero]
  rw [slope_left (by linarith : 4*t+1/2 ≤ 0),mul_zero]

lemma compact_kick {f : ℝ → ℝ} (h : ∀ t, kick t = 0 → f t = 0) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1/4:ℝ)) (b := 1/4)) ?_
  intro t ht
  exact abs_le.mp (le_of_not_gt (fun he => ht (h _ (kick_off he.le))))

lemma kick_int : Integrable kick :=
  kick_smooth.continuous.integrable_of_hasCompactSupport (compact_kick fun _ => id)

lemma kick_val : ∫ t : ℝ, kick t = 1 := by
  let f := fun t : ℝ => θ (4*t+1/2)
  have he (t : ℝ) : HasDerivAt f (kick t) t := by
    refine ((θ_diff _).hasDerivAt.comp t
      (((hasDerivAt_id' t).const_mul 4).add_const (1/2))).congr_deriv ?_
    unfold kick Flux.slope
    ring
  have hb : Tendsto f atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-1:ℝ)] with x hx
    exact (zero_of_nonpos (by linarith : 4*x+1/2 ≤ 0)).symm
  have hh : Tendsto f atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact (one_of_one_le (by linarith : 1 ≤ 4*x+1/2)).symm
  rw [integral_of_hasDerivAt_of_tendsto he kick_int hb hh,sub_zero]

lemma ramp_d (u : ℝ) : HasDerivAt ramp (prime u) u := by
  refine ((θ_diff _).hasDerivAt.comp u
    (((hasDerivAt_id' u).const_mul 4).const_sub 2)).congr_deriv ?_
  unfold prime Flux.slope
  ring

lemma ramp_in (hu : u ≤ 1/4) : ramp u = 1 ∧ prime u = 0 := by
  have he : 1 ≤ 2-4*u := by linarith
  exact ⟨one_of_one_le he,by rw [prime,slope_right he,mul_zero]⟩

lemma ramp_out (hu : 1 ≤ u) : ramp u = 0 ∧ prime u = 0 := by
  have he : 2-4*u ≤ 0 := by linarith
  exact ⟨zero_of_nonpos he,by rw [prime,slope_left he,mul_zero]⟩

def core : Law :=
  ⟨fun t u => (-1/32)*kick t*ramp u,
    fun t u => (-1/32)*kick t*prime u,
    by fun_prop,by fun_prop,fun _ u => (ramp_d u).const_mul _⟩

lemma core_out (p : Pt) (hu : 1 ≤ Cone.sq p) (i j : Fin 4) :
    core.field p i j = 0 := by
  obtain ⟨he,hf⟩ := ramp_out hu
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Law.entry,core,he,hf]

lemma core_off (p : Pt) (ht : kick (p 0) = 0) (i j : Fin 4) : core.field p i j = 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Law.entry,core,ht]

lemma core_compact (b v : Vel) (i j : Fin 4) :
    HasCompactSupport (fun t => core.field (chart b v t) i j) :=
  compact_kick fun t ht => core_off (chart b v t) ht i j

end Gravity.QEI.Shell

/-! No adjustment of the core to the line, speed or clock. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
variable (b v : Vel)

lemma core_entries : Entries core.field b v :=
  fun i j => ((core.smooth i j).continuous.comp
    (chart_cont b v)).integrable_of_hasCompactSupport (core_compact _ _ _ _)

lemma kick_near (ht : kick t ≠ 0) : t^2 ≤ 1/16 := by
  have he : |t| < 1/4 := lt_of_not_ge (fun h => ht (kick_off h))
  nlinarith only [sq_abs t,abs_nonneg t,he]

lemma chart_upper (t : ℝ) :
    Cone.sq (chart b v t) ≤ 2*a2 b+2*t^2*a2 v := by
  simp only [Cone.sq,chart_space,a2,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (b i-t*v i)]

lemma chart_lower (t : ℝ) :
    a2 b ≤ 2*Cone.sq (chart b v t)+2*t^2*a2 v := by
  simp only [Cone.sq,chart_space,a2,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (b i+2*t*v i)]

lemma core_lower (hv : a2 v ≤ 1) :
    -(1/32)*a2 v ≤ line core.field b v := by
  calc
    _ = ∫ t, (-(1/32)*a2 v)*kick t := by rw [integral_const_mul,kick_val,mul_one]
    _ ≤ _ := by
      refine integral_mono (kick_int.const_mul _) (core_entries b v).along_int ?_
      intro t
      rw [along,reading_chart b v core hv]
      simp only [core]
      let u := Cone.sq (chart b v t)
      have hr : ramp u ≤ 1 := Real.smoothTransition.le_one _
      have hp := prime_nonpos u
      rw [show -(1/32)*a2 v*kick t = a2 v*(-1/32*kick t) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (a2_pos v)
      have ha := kick_pos t
      have hh := (data b v hv).hp
      exact le_add_of_le_of_nonneg
        (by linarith only [mul_le_of_le_one_left ha hr])
        (mul_nonneg hh (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ha) hp))

lemma core_far (hv : a2 v ≤ 1) (hb : 4 ≤ a2 b) :
    line core.field b v = 0 := by
  have he (t : ℝ) (i j : Fin 4) : core.field (chart b v t) i j = 0 := by
    by_cases h : kick t = 0
    · exact core_off (chart b v t) h i j
    apply core_out
    linarith only [hb,chart_lower b v t,
      mul_le_of_le_one_right (sq_nonneg t) hv,kick_near h]
  simp [line,along,reading,he]

lemma core_light (hv : a2 v = 1) (hb : a2 b ≤ 1/16) :
    line core.field b v = -1/32 := by
  have he (t : ℝ) : along core.field b v t = (-1/32)*kick t := by
    by_cases h : kick t = 0
    · have hh : kick (chart b v t 0) = 0 := h
      simp only [along,reading,core_off _ hh,h,mul_zero,zero_mul,Finset.sum_const_zero]
    have hu : Cone.sq (chart b v t) ≤ 1/4 := by
      have hh := chart_upper b v t
      rw [hv] at hh
      linarith only [hh,hb,kick_near h]
    obtain ⟨hl,hr⟩ := ramp_in hu
    rw [along,reading_chart b v core hv.le]
    simp [core,hv,hl,hr]
  rw [line,show along core.field b v = _ from funext he,integral_const_mul,kick_val,mul_one]

lemma core_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Pt) (i j : Fin 4), |core.field p i j| ≤ C := by
  obtain ⟨M,hm,h⟩ := slope_cap
  have hp := zero_le_one.trans hm
  refine ⟨M+M^2,by positivity,?_⟩
  intro p i j
  rcases le_or_gt 1 (Cone.sq p) with he|he
  · rw [core_out _ he,abs_zero]
    positivity
  have hh : 0 ≤ Cone.sq p := a2_pos (Law.loc p)
  have hk : |kick (p 0)| ≤ 4*M := by
    rw [abs_of_nonneg (kick_pos _)]
    exact mul_le_mul_of_nonneg_left (h _) (by norm_num)
  have hr : |ramp (Cone.sq p)| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ ramp _ from Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hn : |prime (Cone.sq p)| ≤ 4*M := by
    rw [abs_of_nonpos (prime_nonpos _),prime]
    linarith only [h (2-4*Cone.sq p)]
  have he' : |core.A (p 0) (Cone.sq p)|+2*Cone.sq p*|core.J (p 0) (Cone.sq p)| ≤ M+M^2 := by
    simp only [core,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos (by norm_num : (0:ℝ) < 32)]
    have hu := mul_le_mul hk hr (abs_nonneg _) (by positivity)
    have hv := mul_le_mul hk hn (abs_nonneg _) (by positivity)
    have hw := mul_le_of_le_one_left
      (mul_nonneg (abs_nonneg (kick (p 0))) (abs_nonneg (prime (Cone.sq p)))) he.le
    linarith only [hu,hv,hw,hp]
  cases i using Fin.cases with
  | zero => rw [Law.zero_row,abs_zero]; positivity
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [Law.zero_col,abs_zero]; positivity
    | succ j => exact (core.bound_entry p i j).trans he'

end Gravity.QEI.Shell

/-! A single smooth conserved stress tensor for all lines. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

def merge (F G : Law) : Law :=
  ⟨fun t u => F.A t u+G.A t u, fun t u => F.J t u+G.J t u,
    F.sa.add G.sa,F.sj.add G.sj,fun t u => (F.d t u).add (G.d t u)⟩

namespace Clock
variable (K : Clock)

def matter : Tensor := (merge K.tail core).field

lemma value (p : Pt) (i j : Fin 4) :
    K.matter p i j = K.tail.field p i j + core.field p i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [matter,merge,Law.zero_col,Law.zero_row,Law.space,Law.entry] <;> ring

lemma matter_smooth : Smooth K.matter := (merge K.tail core).smooth
lemma matter_symm : Symmetric K.matter := (merge K.tail core).symmetry
lemma matter_conserved : Conserved K.matter := (merge K.tail core).conserved

lemma matter_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Pt) (i j : Fin 4), |K.matter p i j| ≤ C := by
  obtain ⟨M,hm,h⟩ := core_bound
  refine ⟨1+M,by positivity,?_⟩
  intro p i j
  rw [value]
  exact (abs_add_le _ _).trans (add_le_add (K.tail_bounded _ _ _) (h _ _ _))

variable (b v : Vel)

lemma entries (hv : a2 v ≤ 1) : Entries K.matter b v := by
  intro i j
  simp only [value]
  exact (K.entries_tail b v hv i j).add (core_entries b v i j)

lemma compact_light (hv : a2 v = 1) (i j : Fin 4) :
    HasCompactSupport (fun t => K.matter (chart b v t) i j) := by
  simp only [value]
  exact (K.light_compact b v hv i j).add (core_compact b v i j)

lemma line_value (hv : a2 v ≤ 1) :
    line K.matter b v = line K.tail.field b v + line core.field b v := by
  have he (t : ℝ) : along K.matter b v t =
      along K.tail.field b v t + along core.field b v t := by
    simp only [along,reading,value,mul_add,add_mul,Finset.sum_add_distrib]
  unfold line
  simp only [he]
  exact integral_add (K.entries_tail b v hv).along_int (core_entries b v).along_int

lemma light_value (hv : a2 v = 1) (hb : a2 b ≤ 1/16) :
    line K.matter b v = -1/32 := by
  have he : line K.tail.field b v = 0 := by
    simp [line,along,reading,K.light_near b v hv (by linarith only [hb])]
  rw [K.line_value b v hv.le,he,zero_add,core_light b v hv hb]

lemma time_value (hv : a2 v < 1) : 0 ≤ line K.matter b v := by
  rw [K.line_value b v hv.le]
  rcases le_or_gt 4 (a2 b) with h|h
  · rw [core_far b v hv.le h,add_zero]
    exact K.time_sign b v hv
  linarith only [K.time_near b v hv h.le,core_lower b v hv.le,a2_pos v]

end Clock

end Gravity.QEI.Shell

/-! Any affine normalization, time orientation and initial event. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
open Law

def vel (U : Pt) : Vel := (U 0)⁻¹ • loc U
def origin (p U : Pt) : Vel := loc p - p 0 • vel U

variable {S : Tensor} (p : Pt) {U : Pt}

lemma components (hu : U 0 ≠ 0) (i : Fin 4) : U i = U 0*driver (vel U) i := by
  cases i using Fin.cases with
  | zero => rw [driver_time,mul_one]
  | succ i =>
    simp [vel,loc,mul_inv_cancel_left₀ hu]

lemma speed (U : Pt) : a2 (vel U) = Cone.sq U/(U 0)^2 := by
  rw [vel,a2_smul]
  change ((U 0)⁻¹)^2*Cone.sq U = _
  rw [inv_pow,mul_comm,div_eq_mul_inv]

lemma basepoint (t : ℝ) : chart (origin p U) (vel U) t =
    Fin.cases t (loc p+(t-p 0) • vel U) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp [origin]
    ring

lemma through (hu : U 0 ≠ 0) (t : ℝ) :
    affine p U t = chart (origin p U) (vel U) (p 0+U 0*t) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [affine,mul_comm]
  | succ i =>
    simp only [affine,chart_space,origin,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,loc]
    have he := components hu i.succ
    rw [driver_space] at he
    linear_combination t*he

lemma raw_read (hu : U 0 ≠ 0) (t : ℝ) :
    reading S (affine p U t) U = (U 0)^2*along S (origin p U) (vel U) (p 0+U 0*t) := by
  rw [through p hu t]
  unfold along reading
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  nth_rw 1 [components hu i]
  rw [components hu j]
  ring

lemma raw_components (hu : U 0 ≠ 0) (h : Entries S (origin p U) (vel U)) (i j : Fin 4) :
    Integrable (fun t => S (affine p U t) i j) := by
  simp only [through p hu]
  exact ((h i j).comp_add_left (p 0)).comp_mul_left' hu

lemma raw_average (S : Tensor) (hu : U 0 ≠ 0) :
    (∫ t, reading S (affine p U t) U) = |U 0| * line S (origin p U) (vel U) := by
  simp only [raw_read p hu]
  let g := along S (origin p U) (vel U)
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun x => g (p 0+x)) (U 0),integral_add_left_eq_self g (p 0),
    abs_inv,smul_eq_mul,← mul_assoc,← sq_abs (U 0)]
  rw [pow_two, mul_inv_cancel_right₀ (abs_ne_zero.mpr hu)]
  rfl

lemma raw_integrable (hu : U 0 ≠ 0) (h : Entries S (origin p U) (vel U)) :
    Integrable (fun t => reading S (affine p U t) U) := by
  simp only [raw_read p hu]
  exact ((h.along_int.comp_add_left (p 0)).comp_mul_left' hu).const_mul _

lemma raw_support (hu : U 0 ≠ 0) {i j : Fin 4}
    (h : HasCompactSupport (fun t => S (chart (origin p U) (vel U) t) i j)) :
    HasCompactSupport (fun t => S (affine p U t) i j) := by
  simp only [through p hu]
  exact h.comp_homeomorph ((Homeomorph.mulLeft₀ _ hu).trans (Homeomorph.addLeft _))

def patch : Set Pt := {p | 2*Cone.sq p+2*(p 0)^2 < 1/16}

lemma patch_open : IsOpen patch := by
  refine isOpen_lt ?_ continuous_const
  unfold Cone.sq
  fun_prop

lemma patch_zero : (0 : Pt) ∈ patch := by norm_num [patch,Cone.sq]

lemma light_speed (hu : Light U) : a2 (vel U) = 1 := by
  rw [speed,hu.2,div_self (pow_ne_zero _ hu.1)]

lemma near_origin (hp : p ∈ patch) (hu : Light U) :
    a2 (origin p U) ≤ 1/16 := by
  have he := chart_upper (loc p) (vel U) (-(p 0))
  rw [light_speed hu,neg_sq,mul_one] at he
  refine le_trans ?_ (he.trans (le_of_lt hp))
  have hh : origin p U = loc p + (-(p 0)) • vel U := by rw [origin,neg_smul,sub_eq_add_neg]
  rw [hh]
  exact le_rfl

lemma time_data (hu : Cone.sq U < (U 0)^2) : U 0 ≠ 0 ∧ a2 (vel U) < 1 := by
  have hh : 0 < (U 0)^2 := (a2_pos (loc U)).trans_lt hu
  exact ⟨fun h => by simp [h] at hh,by rw [speed]; exact (div_lt_one hh).mpr hu⟩

def GlobalTime (S : Tensor) : Prop :=
  ∀ p U : Pt, Cone.sq U < (U 0)^2 →
    (∀ i j, Integrable (fun t => S (affine p U t) i j)) ∧
    Integrable (fun t => reading S (affine p U t) U) ∧
    0 ≤ ∫ t, reading S (affine p U t) U

def LightSupport (S : Tensor) : Prop :=
  ∀ p U : Pt, Light U → ∀ i j, HasCompactSupport (fun t => S (affine p U t) i j)

def Negative (S : Tensor) : Prop :=
  ∀ p ∈ patch, ∀ U : Pt, Light U →
    Integrable (fun t => reading S (affine p U t) U) ∧
      (∫ t, reading S (affine p U t) U) = -|U 0|/32

namespace Clock
variable (K : Clock)

theorem global_time : GlobalTime K.matter := by
  intro p U hu
  obtain ⟨hn,hv⟩ := time_data hu
  have he := K.entries (origin p U) (vel U) hv.le
  refine ⟨raw_components p hn he,raw_integrable p hn he,?_⟩
  rw [raw_average p K.matter hn]
  exact mul_nonneg (abs_nonneg _) (K.time_value _ _ hv)

theorem light_support : LightSupport K.matter := by
  intro p U hu i j
  exact raw_support p hu.1 (K.compact_light _ _ (light_speed hu) _ _)

theorem light_entries (p U : Pt) (hu : Light U) (i j : Fin 4) :
    Integrable (fun t => K.matter (affine p U t) i j) :=
  raw_components p hu.1 (K.entries _ _ (light_speed hu).le) i j

theorem negative : Negative K.matter := by
  intro p hp U hu
  refine ⟨raw_integrable p hu.1 (K.entries _ _ (light_speed hu).le),?_⟩
  rw [raw_average p K.matter hu.1,
    K.light_value _ _ (light_speed hu) (near_origin _ hp hu)]
  ring

end Clock

#print axioms Clock.global_time
#print axioms Clock.light_support
#print axioms Clock.negative

end Gravity.QEI.Shell
