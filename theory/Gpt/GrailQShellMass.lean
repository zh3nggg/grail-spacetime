import Gpt.GrailQShellMatter
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The area scale of a moving shell. The trace gives a lower
bound through a boundary pressure. The upper bound follows from a
smooth majorant of the total variation of the radial profile. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
open Real.smoothTransition

def primitive (s : ℝ) := 2*θ (s-1)-pulse s
def variation (s : ℝ) := 2*Flux.slope (s-1)-slopeP s

lemma primitive_d (s : ℝ) : HasDerivAt primitive (variation s) s := by
  have hd : HasDerivAt (fun t => θ (t-1)) (Flux.slope (s-1)) s := by
    simpa only [mul_one] using! (θ_diff _).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const 1)
  exact (hd.const_mul 2).sub (pulse_d s)

lemma variation_dominates (s : ℝ) : |slopeP s| ≤ variation s := by
  have he := rise_le s
  unfold variation
  exact abs_le.mpr ⟨by linarith only [slope_pos (s-1)],by linarith only [he]⟩

namespace ShellArea

def phase (y u : ℝ) := y*(1-u)
def high (y u : ℝ) := pulse (phase y u)+2*y*|slopeP (phase y u)|
def tr (y u : ℝ) := 3*pulse (phase y u)-2*u*y*slopeP (phase y u)
def upper (y r : ℝ) := r^3/3-primitive (phase y (r^2))
def lower (y r : ℝ) := r^3*pulse (phase y (r^2))

variable {y : ℝ}

@[fun_prop] lemma phase_cont (y : ℝ) : Continuous (phase y) := by unfold phase; fun_prop
@[fun_prop] lemma high_cont (y : ℝ) : Continuous (high y) := by unfold high; fun_prop
@[fun_prop] lemma tr_cont (y : ℝ) : Continuous (tr y) := by unfold tr; fun_prop
@[fun_prop] lemma variation_cont : Continuous variation := by
  have hc : Continuous Flux.slope := Flux.slope_cont
  unfold variation
  fun_prop

lemma high_off (hy : 0 ≤ y) (hu : 1 ≤ u) : high y u = 0 ∧ tr y u = 0 := by
  have hs : phase y u ≤ 1 := (mul_nonpos_of_nonneg_of_nonpos
    hy (sub_nonpos.mpr hu)).trans zero_le_one
  simp [high,tr,pulse_zero hs,slopeP_zero hs]

lemma phase_d (y r : ℝ) :
    HasDerivAt (fun t => phase y (t^2)) (-(2*r*y)) r := by
  refine ((((hasDerivAt_id' r).pow 2).const_sub 1).const_mul y).congr_deriv ?_
  ring

lemma lower_d (y r : ℝ) :
    HasDerivAt (lower y) (r^2*tr y (r^2)) r := by
  refine (((hasDerivAt_id' r).pow 3).mul ((pulse_d _).comp r (phase_d y r))).congr_deriv ?_
  simp only [Function.comp_apply,Pi.pow_apply,tr,Nat.cast_ofNat]
  ring

lemma upper_d (y r : ℝ) :
    HasDerivAt (upper y) (r^2+2*r*y*variation (phase y (r^2))) r := by
  refine ((((hasDerivAt_id' r).pow 3).div_const 3).sub
    ((primitive_d _).comp r (phase_d y r))).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

lemma integral_high (hy : 0 ≤ y) : (∫ r in (0:ℝ)..1, r^2*high y (r^2)) ≤ 3 := by
  let f (r : ℝ) := r^2+2*r*y*variation (phase y (r^2))
  have hf : Continuous f := by unfold f; fun_prop
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : r^2*high y (r^2) ≤ f r := by
    have hh := hr.1
    have ht : r^2 ≤ r := by nlinarith only [hr.1,hr.2]
    unfold high f
    rw [mul_add]
    refine add_le_add (mul_le_of_le_one_right (sq_nonneg _) (pulse_le _)) ?_
    have hn := mul_le_mul ht (variation_dominates (phase y (r^2))) (abs_nonneg _) hh
    linarith only [mul_le_mul_of_nonneg_left hn hy]
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun r : ℝ => r^2*high y (r^2)) by fun_prop).intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) he).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := upper y) (fun r _ => upper_d y r) (hf.intervalIntegrable _ _)]
  have hh : primitive 0 = 0 := by
    rw [primitive,θ,zero_of_nonpos (by norm_num : (0:ℝ)-1 ≤ 0),pulse_zero zero_le_one]
    norm_num
  have hu : primitive y ≤ 2 := by
    unfold primitive
    linarith only [pulse_pos y,show θ (y-1) ≤ 1 from le_one _]
  simp only [upper,phase,one_pow,sub_self,mul_zero,hh,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0),sub_zero,mul_one]
  linarith only [hu]

lemma hit (hy : 4 ≤ y) : ∃ r ∈ Icc (1/2:ℝ) 1, phase y (r^2) = 2 := by
  have he : Continuous (fun r : ℝ => phase y (r^2)) := by fun_prop
  have hh : 2 ∈ Icc (phase y (1^2)) (phase y ((1/2)^2)) := by
    unfold phase
    constructor <;> linarith only [hy]
  exact intermediate_value_Icc' (by norm_num : (1/2:ℝ) ≤ 1) he.continuousOn hh

lemma integral_low (hy : 4 ≤ y) : 1/16 ≤ ∫ r in (0:ℝ)..1, r^2 * |tr y (r^2)| := by
  obtain ⟨r,hr,he⟩ := hit hy
  have hp : 0 ≤ r := by linarith only [hr.1]
  have hl : Continuous (fun r : ℝ => r^2*tr y (r^2)) := by fun_prop
  have hh : Continuous (fun r : ℝ => r^2 * |tr y (r^2)|) := by fun_prop
  calc
    _ ≤ lower y r-lower y 0 := by
      rw [lower,he,pulse_late le_rfl,lower,zero_pow (by decide : (3:ℕ) ≠ 0),zero_mul]
      linarith only [pow_le_pow_left₀ (by norm_num) hr.1 3]
    _ = ∫ t in (0:ℝ)..r, t^2*tr y (t^2) := (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := lower y) (fun t _ => lower_d y t) (hl.intervalIntegrable _ _)).symm
    _ ≤ ∫ t in (0:ℝ)..r, t^2 * |tr y (t^2)| := intervalIntegral.integral_mono_on hp
      (hl.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
      (fun t _ => mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hp hr.2
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (hh.intervalIntegrable _ _)

end ShellArea

end Gravity.QEI.Shell

/-! Polar disintegration of the physical three-dimensional volume,
including the exact change from product coordinates. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
namespace ShellArea
open Metric

abbrev E := EuclideanSpace ℝ (Fin 3)
def surf : ℝ := 3 * volume.real (ball (0 : E) 1)

lemma surf_pos : 0 < surf := by
  apply mul_pos (by norm_num : (0:ℝ) < 3)
  exact ENNReal.toReal_pos (measure_ball_pos volume (0:E) (by norm_num : (0:ℝ) < 1)).ne'
    measure_ball_lt_top.ne

lemma polar (f : ℝ → ℝ) (hz : ∀ u, 1 ≤ u → f u = 0) :
    (∫ v : Vel, f (a2 v)) = surf*(∫ r in (0:ℝ)..1, r^2*f (r^2)) := by
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 Vel).symm.measurableEmbedding (fun v => f (a2 v))
  have hi : (∫ v : E, f (‖v‖^2)) = ∫ v : Vel, f (a2 v) := by
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards with v
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hu : (∫ r in Ioi (0:ℝ), r^2*f (r^2)) = ∫ r in (0:ℝ)..1, r^2*f (r^2) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases h : 0 < r
    · by_cases hh : r ≤ 1
      · simp [indicator,h,hh]
      have ht : 1 ≤ r^2 := by nlinarith
      simp [indicator,h,hh,hz _ ht]
    simp [indicator,h]
  rw [← hi,integral_fun_norm_addHaar (volume : Measure E) (fun r : ℝ => f (r^2))]
  simp only [E,finrank_euclideanSpace, Fintype.card_fin,show (3:ℕ)-1=2 from rfl,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,hu,surf,mul_assoc]

lemma radial_int (f : ℝ → ℝ) (hf : Continuous f) (hz : ∀ u, 1 ≤ u → f u = 0) :
    Integrable (fun v : Vel => f (a2 v)) := by
  refine (hf.comp a2_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact unit_ball ?_)
  exact fun v hv => le_of_not_gt fun h => hv (hz _ h.le)

lemma high_shift (hy : 0 ≤ s) :
    Integrable (fun v => high s (a2 v)) ∧ (∫ v : Vel, high s (a2 v)) ≤ surf*3 := by
  have hh (u : ℝ) (h : 1 ≤ u) := (high_off hy h).1
  refine ⟨radial_int _ (high_cont _) hh,?_⟩
  rw [polar _ hh]
  exact mul_le_mul_of_nonneg_left (integral_high hy) surf_pos.le

lemma tr_shift (hy : 4 ≤ s) :
    Integrable (fun v => |tr s (a2 v)|) ∧ surf*(1/16) ≤ ∫ v : Vel, |tr s (a2 v)| := by
  have hh (u : ℝ) (h : 1 ≤ u) : |tr s u| = 0 :=
    by rw [(high_off (by linarith : 0 ≤ s) h).2,abs_zero]
  refine ⟨radial_int (fun u => |tr s u|) (tr_cont _).abs hh,?_⟩
  rw [polar (fun u => |tr s u|) hh]
  exact mul_le_mul_of_nonneg_left (integral_low hy) surf_pos.le

end ShellArea

end Gravity.QEI.Shell

/-! Pointwise comparison by entrywise absolute mass from above, and
by the absolute trace from below. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
open ShellArea

lemma partial_trace (F : Law) (p : Pt) :
    (∑ i : Fin 3, F.field p i.succ i.succ) =
      3*F.A (p 0) (Cone.sq p)+2*Cone.sq p*F.J (p 0) (Cone.sq p) := by
  simp [Fin.sum_univ_succ,Law.entry,Cone.sq]
  ring

lemma trace_bound (S : Tensor) (p : Pt) :
    |∑ i : Fin 3, S p i.succ i.succ| ≤ ∑ i, ∑ j, |S p i j| := by
  rw [Fin.sum_univ_succ (n := 3) (f := fun i => ∑ j, |S p i j|)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
    (f := fun j => |S p i.succ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

lemma cap_sum {f : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, f i j ≤ a) :
    (∑ i, ∑ j, f i j) ≤ 16*a := by
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun j _ => h i j)
  exact he.trans_eq (by simp; ring)

lemma ray_time (t : ℝ) (v : Vel) : ray 0 (t,v) 0 = t := by simp [ray,affine]
lemma ray_square (t : ℝ) (v : Vel) : Cone.sq (ray 0 (t,v)) = t^2*a2 v := by
  simp [Cone.sq,ray,affine,a2,mul_pow,Finset.mul_sum]

lemma mask_value (S : Tensor) (t : ℝ) (v : Vel) (hv : a2 v < 1) :
    mask S 0 (t,v) = ∑ i, ∑ j, |S (ray 0 (t,v)) i j| :=
  Set.indicator_of_mem (show (t,v) ∈ inside from hv) (gross S 0)

namespace Clock
variable (K : Clock)

lemma late_entry (p : Pt) (hp : exp K.X ≤ p 0) (i j : Fin 4) :
    K.matter p i j = K.tail.field p i j := by
  have ht : 1/4 ≤ |p 0| := by linarith only [hp,K.exp_start,le_abs_self (p 0)]
  rw [K.value,core_off p (kick_off ht),add_zero]

lemma read_phase (v : Vel) (hx : K.X ≤ x) :
    K.rad (exp x) (Cone.sq (ray 0 (exp x,v))) = phase (K.y x) (a2 v) := by
  rw [K.wall_rad hx,ray_square,mul_div_cancel_left₀ _ (pow_ne_zero _ (Real.exp_pos _).ne')]
  rfl

lemma summed (hx : K.X+1 ≤ x) (v : Vel) :
    exp x*mask K.matter 0 (exp x,v) ≤ 16*K.l x*high (K.y x) (a2 v) := by
  have h : K.X ≤ x := by linarith
  rcases le_or_gt 1 (a2 v) with hv|hv
  · rw [mask,Set.indicator_of_notMem
      (show (exp x,v) ∉ inside from not_lt.mpr hv), (high_off (K.y_pos x).le hv).1]
    simp
  rw [mask_value _ _ _ hv,Finset.mul_sum,mul_assoc]
  simp only [Finset.mul_sum]
  refine cap_sum (fun i j => ?_)
  rw [K.late_entry _ (by rw [ray_time]; exact Real.exp_le_exp.mpr h)]
  have he := K.field_scaled _ h (ray_time _ v) i j
  rw [K.read_phase _ h,abs_mul,abs_of_pos (Real.exp_pos _),budget,K.gate_one hx,one_mul] at he
  exact he

lemma trace_value (hx : K.X+1 ≤ x) (v : Vel) :
    exp x*(∑ i : Fin 3, K.matter (ray 0 (exp x,v)) i.succ i.succ) =
      K.l x*tr (K.y x) (a2 v) := by
  have h : K.X ≤ x := by linarith
  have ht : exp K.X ≤ ray 0 (exp x,v) 0 :=
    (Real.exp_le_exp.mpr h).trans_eq (ray_time _ _).symm
  simp only [K.late_entry _ ht]
  rw [partial_trace,ray_time]
  simp only [tail,tailA,tailJ,K.read_phase v h,K.wall_amp h,K.wall_slope h,K.gate_one hx,tr]
  rw [ray_square]
  field_simp
  ring

lemma beneath (hx : K.X+1 ≤ x) (v : Vel) :
    K.l x* |tr (K.y x) (a2 v)| ≤ exp x*mask K.matter 0 (exp x,v) := by
  have h : K.X ≤ x := by linarith
  rcases le_or_gt 1 (a2 v) with hv|hv
  · rw [mask,Set.indicator_of_notMem
      (show (exp x,v) ∉ inside from not_lt.mpr hv),(high_off (K.y_pos x).le hv).2]
    simp
  rw [mask_value _ _ _ hv,← abs_of_nonneg (K.lp h),← abs_mul,← K.trace_value hx,
    abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (trace_bound _ _) (Real.exp_pos _).le

lemma mass_bounds (hx : K.X+1 ≤ x) (hy : 4 ≤ K.y x) :
    surf/16*K.l x ≤ exp x*massChart K.matter 0 (exp x) ∧
    exp x*massChart K.matter 0 (exp x) ≤ 48*surf*K.l x := by
  have h : K.X ≤ x := by linarith
  have hp := K.lp h
  have hi := (C1.smooth K.matter_smooth).mask_int 0 (exp x)
  obtain ⟨hl,hh⟩ := tr_shift hy
  obtain ⟨hu,hg⟩ := high_shift (K.y_pos x).le
  have hn := integral_mono (hl.const_mul (K.l x)) (hi.const_mul (exp x)) (K.beneath hx)
  have he := integral_mono (hi.const_mul (exp x)) (hu.const_mul (16*K.l x)) (K.summed hx)
  simp only [integral_const_mul] at hn he
  unfold massChart
  exact ⟨by linarith only [hn,mul_le_mul_of_nonneg_right hh hp],
    by linarith only [he,mul_le_mul_of_nonneg_right hg hp]⟩

end Clock

end Gravity.QEI.Shell

/-! Transfer from the unit velocity ball to the entire physical slice. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
open Metric ShellArea

def totalMass (S : Tensor) (t : ℝ) := ∫ z : Vel, spatial S 0 t z

def AreaRate (S : Tensor) (f : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in atTop,
    c*t^2*f (log t) ≤ totalMass S t ∧ totalMass S t ≤ C*t^2*f (log t)

def SpatialCompact (S : Tensor) : Prop :=
  ∀ t : ℝ, ∀ i j, HasCompactSupport (fun z : Vel => S (Fin.cases t z) i j)

lemma sq_slice (t : ℝ) (v : Vel) : Cone.sq (Fin.cases t v) = a2 v := rfl
lemma head_slice (t : ℝ) (v : Vel) : Fin.cases t v 0 = t := rfl

namespace Clock
variable (K : Clock)

lemma slice_off (z : Vel) (hz : 1 ≤ a2 z) (ht : t^2 ≤ a2 z) (i j : Fin 4) :
    K.matter (Fin.cases t z) i j = 0 := by
  let p : Pt := Fin.cases t z
  have he : Cone.sq p = a2 z := sq_slice t z
  have hu : p 0 = t := rfl
  change K.matter p i j = 0
  rw [value,core_out p (he.symm ▸ hz),add_zero]
  rcases le_or_gt (p 0) (exp K.X) with h|h
  · exact K.off_field p h i j
  exact K.outside p h.le (by rw [hu,he]; exact ht) i j

theorem space_compact : SpatialCompact K.matter := by
  intro t i j
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Vel) (max 1 |t|)) ?_
  intro z hz
  change K.matter (Fin.cases t z) i j ≠ 0 at hz
  have he : a2 z ≤ (max 1 |t|)^2 := by
    refine le_of_not_gt fun h => hz (K.slice_off z ?_ ?_ i j)
    · exact (one_le_pow₀ (le_max_left 1 |t|)).trans h.le
    exact (sq_abs t).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _)
      (le_max_right 1 |t|) _).trans h.le)
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq ((sq_abs _).trans_le ((coord_sq z k).trans he)) (by positivity)

lemma mass_inside (ht : exp K.X ≤ t) : totalMass K.matter t = interiorMass K.matter 0 t := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro z hz
  have hh : t^2 ≤ a2 z := not_lt.mp hz
  have hu : 1 ≤ a2 z := (one_le_pow₀
    (show 1 ≤ t by linarith only [ht,K.exp_start])).trans hh
  simp [spatial,K.slice_off z hu hh]

lemma mass_scale (hx : K.X ≤ x) :
    totalMass K.matter (exp x) = (exp x)^2*(exp x*massChart K.matter 0 (exp x)) := by
  rw [K.mass_inside (Real.exp_le_exp.mpr hx),mass_identity _ _ (Real.exp_pos _).ne',
    abs_of_pos (Real.exp_pos _)]
  field_simp

theorem area : AreaRate K.matter K.l := by
  refine ⟨surf/16,48*surf,div_pos surf_pos (by norm_num),mul_pos (by norm_num) surf_pos,?_⟩
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (K.X+1)),(K.y_lim.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 4)] with t ht hx hy
  obtain ⟨hl,hu⟩ := K.mass_bounds hx hy
  have he := K.mass_scale (x := log t) (by linarith only [hx])
  rw [Real.exp_log ht] at hl hu he
  rw [he]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg t)],
    by linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]⟩

lemma past (p : Pt) (hp : p 0 ≤ -1) (i j : Fin 4) : K.matter p i j = 0 := by
  have he : 1/4 ≤ |p 0| := by linarith only [hp,neg_le_abs (p 0)]
  rw [K.value,K.off_field p (by linarith only [hp,K.exp_start]),
    core_off _ (kick_off he),add_zero]

end Clock

#print axioms Clock.area
#print axioms Clock.space_compact

end Gravity.QEI.Shell
