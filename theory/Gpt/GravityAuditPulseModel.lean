import Gpt.GravityAuditPulseTensor
import Gpt.GravityAuditFlashBridge

/-!
Physical line statements for the trace-free pulse on Minkowski space.
The time orientation of the affine tangent is arbitrary. No assumption
about positivity of local energy or realization as matter is imposed.
-/

noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Convolution


open Gravity.Flash.Virial
open Gravity.QEI.Flux.Virial

structure Model (S : Field) : Prop where
  smooth : ∀ x y, ContDiff ℝ ∞ (fun p => S p x y)
  symm : ∀ p x y, S p x y = S p y x
  conserved : ∀ w p, fderiv ℝ (fun q => S q (1,0) w) p (1,0) =
    ∑ i : Fin 3, fderiv ℝ (fun q => S q (0,axes i) w) p (0,axes i)
  traceless : ∀ p, Trace S p = 0
  shell_support : ∀ p ∉ shell, ∀ x y, S p x y = 0
  time : ∀ p U : Event, ‖U.2‖ < |U.1| → ∀ x y,
    HasCompactSupport (fun t => S (ray p U t) x y) ∧
    Integrable (fun t => S (ray p U t) x y) ∧ (∫ t, S (ray p U t) x y) = 0
  light : ∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    (∀ x y, HasCompactSupport (fun t => S (ray p U t) x y) ∧
      Integrable (fun t => S (ray p U t) x y)) ∧
    (∫ t, S (ray p U t) U U) ≤ -64 * |U.1|

def LinearBound (S : Field) :=
  ∀ x y, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Event, |S p x y| ≤ C * (1+|p.1|)

def CubicTotal (S : Field) :=
  ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ |t| →
    (∫ x : Space, |S (t,x) u w|) ≤ C*|t|^3

variable {S : Field} {o U : Event} {r : ℝ} (K : Mollifier)

theorem ray_value (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|)
    (hp : |⟪base o (speed U),speed U⟫| < 1/2) :
    (∫ t, field K (ray o U t) U U) =
      -64 * |U.1| * coefficient K (speed U) (base o (speed U)) := by
  have ha := abs_pos.mpr hU
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hn,div_self ha.ne']
  let k : Event := (1,speed U)
  have he : U.1 • k = U := by
    apply Prod.ext
    · change U.1 * 1 = U.1
      rw [mul_one]
    exact smul_inv_smul₀ hU _
  have hx (x : Event) : field K x U U = |U.1|^2 * field K x k k := by
    calc
      _ = field K x (U.1 • k) (U.1 • k) := by rw [he]
      _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sq_abs]; ring
  simp_rw [hx]
  rw [integral_const_mul,ray_integral (fun x => field K x k k) hU,← mul_assoc,
    show |U.1|^2 * |U.1|⁻¹ = |U.1| by rw [sq,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]]
  change |U.1| * scan (component (K.avg (weighted raw)) (1,speed U) (1,speed U))
    (speed U) (base o (speed U)) = _
  rw [light_scan K hv hp]
  ring

theorem model : Model (field K) := by
  have h := regular K raw_input
  have hc (p U x y : Event) : Continuous (fun t => field K (ray p U t) x y) :=
    (component_smooth h x y).continuous.comp (show Continuous (ray p U) by unfold ray; fun_prop)
  refine ⟨component_smooth h,fun p x y => congrFun (component_symm h x y) p,
    conserved h,trace h,fun _ hp x y => (field_packet K x y).off hp,?_,?_⟩
  · intro p U hu x y
    have hu' : 0 < |U.1| := (norm_nonneg _).trans_lt hu
    have hx := abs_pos.mp hu'
    have hv : ‖speed U‖ < 1 := by rw [speed_eq];exact (div_lt_one hu').mpr hu
    have hh := (flat_time K hv).component x y
    obtain ⟨_,hs⟩ := hh.support (base p (speed U))
    have ht := ray_support hx hs
    refine ⟨ht,(hc p U x y).integrable_of_hasCompactSupport ht,?_⟩
    change (∫ t, component (K.avg (weighted raw)) x y (ray p U t)) = 0
    rw [ray_integral _ hx,hh.value,mul_zero]
  · intro p hp U hu hU
    have hu' := abs_pos.mpr hu
    have hv : ‖speed U‖ = 1 := by rw [speed_eq,hU,div_self hu'.ne']
    have hb := impact_patch hp hv
    obtain ⟨_,s⟩ := light_support K hv hb
    constructor
    · intro x y
      have ht := ray_support hu (s x y)
      exact ⟨ht,(hc p U x y).integrable_of_hasCompactSupport ht⟩
    rw [ray_value K hu hU hb]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left (coefficient_ge K hv hb)
      (show -64 * |U.1| ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by norm_num) hu'.le)

theorem linear : LinearBound (field K) := fun x y => (field_packet K x y).linear

open Metric in
theorem Model.total (h : Model S) (hc : LinearBound S) : CubicTotal S := by
  intro u w
  obtain ⟨C,hC,hb⟩ := hc u w
  let V := volume.real (ball (0:Space) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨32*V*C,by positivity,?_⟩
  intro t ht
  let g (x : Space) := |S (t,x) u w|
  have hg : Continuous g := ((h.smooth u w).continuous.comp
    (continuous_const.prodMk continuous_id)).abs
  have hf : IntegrableOn g (band |t|) :=
    (hg.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Space) (|t|+2))).mono_set sdiff_subset
  have hm : volume (band |t|) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset (measure_closedBall_lt_top.ne)
  have he : (∫ x in band |t|, g x) = ∫ x, g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have H : (t,x) ∉ shell := fun hmem => hx (band_mem hmem)
    simp only [g,h.shell_support (t,x) H,abs_zero]
  calc
    _ = ∫ x in band |t|, g x := he.symm
    _ ≤ ∫ _ in band |t|, C * (1+|t|) :=
      setIntegral_mono_on hf (integrableOn_const hm)
        (measurableSet_closedBall.diff measurableSet_closedBall) (fun x _ => hb (t,x))
    _ = (12*|t|^2+16) * V * (C * (1+|t|)) := by rw [setIntegral_const,smul_eq_mul,volume_band ht]
    _ ≤ (16*|t|^2)*V*(C * (2*|t|)) := by
      gcongr
      · nlinarith
      · linarith
    _ = _ := by ring


theorem Model.regular (h : Model S) : Regular S :=
  ⟨fun x y => (h.smooth x y).of_le (by simp),h.symm,h.conserved⟩

theorem Model.energy (h : Model S) (o : Event) : Energy S o :=
  fun U hU => (h.time o U hU U U).2.2.ge

theorem Model.loss (h : Model S) (ho : o ∈ patch) : Loss S o := by
  intro U hU hn
  obtain ⟨hi,hj⟩ := h.light o ho U hU hn
  exact ⟨(hi U U).2,hj.trans_lt (mul_neg_of_neg_of_pos (by norm_num) (abs_pos.mpr hU))⟩

theorem Model.core (h : Model S) (ho : o ∈ patch) : Core S o 2 := by
  intro p hp u w
  apply h.shell_support
  intro hx
  change |o.1| + ‖o.2‖ < 1/2 at ho
  change abs (‖o.2+p.2‖ - |o.1+p.1|) ≤ 3/2 at hx
  have ht := abs_sub (o.1+p.1) o.1
  rw [add_sub_cancel_left] at ht
  linarith [(abs_le.mp hx).1,norm_add_le o.2 p.2]

theorem Model.cost (h : Model S) (ho : o ∈ patch) :
    Floored (coords S o) 0 ∧ PeakCost (coords S o) 0 2 ∧ Peaks S o 2 :=
  Virial.cost h.regular h.traceless (h.energy o) (h.loss ho) (by norm_num) (h.core ho)

theorem realization :
    IsOpen patch ∧ (0 : Event) ∈ patch ∧ ∃ S : Field,
      Model S ∧ LinearBound S ∧ CubicTotal S ∧
      (∀ t : ℝ, ∀ x y, HasCompactSupport (fun z : Space => S (t,z) x y)) ∧
      (∀ p ∈ patch, Floored (coords S p) 0 ∧ PeakCost (coords S p) 0 2 ∧ Peaks S p 2) := by
  obtain ⟨K⟩ := mollifier_exists
  exact ⟨patch_open,patch_zero,_,model K,linear K,(model K).total (linear K),
    fun t x y => (field_packet K x y).slice t,fun _ hp => (model K).cost hp⟩

#print axioms ray_value
#print axioms model
#print axioms realization

end Gravity.Flash.Pulse
