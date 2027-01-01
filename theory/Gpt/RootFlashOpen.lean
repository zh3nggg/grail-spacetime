import Gpt.RootFlashStress
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
The actual tensor is smooth, symmetric and conserved. On every
timelike affine line each component is compactly supported and has
integral zero. Every light ray through a common open neighbourhood of
vertices also has compactly supported components but a strictly
negative complete null contraction.
-/

noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {P : Event → ℝ} {a b v : Space} {R : ℝ}

theorem Silent.second (s : Silent P v b R) (h : ContDiff ℝ ∞ P) (u w : Space) :
    Silent (spatial u w P) v b R :=
  (s.grad h w).grad (grad_smooth h w) u

theorem Silent.stress (s : Silent P v b R) (h : ContDiff ℝ ∞ P) (u w : Space) :
    Silent (Flash.stress P u w) v b R := by
  have H := eventually_all.mpr (fun i : Fin 3 => s.second h (axes i) (axes i))
  filter_upwards [s.second h u w,H] with c hc hc'
  intro t ht
  simp only [Flash.stress,lap,hc t ht,fun i => hc' i t ht,Finset.sum_const_zero,mul_zero,sub_zero]

theorem spatial_add (P : Event → ℝ) (u w z : Space) (p : Event) :
    spatial (u+w) z P p = spatial u z P p + spatial w z P p := by
  have e : ((0,u+w):Event) = (0,u)+(0,w) := by simp
  unfold spatial grad
  rw [e,map_add]

theorem scan_add (s : Silent P v b R) (h : ContDiff ℝ ∞ P) (u w z : Space) :
    scan (spatial (u+w) z P) v b =
      scan (spatial u z P) v b + scan (spatial w z P) v b := by
  simp only [scan,spatial_add]
  exact integral_add ((s.second h u z).integrable (spatial_smooth h u z).continuous)
    ((s.second h w z).integrable (spatial_smooth h w z).continuous)

namespace Mollifier
variable (K : Mollifier)

theorem time_mixed (hv : ‖v‖ < 1) (b u w : Space) :
    scan (spatial u w (K.avg raw)) v b = 0 := by
  obtain ⟨_,_,p⟩ := (stable_time hv b).silent K
  have h := K.regular raw_input
  have E := K.time_second hv b (u+w)
  rw [scan_add p h,spatial_symm h u (u+w),spatial_symm h w (u+w),
    scan_add p h,scan_add p h,spatial_symm h w u,K.time_second hv,K.time_second hv] at E
  linarith

theorem time_value (hv : ‖v‖ < 1) (b u w : Space) :
    scan (stress (K.avg raw) u w) v b = 0 := by
  obtain ⟨_,_,s⟩ := (stable_time hv b).silent K
  have h := K.regular raw_input
  have H (a z : Space) := (s.second h a z).integrable (spatial_smooth h a z).continuous
  have A (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) := H (axes i) (axes i)
  have L : Integrable (fun t => lap (K.avg raw) (line v b t)) := integrable_finsetSum _ A
  unfold scan stress
  rw [integral_sub (H u w) (L.const_mul _),integral_const_mul]
  unfold lap
  rw [integral_finsetSum _ A]
  change scan (spatial u w (K.avg raw)) v b - ⟪u,w⟫ *
    (∑ i, scan (spatial (axes i) (axes i) (K.avg raw)) v b) = 0
  simp only [K.time_mixed hv,Finset.sum_const_zero,mul_zero,sub_zero]

theorem null_support (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    ∃ R : ℝ, 0 < R ∧
      ∀ a z : Space, Silent (spatial a z (K.avg raw)) v b R ∧
        Silent (stress (K.avg raw) a z) v b R := by
  obtain ⟨R,hR,s⟩ := (stable_null hv hb).silent K
  have h := K.regular shifted_input
  refine ⟨R,hR,?_⟩
  have S (a z : Space) : spatial a z (K.avg shifted) = spatial a z (K.avg raw) := by
    rw [K.shifted_avg,spatial,grad_add_one]
    rfl
  intro a z
  have E : stress (K.avg shifted) a z = stress (K.avg raw) a z := by
    funext p
    simp only [stress,lap,S]
  rw [← S,← E]
  exact ⟨s.second h a z,s.stress h a z⟩

theorem null_value (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    scan (stress (K.avg raw) v v) v b ≤ -4 := by
  obtain ⟨_,_,s⟩ := K.null_support hv hb
  have h := K.regular raw_input
  let a := fun i : Fin 3 => screenProj (axes i) v
  have H (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :=
    (s (a i) (a i)).1.integrable (spatial_smooth h _ _).continuous
  simp only [scan,light_trace h hv,integral_neg]
  rw [integral_finsetSum _ H,neg_le_neg_iff]
  calc
    (4:ℝ) = ∑ i, 2 * ‖a i‖^2 := by rw [← Finset.mul_sum,show ∑ i, ‖a i‖^2 = 2 from screenProj_mass hv]; norm_num
    _ ≤ _ := Finset.sum_le_sum (fun i _ => K.null_second hv (screenProj_orth hv (axes i)) hb)

end Mollifier

def patch : Set Event := {p | |p.1| + ‖p.2‖ < 1/2}

theorem patch_open : IsOpen patch := by
  apply isOpen_lt
  · fun_prop
  · fun_prop

theorem patch_zero : (0 : Event) ∈ patch := by
  simp [patch]

def base (p : Event) (v : Space) := p.2 - p.1 • v
def speed (U : Event) := U.1⁻¹ • U.2
def ray (p U : Event) (t : ℝ) := p + t • U

theorem impact_patch {p : Event} (hp : p ∈ patch) (hv : ‖v‖ = 1) :
    |⟪base p v,v⟫| < 1/2 := by
  have H := norm_sub_le p.2 (p.1 • v)
  rw [norm_smul,Real.norm_eq_abs,hv,mul_one] at H
  refine (abs_real_inner_le_norm (base p v) v).trans_lt ?_
  rw [hv,mul_one,base]
  exact H.trans_lt (by rw [add_comm]; exact hp)

theorem speed_eq (U : Event) : ‖speed U‖ = ‖U.2‖ / |U.1| := by
  rw [speed,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]

theorem ray_eq {U : Event} (hu : U.1 ≠ 0) (p : Event) (t : ℝ) :
    ray p U t = line (speed U) (base p (speed U)) (p.1+U.1*t) := by
  apply Prod.ext
  · change p.1 + t * U.1 = p.1 + U.1*t
    rw [mul_comm t]
  · change p.2+t • U.2 = p.2-p.1 • speed U+(p.1+U.1*t) • speed U
    rw [add_smul,← add_assoc,sub_add_cancel,speed,smul_smul,mul_comm U.1 t,mul_assoc,
      mul_inv_cancel₀ hu,mul_one]

theorem ray_support {U p : Event} (hu : U.1 ≠ 0)
    (s : Silent P (speed U) (base p (speed U)) R) :
    HasCompactSupport (fun t => P (ray p U t)) := by
  simp_rw [ray_eq hu]
  exact s.compact.comp_homeomorph ((Homeomorph.mulLeft₀ _ hu).trans (Homeomorph.addLeft _))

theorem ray_integral (P : Event → ℝ) {U : Event} (hu : U.1 ≠ 0) (p : Event) :
    (∫ t, P (ray p U t)) = |U.1|⁻¹ * scan P (speed U) (base p (speed U)) := by
  simp_rw [ray_eq hu]
  let g := fun t => P (line (speed U) (base p (speed U)) t)
  have he := Measure.integral_comp_mul_left (fun x => g (p.1+x)) U.1
  rw [integral_add_left_eq_self g p.1,abs_inv,smul_eq_mul] at he
  exact he

abbrev Field := Event → Event →ₗ[ℝ] Event →ₗ[ℝ] ℝ

structure Separates (S : Field) : Prop where
  smooth : ∀ x y, ContDiff ℝ ∞ (fun p => S p x y)
  symm : ∀ p x y, S p x y = S p y x
  temporal : ∀ p y, S p (1,0) y = 0
  conserved : ∀ w p, fderiv ℝ (fun q => S q (1,0) w) p (1,0) =
    ∑ i : Fin 3, fderiv ℝ (fun q => S q (0,axes i) w) p (0,axes i)
  time : ∀ p U : Event, ‖U.2‖ < |U.1| → ∀ x y,
    HasCompactSupport (fun t => S (ray p U t) x y) ∧
    Integrable (fun t => S (ray p U t) x y) ∧ (∫ t, S (ray p U t) x y) = 0
  light : ∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    (∀ x y, HasCompactSupport (fun t => S (ray p U t) x y) ∧
      Integrable (fun t => S (ray p U t) x y)) ∧
    (∫ t, S (ray p U t) U U) ≤ -4*|U.1|

theorem stress_scaled (h : ContDiff ℝ ∞ P) (p : Event) (r : ℝ) (v : Space) :
    stress P (r • v) (r • v) p = r^2 * stress P v v p := by
  rw [stress_mul,stress_symm h v (r • v),stress_mul]
  ring

theorem Mollifier.separates (K : Mollifier) :
    Separates (tensor (K.regular raw_input)) := by
  have h := K.regular raw_input
  have ct (p U : Event) (u w : Space) :
      Continuous (fun t => stress (K.avg raw) u w (ray p U t)) :=
    (stress_smooth h u w).continuous.comp (show Continuous (ray p U) by unfold ray; fun_prop)
  refine ⟨fun x y => stress_smooth h x.2 y.2,
    fun p x y => congrFun (stress_symm h x.2 y.2) p,?_,conservation h,?_,?_⟩
  · intro p y
    change stress (K.avg raw) 0 y.2 p = 0
    simp only [stress,spatial,grad,show ((0,0):Event) = 0 from rfl,map_zero,inner_zero_left,zero_mul,sub_zero]
  · intro p U hu x y
    have hu' : 0 < |U.1| := (norm_nonneg _).trans_lt hu
    have hx := abs_pos.mp hu'
    have hv : ‖speed U‖ < 1 := by rw [speed_eq];exact (div_lt_one hu').mpr hu
    obtain ⟨_,_,s⟩ := (stable_time hv (base p (speed U))).silent K
    have hc := ray_support hx (s.stress h x.2 y.2)
    refine ⟨hc,(ct p U x.2 y.2).integrable_of_hasCompactSupport hc,?_⟩
    change (∫ t, stress (K.avg raw) x.2 y.2 (ray p U t)) = 0
    rw [ray_integral _ hx,K.time_value hv,mul_zero]
  · intro p hp U hu hU
    have hu' := abs_pos.mpr hu
    have hv : ‖speed U‖ = 1 := by rw [speed_eq,hU,div_self hu'.ne']
    have hb := impact_patch hp hv
    obtain ⟨_,_,s⟩ := K.null_support hv hb
    constructor
    · intro x y
      have hc := ray_support hu (s x.2 y.2).2
      exact ⟨hc,(ct p U x.2 y.2).integrable_of_hasCompactSupport hc⟩
    · change (∫ t, stress (K.avg raw) U.2 U.2 (ray p U t)) ≤ _
      have hv' : U.1 • speed U = U.2 := smul_inv_smul₀ hu _
      have E (q : Event) : stress (K.avg raw) U.2 U.2 q =
          |U.1|^2 * stress (K.avg raw) (speed U) (speed U) q := by
        rw [sq_abs,← stress_scaled h,hv']
      simp_rw [E]
      rw [integral_const_mul,ray_integral _ hu,← mul_assoc,show |U.1|^2 * |U.1|⁻¹ = |U.1| by
        rw [sq,mul_assoc,mul_inv_cancel₀ hu'.ne',mul_one],mul_comm (-4)]
      exact mul_le_mul_of_nonneg_left (K.null_value hv hb) hu'.le

theorem separation : IsOpen patch ∧ (0 : Event) ∈ patch ∧ ∃ S : Field, Separates S := by
  obtain ⟨K⟩ := mollifier_exists
  exact ⟨patch_open,patch_zero,_,K.separates⟩

#print axioms Mollifier.time_value
#print axioms Mollifier.null_value
#print axioms separation
end Gravity.Flash
