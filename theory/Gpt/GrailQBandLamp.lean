import Gpt.GrailQBothTheorem
import Mathlib.Analysis.Calculus.Taylor

/-! Compact annular sampling with a nonzero Taylor coefficient.
Dilation gives the radial integration-by-parts factor in three dimensions. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

structure Lamp (H : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H
  site : ∀ x, H x ≠ 0 → x ∈ Icc (1:ℝ) 2

def bulb (s : ℝ) := Flux.slope (s-1)
def tilt (α β : ℝ) (H : ℝ → ℝ) (s : ℝ) := α*H s + β*s*deriv H s
def weigh (n : ℕ) (H : ℝ → ℝ) (s : ℝ) := s^n*H s
def lift (v : Vel) (H : ℝ → ℝ) (z : Vel) := H (oval v z)
def mass (v : Vel) (H : ℝ → ℝ) := ∫ z, lift v H z

lemma lamp : Lamp bulb := by
  refine ⟨Shell.smooth_slope.comp (contDiff_id.sub contDiff_const),fun x hx => ?_⟩
  exact ⟨le_of_not_gt fun h => hx (slope_left (by linarith : x-1 ≤ 0)),
    le_of_not_gt fun h => hx (slope_right (by linarith : 1 ≤ x-1))⟩

lemma Lamp.support (hh : Lamp H) : tsupport H ⊆ Icc (1:ℝ) 2 :=
  closure_minimal (fun x hx => hh.site x hx) isClosed_Icc

lemma Lamp.compact (hh : Lamp H) : HasCompactSupport H :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => hh.site x hx

lemma Lamp.cont (hh : Lamp H) : Continuous H := hh.smooth.continuous

lemma Lamp.diff (hh : Lamp H) (x : ℝ) : HasDerivAt H (deriv H x) x :=
  (hh.smooth.differentiable (by simp) x).hasDerivAt

lemma Lamp.next (hh : Lamp H) : Lamp (deriv H) := by
  refine ⟨(show ContDiff ℝ ((∞:ℕ∞ω)+1) H from hh.smooth.of_le (by simp)).deriv',fun x hx => ?_⟩
  exact hh.support (Classical.byContradiction fun hn => hx (deriv_of_notMem_tsupport hn))

lemma Lamp.all (hh : Lamp H) (m : ℕ) : Lamp (iteratedDeriv m H) := by
  induction m with
  | zero => simpa
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.next

lemma Lamp.zero (hh : Lamp H) (hx : x ∉ Icc (1:ℝ) 2) : H x = 0 :=
  Classical.byContradiction fun hn => hx (hh.site _ hn)

lemma Lamp.tilted (hh : Lamp H) (α β : ℝ) : Lamp (tilt α β H) := by
  refine ⟨(contDiff_const.mul hh.smooth).add
    ((contDiff_const.mul contDiff_id).mul hh.next.smooth),fun x hx => ?_⟩
  by_contra ht
  exact hx (by simp [Band.tilt,hh.zero ht,hh.next.zero ht])

lemma Lamp.weighted (hh : Lamp H) (n : ℕ) : Lamp (weigh n H) :=
  ⟨(contDiff_id.pow _).mul hh.smooth,fun x hx =>
    hh.site x (fun hn => hx (by simp [Band.weigh,hn]))⟩

lemma Lamp.reg (hh : Lamp H) (v : Vel) : ContDiff ℝ 1 (lift v H) :=
  (hh.smooth.of_le (by simp)).comp (oval_smooth v)

lemma Lamp.lift_compact (hh : Lamp H) (hv : a2 v < 1) : HasCompactSupport (lift v H) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (span v))
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact (norm3_sup z).trans (oval_bound hv (hh.site _ hz).2)

lemma Lamp.lift_int (hh : Lamp H) (hv : a2 v < 1) : Integrable (lift v H) :=
  (hh.reg _).continuous.integrable_of_hasCompactSupport (hh.lift_compact hv)

lemma Lamp.radial_d (hh : Lamp H) (v z : Vel) (k : Fin 3) :
    D (ek k) (lift v H) z =
    2*lift v (deriv H) z * (defect v*z k + dot v z * v k) := by
  have he := ((a2_path z (ek k)).const_mul (defect v)).add ((dot_path v z (ek k)).pow 2)
  have hd := (hh.diff _).comp 0 he
  refine ((D.path (hh.reg v) (ek k) z).unique hd).trans ?_
  have h₁ : velDot z (ek k) = z k := by simp [velDot,ek,Pi.single_apply]
  have h₂ : dot v (ek k) = v k := by simp [dot,ek,Pi.single_apply]
  simp only [lift,oval,Pi.add_apply,Pi.pow_apply,zero_smul,add_zero,h₁,h₂]
  ring

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma Lamp.tilt_mass (hh : Lamp H) (hv : a2 v < 1) (α β : ℝ) :
    mass v (tilt α β H) = (α - 3*β/2) * mass v H := by
  let f := fun (k : Fin 3) (z : Vel) => z k * lift v H z
  have hp (k : Fin 3) : ContDiff ℝ 1 (fun z : Vel => z k) := by fun_prop
  have hf (k : Fin 3) : ContDiff ℝ 1 (f k) := (hp k).mul (hh.reg _)
  have hc (k : Fin 3) : HasCompactSupport (f k) := (hh.lift_compact hv).mul_left
  let div := fun z => ∑ k : Fin 3, D (ek k) (f k) z
  have hi k (_ : k ∈ Finset.univ) := D.integrable volume (hf k) (hc k) (ek k)
  have hz : (∫ z, div z) = 0 := by
    unfold div
    rw [integral_finsetSum _ hi]
    exact Finset.sum_eq_zero fun k _ => D.zero volume (hf k) (hc k) _
  have hx (z : Vel) : div z = 2*oval v z*lift v (deriv H) z + 3*lift v H z := by
    have hu (k : Fin 3) : D (ek k) (fun z : Vel => z k) z = 1 := by
      simpa only [driver_space,ite_true] using driver_d k k.succ z
    have he (k : Fin 3) : D (ek k) (f k) z = 2*lift v (deriv H) z*
        (defect v*(z k)^2 + dot v z*(v k*z k)) + lift v H z := by
      unfold f
      rw [D.mul (hp k) (hh.reg v),hu,hh.radial_d]
      ring
    unfold div
    simp_rw [he]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,Finset.sum_const]
    change 2*lift v (deriv H) z*(defect v*a2 z+dot v z*dot v z) +
      (Finset.univ : Finset (Fin 3)).card • lift v H z = _
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,oval]
    ring
  have he (z : Vel) : lift v (tilt α β H) z =
      β/2*div z + (α-3*β/2)*lift v H z := by
    rw [hx]
    unfold lift Band.tilt
    ring
  unfold mass
  simp_rw [he]
  rw [integral_add ((integrable_finsetSum _ hi).const_mul _) ((hh.lift_int hv).const_mul _),
    integral_const_mul,integral_const_mul,hz,mul_zero,zero_add]

lemma weigh_next (hh : Lamp H) (n : ℕ) :
    deriv (weigh (n+1) H) = weigh n (tilt (n+1) 1 H) := by
  funext x
  have h := ((hasDerivAt_id' x).pow (n+1)).mul (hh.diff x)
  refine h.deriv.trans ?_
  simp only [weigh,tilt,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

lemma Lamp.top_mass (hh : Lamp H) (hv : a2 v < 1) (hp : mass v H ≠ 0) (n : ℕ) :
    mass v (iteratedDeriv n (weigh n H)) ≠ 0 := by
  induction n generalizing H with
  | zero => simpa [show weigh 0 H = H by funext x; simp [weigh]] using hp
  | succ k ih =>
    rw [iteratedDeriv_succ',weigh_next hh]
    apply ih (hh.tilted _ _)
    rw [hh.tilt_mass hv]
    refine mul_ne_zero ?_ hp
    intro he
    have he' : (k:ℝ)*2 = 1 := by linarith
    have hz : k*2 = 1 := by exact_mod_cast he'
    omega

def sensor (n : ℕ) := tilt ((n:ℝ)+1) 2 bulb

lemma sensor_lamp (n : ℕ) : Lamp (sensor n) := lamp.tilted _ _

lemma sensor_mass (hv : a2 v < 1) (hn : 2 < n) :
    mass v (iteratedDeriv j₀ (weigh j₀ (sensor n))) ≠ 0 := by
  refine (sensor_lamp n).top_mass hv ?_ j₀
  rw [sensor,lamp.tilt_mass hv]
  have hp : 0 < mass v bulb := rim_total hv
  have h : (2:ℝ) < n := by exact_mod_cast hn
  exact mul_ne_zero (by linarith) hp.ne'

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma Lamp.action_eq (hh : Lamp H) (hn : ZeroRay S n) (h : C1 S) (hs : Symmetric S)
    (hv : v ∈ Patch S) (z b : Vel) :
    action S n v (lift v H) z b =
      -(defect v)*(lift v (deriv H) z * D z (rayMoment S (n+1) v) b) := by
  have h₁ : D z (rayMoment S (n+1) v) b = -2 * dot z (Near.lower S n v b) := by
    rw [expand_D,dot,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hn.gradient h hs hv,Near.lower]; ring
  have h₂ : action S n v (lift v H) z b =
      2 * lift v (deriv H) z * (defect v * (∑ k, z k * current S n v k b) +
        dot v z * (∑ k, v k * current S n v k b)) := by
    rw [action,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hh.radial_d]; ring
  rw [h₂,v_current,z_current,hn v hv,h₁]
  ring

def product (S : Tensor) (n : ℕ) (v a : Vel) (H : ℝ → ℝ) (r : ℝ) (z : Vel) :=
  lift v H z * rayMoment S n v (stretch a r z)

lemma Lamp.mean (hh : Lamp H) (hn : ZeroRay S n) (hp : Spent S n)
    (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (hv : v ∈ Patch S) (a : Vel) (r : ℝ) :
    (∫ z, product S (n+1) v a (deriv H) r z) =
      mass v (deriv H) * rayMoment S (n+1) v a := by
  let f := product S (n+1) v a (deriv H)
  have hg : ContDiff ℝ 1 f.uncurry :=
    ((hh.next.reg v).comp contDiff_snd).mul ((rayMoment_smooth h hv.1 (n+1)).comp
      (contDiff_const.add (contDiff_fst.smul contDiff_snd)))
  have ht (x : ℝ) : Local f x := by
    refine ⟨tsupport (lift v (deriv H)),hh.next.lift_compact hv.1.1,
      Eventually.of_forall fun _ _ hz => ?_⟩
    simp [f,product,image_eq_zero_of_notMem_tsupport hz]
  let g := fun x => ∫ z, f x z
  have hd : Differentiable ℝ g :=
    fun x => ((ht x).smooth volume hg).differentiableAt one_ne_zero
  have hz (x : ℝ) : deriv g x = 0 := by
    have hu := test_flux h hc hv.1 n (hh.reg _) (hh.lift_compact hv.1.1) a x
    have he (z : Vel) : action S n v (lift v H) z (stretch a x z) =
        -(defect v) * D 1 (fun s => f s z) x := by
      have ha : HasDerivAt (fun s => stretch a s z) z x := by
        simpa [stretch] using ((hasDerivAt_id' x).smul_const z).const_add a
      have hb := (((rayMoment_smooth h hv.1 (n+1)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
        x ha).const_mul (lift v (deriv H) z)
      rw [hh.action_eq hn h hs hv]
      exact congrArg (fun y => -defect v * y) hb.deriv.symm
    simp_rw [he,hp v hv,mul_zero] at hu
    rw [integral_const_mul,integral_zero] at hu
    change D 1 (fun t => ∫ z, f t z) x = 0
    rw [(ht x).derive volume hg]
    exact (mul_eq_zero.mp hu).resolve_left (neg_ne_zero.mpr (defect_pos hv.1.1).ne')
  change g r = _
  rw [is_const_of_deriv_eq_zero hd hz r 0]
  simp [g,f,mass,product,stretch,integral_mul_const]

end Gravity.QEI.Band
