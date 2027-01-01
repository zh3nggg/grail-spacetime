import Gpt.GrailQBorderTheorem

/-! A smooth, strictly subluminal annulus. Its conservation law is the
one for the second-derivative potential
  - (1+|x|²)^(-(β+1)/2) h(t/(2 sqrt(1+|x|²))).
The profile is written explicitly so that no distributional statements
or removable singularities are needed. -/

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)

def W (z : Vel) := sqrt (1+a2 z)
def rate (t : ℝ) (z : Vel) := t/(2*W z)
def face (γ : ℝ) (H : ℝ → ℝ) (t : ℝ) (z : Vel) := W z ^ γ * H (rate t z)
def push (γ : ℝ) (H : ℝ → ℝ) := Band.tilt (γ/2) (1/2) H

lemma W_sq (z : Vel) : W z ^ 2 = 1+a2 z :=
  Real.sq_sqrt (by have := a2_pos z; linarith)

lemma W_ge (z : Vel) : 1 ≤ W z := by
  have hh : 0 ≤ W z := Real.sqrt_nonneg _
  nlinarith [W_sq z,a2_pos z]

lemma W_pos (z : Vel) : 0 < W z := lt_of_lt_of_le one_pos (W_ge z)

@[fun_prop] lemma W_smooth : ContDiff ℝ ∞ W :=
  (contDiff_const.add Border.qreg).sqrt (fun z => by have := a2_pos z; linarith)

@[fun_prop] lemma rate_smooth : ContDiff ℝ ∞ rate.uncurry :=
  contDiff_fst.div (contDiff_const.mul (W_smooth.comp contDiff_snd))
    (fun p => by simp [(W_pos p.2).ne'])

lemma face_smooth (hh : Lamp H) (γ : ℝ) : ContDiff ℝ ∞ (face γ H).uncurry :=
  ((W_smooth.rpow_const_of_ne (fun z => (W_pos z).ne')).comp contDiff_snd).mul
    (hh.smooth.comp rate_smooth)

lemma push_lamp (hh : Lamp H) (γ : ℝ) : Lamp (push γ H) := hh.tilted _ _

lemma push_deriv (hh : Lamp H) (γ : ℝ) : deriv (push γ H) = push (γ+1) (deriv H) := by
  ext x
  have he := ((hh.diff x).const_mul (γ/2)).add
    ((((hasDerivAt_id' x).const_mul (1/2:ℝ))).mul (hh.next.diff x))
  refine he.deriv.trans ?_
  unfold push Band.tilt
  ring

lemma W_path (z : Vel) (i : Fin 3) :
    HasDerivAt (fun y : ℝ => W (z+y • ek i)) (z i / W z) 0 := by
  have hd := (Border.a2_axis z i).const_add 1
  refine (hd.sqrt ?_).congr_deriv ?_
  · simpa only [zero_smul,add_zero] using
      (show 1+a2 z ≠ 0 by have := a2_pos z; linarith)
  · simp only [zero_smul,add_zero,W]
    ring

lemma face_time (hh : Lamp H) (γ t : ℝ) (z : Vel) :
    HasDerivAt (fun y : ℝ => face γ H (t+y) z) (face (γ-1) (deriv H) t z / 2) 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).const_add t).div_const (2*W z)
  refine (((hh.diff _).comp 0 hd).const_mul (W z^γ)).congr_deriv ?_
  simp only [face,rate,add_zero,Real.rpow_sub_one (W_pos z).ne']
  ring

lemma face_space (hh : Lamp H) (γ t : ℝ) (z : Vel) (i : Fin 3) :
    HasDerivAt (fun y : ℝ => face γ H t (z + y • ek i))
      (-2*z i * face (γ-2) (push (-γ) H) t z) 0 := by
  have hd := W_path z i
  have hw : W (z+(0:ℝ) • ek i) ≠ 0 := (W_pos _).ne'
  have hr := (hasDerivAt_const (0:ℝ) t).div (hd.const_mul 2) (mul_ne_zero (by norm_num) hw)
  refine ((hd.rpow_const (p:=γ) (.inl hw)).mul ((hh.diff _).comp 0 hr)).congr_deriv ?_
  have hW := W_pos z
  simp only [Function.comp_apply,Pi.div_apply,zero_smul,add_zero,face,push,Band.tilt,rate,
    show γ-2=γ-1-1 by ring,Real.rpow_sub_one hW.ne']
  field_simp
  ring

end Gravity.QEI.Graded

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)

def main (β : ℝ) := push (β+1) bulb
def lower (β : ℝ) := push (β+3) (main β)
lemma main_lamp (β : ℝ) : Lamp (main β) := push_lamp lamp _
lemma lower_lamp (β : ℝ) : Lamp (lower β) := push_lamp (main_lamp β) _

lemma main_dd (β : ℝ) :
    deriv (deriv (main β)) = push (β+3) (deriv (deriv bulb)) := by
  rw [main,push_deriv lamp,push_deriv lamp.next,show β+1+1+1=β+3 by ring]

lemma lower_d (β : ℝ) :
    deriv (lower β) = push (β+4) (deriv (main β)) := by
  rw [lower,push_deriv (main_lamp β),show β+3+1=β+4 by ring]

def charge (β t : ℝ) (z : Vel) :=
  6*face (-β-3) (main β) t z - 4*a2 z*face (-β-5) (lower β) t z
def stream (β t : ℝ) (z : Vel) (i : Fin 3) :=
  z i * face (-β-4) (deriv (main β)) t z
def thrust (β t : ℝ) (z : Vel) := -(face (-β-3) (deriv (deriv bulb)) t z)/4

def block (α : ℝ) (r : Vel) (κ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  Fin.cases (Fin.cases α r) fun i => Fin.cases (r i) (fun j => if i=j then κ else 0)

def front (β : ℝ) (p : Pt) :=
  block (charge β (p 0) (spatialPart p)) (stream β (p 0) (spatialPart p))
    (thrust β (p 0) (spatialPart p))

theorem front_symm (β : ℝ) : Symmetric (front β) := by
  intro p i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [front,block,eq_comm]

theorem front_smooth (β : ℝ) : Smooth (front β) := by
  have hw (γ : ℝ) (H : ℝ → ℝ) (hh : Lamp H) :
      ContDiff ℝ ∞ (fun p : Pt => face γ H (p 0) (spatialPart p)) :=
    by
      have hm := (face_smooth hh γ).comp
        ((show ContDiff ℝ ∞ (fun p : Pt => p 0) by fun_prop).prodMk space_smooth)
      simpa only [Function.comp_def, Function.uncurry] using hm
  have hc : ContDiff ℝ ∞ (fun p : Pt => charge β (p 0) (spatialPart p)) :=
    (contDiff_const.mul (hw (-β-3) _ (main_lamp β))).sub
      ((contDiff_const.mul (a2_smooth.comp space_smooth)).mul (hw (-β-5) _ (lower_lamp β)))
  have hs (i : Fin 3) : ContDiff ℝ ∞ (fun p : Pt => stream β (p 0) (spatialPart p) i) :=
    (contDiff_pi.mp space_smooth i).mul (hw (-β-4) _ (main_lamp β).next)
  have ht : ContDiff ℝ ∞ (fun p : Pt => thrust β (p 0) (spatialPart p)) :=
    (hw (-β-3) _ lamp.next.next).neg.div_const _
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact hc
  · exact hs _
  · exact hs _
  · rename_i i j
    by_cases h : i=j
    · simpa [front,block,h] using ht
    · simpa [front,block,h] using
        (show ContDiff ℝ ∞ (fun _p : Pt => (0:ℝ)) from contDiff_const)

lemma charge_d (β t : ℝ) (z : Vel) :
    HasDerivAt (fun y : ℝ => charge β (t+y) z)
      (3*face (-β-4) (deriv (main β)) t z -
        2*a2 z*face (-β-6) (deriv (lower β)) t z) 0 := by
  refine (((face_time (main_lamp β) (-β-3) t z).const_mul 6).sub
    ((face_time (lower_lamp β) (-β-5) t z).const_mul (4*a2 z))).congr_deriv ?_
  rw [show -β-3-1 = -β-4 by ring, show -β-5-1= -β-6 by ring]
  ring

lemma stream_d (β t : ℝ) (z : Vel) (i : Fin 3) :
    HasDerivAt (fun y : ℝ => stream β t (z+y • ek i) i)
      (face (-β-4) (deriv (main β)) t z -
        2*(z i)^2*face (-β-6) (deriv (lower β)) t z) 0 := by
  have hx : HasDerivAt (fun y : ℝ => (z+y • ek i) i) 1 0 := by
    simpa [ek] using (hasDerivAt_id' (0:ℝ)).const_add (z i)
  refine (hx.mul (face_space (main_lamp β).next (-β-4) t z i)).congr_deriv ?_
  simp only [zero_smul,add_zero,lower_d, show -β-4-2 = -β-6 by ring, show -(-β-4)=β+4 by ring]
  ring

lemma stream_t (β t : ℝ) (z : Vel) (i : Fin 3) :
    HasDerivAt (fun y : ℝ => stream β (t+y) z i)
      (z i * face (-β-5) (deriv (deriv (main β))) t z / 2) 0 := by
  refine ((face_time (main_lamp β).next (-β-4) t z).const_mul (z i)).congr_deriv ?_
  rw [show -β-4-1 = -β-5 by ring]
  ring

lemma thrust_d (β t : ℝ) (z : Vel) (i : Fin 3) :
    HasDerivAt (fun y : ℝ => thrust β t (z+y • ek i))
      (z i * face (-β-5) (deriv (deriv (main β))) t z / 2) 0 := by
  refine ((face_space lamp.next.next (-β-3) t z i).neg.div_const 4).congr_deriv ?_
  rw [main_dd, show -β-3-2 = -β-5 by ring, show -(-β-3) = β+3 by ring]
  ring

end Gravity.QEI.Graded

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)

theorem front_conserved (β : ℝ) : Conserved (front β) := by
  have hc : C1 (front β) := fun i j => (front_smooth β i j).of_le (by simp)
  have he (t : ℝ) (z : Vel) (k i j : Fin 4) :
      HasDerivAt (fun y : ℝ => elt (front β) i j ((t,z)+y • axis k))
        (partialAt (front β) (flat (t,z)) k i j) 0 :=
    (D.path (Gap.reg hc i j) (axis k) (t,z)).congr_deriv (elt_d hc _ _ _ _)
  intro p j
  obtain ⟨t,z,rfl⟩ : ∃ t z, p = flat (t,z) := ⟨p 0,spatialPart p,(flat_split4 p).symm⟩
  cases j using Fin.cases with
  | zero =>
    have h₀ := he t z 0 0 0
    rw [Border.axes₀] at h₀
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,add_zero] at h₀
    have hs (i : Fin 3) : partialAt (front β) (flat (t,z)) i.succ i.succ 0 =
        face (-β-4) (deriv (main β)) t z -
        2*(z i)^2*face (-β-6) (deriv (lower β)) t z := by
      have hh := he t z i.succ i.succ 0
      rw [Border.axesᵢ] at hh
      simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero] at hh
      exact hh.unique (stream_d β t z i)
    simp only [h₀.unique (charge_d β t z),hs,a2,Fin.sum_univ_three]
    ring
  | succ j =>
    have h₀ := he t z 0 0 j.succ
    rw [Border.axes₀] at h₀
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,smul_zero,add_zero] at h₀
    have hs (i : Fin 3) : partialAt (front β) (flat (t,z)) i.succ i.succ j.succ =
        if i = j then z i * face (-β-5) (deriv (deriv (main β))) t z / 2 else 0 := by
      have hh := he t z i.succ i.succ j.succ
      rw [Border.axesᵢ] at hh
      simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero] at hh
      change HasDerivAt (fun y : ℝ => if i=j then thrust β t (z+y • ek i) else 0) _ _ at hh
      by_cases h : i=j
      · simp only [h,ite_true] at hh ⊢
        exact hh.unique (thrust_d β t z j)
      · simp only [h,ite_false] at hh ⊢
        exact hh.unique (hasDerivAt_const _ _)
    simp [hs,h₀.unique (stream_t β t z j)]

end Gravity.QEI.Graded
