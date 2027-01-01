import Gpt.GrailQBorderChart
import Gpt.GrailQBorderDifference

/-! Three elementary transport identities. Differentiating the velocity
variable shifts one derivative onto the auxiliary kernel. -/

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

namespace Frame
variable (P : Frame X)

def row (i : Fin 3) (u : Vel) : C(X,ℝ) :=
  P.T i.succ 0 + ∑ j : Fin 3, u j • P.T i.succ j.succ

def ray (u : Vel) : C(X,ℝ) :=
  P.T 0 0 + ∑ i : Fin 3, u i • (P.T i.succ 0 + P.row i u)

lemma row_add (i : Fin 3) (u v : Vel) (t : ℝ) :
    P.row i (u+t • v) = P.row i u + t • ∑ j : Fin 3, v j • P.T i.succ j.succ := by
  simp only [row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum,add_assoc]

lemma row_shift (i k : Fin 3) (u : Vel) (t : ℝ) :
    P.row i (u+t • ek k) = P.row i u + t • P.T i.succ k.succ := by
  rw [P.row_add]
  simp [ek,Pi.single_apply,ite_smul]

lemma row_jet (i k : Fin 3) (u : Vel) :
    HasDerivAt (fun t : ℝ => P.row i (u+t • ek k)) (P.T i.succ k.succ) 0 := by
  simp only [P.row_shift]
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (P.T i.succ k.succ)).const_add (P.row i u)

lemma ray_jet (k : Fin 3) (u : Vel) :
    HasDerivAt (fun t : ℝ => P.ray (u+t • ek k)) (2*P.row k u) 0 := by
  have he (i : Fin 3) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t : ℝ => (u+t • ek k) i • (P.T i.succ 0+P.row i (u+t • ek k)))
        ((ek k i) • (P.T i.succ 0+P.row i u) + u i • P.T i.succ k.succ) 0 := by
    have hh := (((hasDerivAt_id' (0:ℝ)).mul_const (ek k i)).const_add (u i)).smul
      ((P.row_jet i k u).const_add (P.T i.succ 0))
    rw [add_comm]
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,one_mul,zero_smul,add_zero] using! hh
  have hb := ((HasDerivAt.fun_sum he).const_add (P.T 0 0))
  refine hb.congr_deriv ?_
  have hi : ∑ i : Fin 3, u i • P.T i.succ k.succ =
      ∑ i : Fin 3, u i • P.T k.succ i.succ := by
    exact Finset.sum_congr rfl fun i _ => by rw [P.symm i.succ k.succ]
  rw [Finset.sum_add_distrib,hi]
  simp only [ek,Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [row,two_mul,add_assoc]
  abel

lemma ray_quadratic (u w : Vel) (z : X) :
    Third (fun s => P.ray (u+s • w) z) := by
  unfold Third ray
  simp only [P.row_add,sum_apply,add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.smul_apply]
  have he (i : Fin 3) :
      ((u i+2*w i)*(P.T i.succ 0 z + (P.row i u z + 2*
        (∑ j, w j*P.T i.succ j.succ z)))) -
        3*((u i+1*w i)*(P.T i.succ 0 z + (P.row i u z + 1*
        (∑ j, w j*P.T i.succ j.succ z)))) +
        3*((u i+0*w i)*(P.T i.succ 0 z + (P.row i u z + 0*
        (∑ j, w j*P.T i.succ j.succ z)))) -
        ((u i+(-1)*w i)*(P.T i.succ 0 z + (P.row i u z + (-1)*
        (∑ j, w j*P.T i.succ j.succ z)))) = 0 := by ring
  have hh := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => he i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at hh
  linarith only [hh]

lemma ray_cont : Continuous P.ray := by unfold ray row;fun_prop

end Frame
end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β y : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

namespace Frame
variable (P : Frame X)

lemma same_test (hf : Reg F) (hg : Reg G) (he : Same F G) (hu : u ∈ P.U) :
    P.atLine F u = P.atLine G u := by
  ext z
  rw [P.reg_apply hf hu,P.reg_apply hg hu,he _ (P.away hu z)]

lemma lap_test (hf : Reg F) (hu : u ∈ P.U) :
    (∑ i, P.atLine (pd i (pd i F)) u) = P.atLine (lap F) u := by
  ext z
  rw [sum_apply,P.reg_apply hf.lift hu]
  exact Finset.sum_congr rfl fun i _ => P.reg_apply ((hf.dx i).dx i) hu z

def drive (F : Vel → ℝ) (u : Vel) := P.ray u * P.atLine (lap (lap F)) u

def bend (F : Vel → ℝ) (u : Vel) :=
  ∑ i, P.row i u * P.atLine (pd i (lap F)) u

def ground (F : Vel → ℝ) (u : Vel) :=
  ∑ i : Fin 3, ∑ j : Fin 3, P.T i.succ j.succ * P.atLine (pd i (pd j F)) u

def step₀ (F : Vel → ℝ) (u : Vel) (k : Fin 3) :=
  (2*P.row k u)*P.atLine (lap (lap F)) u -
    P.ray u * (P.a*P.atLine (pd k (lap (lap F))) u)

def step₁ (F : Vel → ℝ) (u : Vel) (k : Fin 3) :=
  ∑ i : Fin 3, (P.T i.succ k.succ * P.atLine (pd i (lap F)) u -
    P.row i u * (P.a * P.atLine (pd k (pd i (lap F))) u))

def step₂ (F : Vel → ℝ) (u : Vel) (k : Fin 3) :=
  ∑ i : Fin 3, ∑ j : Fin 3, -(P.T i.succ j.succ *
    (P.a * P.atLine (pd k (pd i (pd j F))) u))

lemma drive_jet (hf : Reg F) (hu : u ∈ P.U) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => P.drive F (u+t • ek k)) (P.step₀ F u k) 0 := by
  refine ((P.ray_jet k u).mul (P.along_axis hf.lift.lift hu k)).congr_deriv ?_
  simp only [step₀,zero_smul,add_zero,neg_mul,mul_neg,sub_eq_add_neg]

lemma bend_jet (hf : Reg F) (hu : u ∈ P.U) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => P.bend F (u+t • ek k)) (P.step₁ F u k) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine ((P.row_jet i k u).mul (P.along_axis (hf.lift.dx i) hu k)).congr_deriv ?_
  simp only [zero_smul,add_zero,neg_mul,mul_neg,sub_eq_add_neg]

lemma ground_jet (hf : Reg F) (hu : u ∈ P.U) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => P.ground F (u+t • ek k)) (P.step₂ F u k) 0 := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  refine ((P.along_axis ((hf.dx j).dx i) hu k).const_mul
    (P.T i.succ j.succ)).congr_deriv ?_
  rw [neg_mul,mul_neg]

lemma drive_transport (hf : Reg F) (hu : u ∈ P.U) :
    (∑ k, P.step₀ (pd k F) u k) = 2*P.bend (lap F) u - P.a * P.drive (lap F) u := by
  have he (k : Fin 3) : P.atLine (lap (lap (pd k F))) u =
      P.atLine (pd k (lap (lap F))) u :=
    P.same_test (hf.dx k).lift.lift (hf.lift.lift.dx k) (hf.flow₂ k).symm hu
  have hd (k : Fin 3) : P.atLine (pd k (lap (lap (pd k F)))) u =
      P.atLine (pd k (pd k (lap (lap F)))) u :=
    P.same_test ((hf.dx k).lift.lift.dx k) ((hf.lift.lift.dx k).dx k)
      ((hf.flow₂ k).symm.dx k) hu
  simp only [step₀,bend,drive,hd,he,Finset.sum_sub_distrib,
    ←Finset.mul_sum,mul_assoc]
  rw [P.lap_test hf.lift.lift hu]
  ring

end Frame
end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

lemma Reg.switch (hf : Reg F) (i j : Fin 3) : Same (pd i (pd j F)) (pd j (pd i F)) :=
  fun _ hz => hf.comm hz i j

lemma Reg.turn (hf : Reg F) (i k : Fin 3) :
    Same (pd i (lap (pd k F))) (pd k (pd i (lap F))) :=
  ((hf.flow k).symm.dx i).trans (hf.lift.switch i k)

lemma Reg.turn₂ (hf : Reg F) (i j k : Fin 3) :
    Same (pd i (pd j (pd k F))) (pd k (pd i (pd j F))) :=
  ((hf.switch j k).dx i).trans ((hf.dx j).switch i k)

lemma Reg.pass (hf : Reg F) (i j : Fin 3) :
    Same (lap (pd i (pd j F))) (pd i (pd j (lap F))) :=
  ((hf.dx j).flow i).symm.trans ((hf.flow j).symm.dx i)

namespace Frame
variable (P : Frame X)

lemma bend_transport (hf : Reg F) (hu : u ∈ P.U) :
    (∑ k, P.step₁ (pd k F) u k) = P.ground (lap F) u - P.a * P.bend (lap F) u := by
  rw [show (∑ k, P.step₁ (pd k F) u k) = ∑ i : Fin 3, ∑ k : Fin 3,
      (P.T i.succ k.succ * P.atLine (pd i (lap (pd k F))) u -
      P.row i u * (P.a * P.atLine (pd k (pd i (lap (pd k F)))) u)) from Finset.sum_comm]
  unfold ground bend
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (k : Fin 3) : P.atLine (pd i (lap (pd k F))) u =
      P.atLine (pd i (pd k (lap F))) u :=
    P.same_test ((hf.dx k).lift.dx i) ((hf.lift.dx k).dx i)
      ((hf.flow k).symm.dx i) hu
  have hd (k : Fin 3) : P.atLine (pd k (pd i (lap (pd k F)))) u =
      P.atLine (pd k (pd k (pd i (lap F)))) u :=
    P.same_test (((hf.dx k).lift.dx i).dx k) (((hf.lift.dx i).dx k).dx k)
      ((hf.turn i k).dx k) hu
  simp only [Finset.sum_sub_distrib,he,hd,← Finset.mul_sum]
  rw [P.lap_test (hf.lift.dx i) hu,P.same_test (hf.lift.dx i).lift
    (hf.lift.lift.dx i) (hf.lift.flow i).symm hu]
  ring

lemma ground_transport (hf : Reg F) (hu : u ∈ P.U) :
    (∑ k, P.step₂ (pd k F) u k) = -(P.a * P.ground (lap F) u) := by
  unfold step₂ ground
  rw [Finset.sum_comm,Finset.mul_sum,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd (k : Fin 3) : P.atLine (pd k (pd i (pd j (pd k F)))) u =
      P.atLine (pd k (pd k (pd i (pd j F)))) u :=
    P.same_test ((((hf.dx k).dx j).dx i).dx k) ((((hf.dx j).dx i).dx k).dx k)
      ((hf.turn₂ i j k).dx k) hu
  simp only [hd,Finset.sum_neg_distrib,←Finset.mul_sum]
  rw [P.lap_test ((hf.dx j).dx i) hu,
    P.same_test ((hf.dx j).dx i).lift ((hf.lift.dx j).dx i) (hf.pass i j) hu]
  ring

end Frame
end Gravity.QEI.Border
