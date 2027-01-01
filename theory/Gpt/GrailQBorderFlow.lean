import Gpt.GrailQBorderOperator
import Gpt.GrailQBorderRadial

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

/-- Degree minus n under all nonzero real dilations. -/
def Bias (n : ℕ) (F : Vel → ℝ) :=
  ∀ t : ℝ, t ≠ 0 → Same (fun y => F (t • y)) (fun y => t^(-(n:ℤ))*F y)

lemma Bias.dx (h : Bias n F) (hf : Reg F) (i : Fin 3) : Bias (n+1) (pd i F) := by
  intro t ht z hz
  have he := ((h t ht).dx i) z hz
  rw [hf.dilate hz ht] at he
  apply mul_left_cancel₀ ht
  rw [he, ←mul_assoc, mul_comm t,←zpow_add_one₀ ht,show -((n+1:ℕ):ℤ)+1 = -n by omega]
  exact congrArg (fun d : Vel →L[ℝ] ℝ => d (ek i))
    ((hf.diff hz).hasFDerivAt.const_mul (t^(-(n:ℤ)))).fderiv

lemma Bias.lift (h : ∀ i, Bias (n+1) (pd i F)) (hf : Reg F) :
    Bias (n+2) (lap F) := by
  intro t ht z hz
  simp only [lap,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => ((h i).dx (hf.dx i) i) t ht z hz

lemma bias_power (n : ℕ) (A : ℝ) : Bias (2*n+2) (power (-(n:ℤ)-1) A 0) := by
  intro t ht z _
  simp only [power,zero_mul,add_zero,a2_smul,mul_zpow]
  rw [show -(↑(2*n+2):ℤ) = 2*(-(n:ℤ)-1) by push_cast;ring,
    zpow_mul,zpow_ofNat,mul_assoc]

lemma bias_log (i : Fin 3) : Bias 1 (pd i (power 0 0 1)) := by
  intro t ht z hz
  simp only [pd_power _ _ _ (smul_ne_zero ht hz),pd_power _ _ _ hz,power,a2_smul,
    Pi.smul_apply,smul_eq_mul,Int.cast_zero,mul_zpow]
  norm_num
  field_simp

namespace Frame
variable (P : Frame X)

def scan (j : Fin 4) (F : Vel → ℝ) :=
  ∑ i : Fin 3, P.T i.succ j * P.atLine (pd i F) 0

def link (n : ℕ) (F : Vel → ℝ) := P.W (P.a^n * P.scan 0 F)
def moment (n : ℕ) (F : Vel → ℝ) := P.W (P.a^n * (P.T 0 0 * P.atLine F 0))

/-- The identities provided by spacetime conservation. -/
def Flow := ∀ n : ℕ, ∀ F, Reg F → Bias n F → ∀ j,
    P.W (P.a^(n+1) * P.scan j F) =
      (n+1:ℝ) * P.W (P.a^n * (P.T 0 j * P.atLine F 0))

lemma join (h : P.Flow) (hf : Reg F) (hn : Bias n F) :
    P.link (n+1) F = (n+1:ℝ) * P.moment n F := h _ _ hf hn 0

lemma shift_ground (h : P.Flow) (hf : Reg F) (hn : ∀ i, Bias n (pd i F)) :
    P.W (P.a^(n+1) * P.ground F 0) = (n+1:ℝ) * P.link n F := by
  have he : P.ground F 0 = ∑ j : Fin 3, P.scan j.succ (pd j F) := by
    unfold ground scan
    rw [Finset.sum_comm]
  rw [he, Finset.mul_sum, map_sum, link, scan, Finset.mul_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h _ _ (hf.dx i) (hn i) i.succ, P.symm 0 i.succ]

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
namespace Frame
variable (P : Frame X)

lemma first_mul (n : ℕ) (g : C(X,ℝ)) :
    2 * P.first (n+4) * g = (2 * ((n:ℝ)+4)) • (P.a^(n+3) * g) := by
  ext z
  have h2 : (2:C(X,ℝ)) z = 2 := rfl
  have h4 : (4:C(X,ℝ)) z = 4 := rfl
  simp [first,h2,h4]
  ring

lemma pair_mul (n : ℕ) (g : C(X,ℝ)) :
    P.pair (n+4) * g = (((n:ℝ)+4)*(n+3)) • (P.a^(n+2) * g) := by
  ext z
  have h4 : (4:C(X,ℝ)) z = 4 := rfl
  simp [pair,h4]
  ring

lemma fold (h : P.Flow) (hf : Reg F) (hn : ∀ i, Bias (n+1) (pd i F)) :
    P.value (n+4) F 0 =
      P.moment (n+4) (lap (lap F))
      - 2*((n:ℝ)+4)*(n+3)*P.moment (n+2) (lap F)
      + ((n:ℝ)+4)*(n+3)*(n+2)*P.link (n+1) F := by
  have he : P.drive F 0 = P.T 0 0 * P.atLine (lap (lap F)) 0 := by
    simp [drive,ray]
  have hb : P.bend F 0 = P.scan 0 (lap F) := by simp [bend,scan,row]
  have hg := P.shift_ground h hf hn
  have hl := P.join h hf.lift (Bias.lift hn hf)
  unfold link at hl
  rw [value,he,hb,P.first_mul,P.pair_mul,map_add,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul, hg,hl]
  push_cast
  unfold moment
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
def inverse (n : ℕ) (A : ℝ) := power (-(n:ℤ)-1) A 0

lemma inverse_reg (n : ℕ) (A : ℝ) : Reg (inverse n A) := smooth_power _ _ _

lemma inverse_lap (n : ℕ) (A : ℝ) :
    Same (lap (inverse n A)) (inverse (n+1) (pivot n*A)) := by
  apply (lap_power (-(n:ℤ)-1) A 0).trans
  unfold inverse
  rw [show -(n:ℤ)-1-1 = -((n+1:ℕ):ℤ)-1 by omega]
  simp only [mul_zero,add_zero]
  have he : 2*((( -(n:ℤ)-1:ℤ):ℝ))*(2*((-(n:ℤ)-1:ℤ):ℝ)+1) = pivot n := by
    unfold pivot; push_cast; ring
  rw [he]
  exact Same.refl _

namespace Frame
variable (P : Frame X)

def ratio := P.a^2 * P.atLine (inverse 0 1) 0

lemma inverse_moment (n : ℕ) (A : ℝ) :
    P.moment (2*n+2) (inverse n A) = A * stream P.W (P.T 0 0 * P.ratio) P.ratio n := by
  suffices hh : P.a^(2*n+2) * (P.T 0 0 * P.atLine (inverse n A) 0) =
      A • (P.T 0 0 * P.ratio * P.ratio^n) by
    rw [moment,hh,map_smul,smul_eq_mul,stream]
  ext z
  simp only [ratio,mul_apply,pow_apply,smul_apply,smul_eq_mul,
    P.reg_apply (inverse_reg _ _) P.zero]
  unfold inverse power
  rw [show -(n:ℤ)-1 = -((n+1:ℕ):ℤ) by omega]
  simp only [zero_mul,add_zero,Nat.cast_zero,neg_zero,zero_sub,
    zpow_neg,zpow_one,zpow_natCast]
  rw [pow_add,pow_mul, mul_pow, pow_succ]
  ring

lemma same_moment (hf : Reg F) (hg : Reg G) (he : Same F G) (n : ℕ) :
    P.moment n F = P.moment n G := by rw [moment,moment,P.same_test hf hg he P.zero]

end Frame
end Gravity.QEI.Border
