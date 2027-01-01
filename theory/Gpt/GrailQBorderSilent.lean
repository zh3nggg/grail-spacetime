import Gpt.GrailQBorderOperator
import Gpt.GrailQBorderAngular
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

namespace Frame
variable (P : Frame X)
variable {I : List (Fin 3)}

lemma read_log (ha : P.Angular) (hf : Reg F) (hh : Hom (fun y => F y-c*ell y))
    (hu : u ∈ P.U) : P.read F u = c * P.read ell u := by
  have hc : ContinuousOff (fun y => F y-c*ell y) :=
    fun z hz => (hf.cont hz).sub (continuousAt_const.mul (ell_cont _ hz))
  have hr := ha u hu _ hc hh
  have he : P.atLine (fun y => F y-c*ell y) u = P.atLine F u - c • P.atLine ell u := by
    ext z
    rw [P.at_apply hc hu,sub_apply,smul_apply,smul_eq_mul,
      P.reg_apply hf hu,P.at_apply ell_cont hu]
  rw [read,he,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul] at hr
  exact sub_eq_zero.mp hr

lemma base (ha : P.Angular) {m : ℤ} (A B : ℝ)
    (hi : 2*m-(I.length:ℤ) = 4) : P.Silent 0 (multi I (power m A B)) := by
  let G := multi I (power m A B)
  have he : ∃ C D : ℝ, Same (lap (lap G)) (multi I (power (m-1-1) C D)) := by
    exact ⟨_,_, ((smooth_power m A B).move₂ I).trans
      (((lap_power m A B).lift.trans (lap_power _ _ _)).multi I)⟩
  obtain ⟨C,D,h⟩ := he
  obtain ⟨c,hc⟩ := extract (m := m-1-1) (I := I) (by omega) C D
  have hh : Hom (fun z => lap (lap G) z - c*ell z) := by
    intro z hz t ht
    simp only [h _ (smul_ne_zero ht hz),h _ hz]
    exact hc z hz t ht
  apply Van.of_eq P.region ((P.angular_log ha).scale c)
  intro u hu
  rw [←P.read_log ha ((smooth_power m A B).multi I).lift.lift hh hu]
  simp [value,drive,read,first,pair]

theorem silent (ha : P.Angular) (s : ℕ) {m : ℤ} {A B : ℝ}
    (hi : 2*m-(I.length:ℤ) = 4-s) (hb : m < 0 → B = 0) :
    P.Silent s (multi I (power m A B)) := by
  induction s generalizing I m A B with
  | zero => exact P.base ha A B (by simpa using hi)
  | succ s ih =>
    obtain ⟨C,D,hd,he⟩ := preimage m A B hb
    refine P.carry ((smooth_power (m+1) C D).multi I) ((smooth_power m A B).multi I)
      (((smooth_power _ _ _).move I).trans (he.multi I)) ?_
    intro i
    exact ih (I := i::I) (m := m+1) (A := C) (B := D)
      (by simp only [List.length_cons]; omega) hd

lemma radial (ha : P.Angular) (s : ℕ) (hs : 3 ≤ s) (m : ℤ) (A B : ℝ)
    (hi : 2*m = 4-s) (hb : m < 0 → B = 0) :
    P.value s (power m A B) 0 = 0 :=
  P.test_origin (P.silent ha s (I := []) (m := m) (A := A) (by simpa using hi) hb) hs

end Frame
end Gravity.QEI.Border
