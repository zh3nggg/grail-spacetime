import Gpt.GrailQBorderTransport

/-! A second-order operator whose contractions iteratively remove a
velocity derivative. All coefficients are polynomials in the time coordinate. -/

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

def first (s : ℕ) : C(X,ℝ) := s * P.a^(s-1)
def pair (s : ℕ) : C(X,ℝ) := (s: C(X,ℝ))*((s:C(X,ℝ))-1)*P.a^(s-2)

lemma first_step (s : ℕ) : P.first (s+1) = P.a^s + P.first s * P.a := by
  cases s with
  | zero => simp [first]
  | succ s =>
    simp only [first,Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
    ring

lemma pair_step (s : ℕ) : P.pair (s+1) = 2*P.first s + P.pair s * P.a := by
  rcases s with _|_|s
  · simp [pair,first]
  · simp [pair,first];ring
  simp only [pair,first,Nat.add_sub_cancel,Nat.cast_succ,show ∀ n : ℕ, n+1+1-2=n by omega,
    pow_succ]
  ring

def value (s : ℕ) (F : Vel → ℝ) (u : Vel) :=
  P.W (P.a^s * P.drive F u - 2*P.first s * P.bend F u + P.pair s * P.ground F u)

def component (s : ℕ) (F : Vel → ℝ) (k : Fin 3) (u : Vel) :=
  P.W (P.a^s * P.step₀ F u k - 2*P.first s * P.step₁ F u k + P.pair s * P.step₂ F u k)

lemma value_axis (hf : Reg F) (s : ℕ) (k : Fin 3) :
    Along P.U (P.value s F) (P.component s F k) (ek k) := by
  intro u hu
  have hh := ((((P.drive_jet hf hu k).const_mul (P.a^s)).sub
    ((P.bend_jet hf hu k).const_mul (2*P.first s))).add
      ((P.ground_jet hf hu k).const_mul (P.pair s)))
  exact P.W.hasFDerivAt.comp_hasDerivAt 0 hh

theorem shift (hf : Reg F) (s : ℕ) (hu : u ∈ P.U) :
    P.value (s+1) (lap F) u = -(∑ k, P.component s (pd k F) k u) := by
  unfold value component
  rw [← map_sum,← map_neg,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    P.drive_transport hf hu,P.bend_transport hf hu,P.ground_transport hf hu,
    P.pair_step,P.first_step,pow_succ]
  congr 1
  ring

lemma value_congr (hf : Reg F) (hg : Reg G) (he : Same F G) (s : ℕ) (hu : u ∈ P.U) :
    P.value s F u = P.value s G u := by
  have hb (i : Fin 3) := P.same_test (hf.lift.dx i) (hg.lift.dx i) (he.lift.dx i) hu
  have ht (i j : Fin 3) :=
    P.same_test ((hf.dx j).dx i) ((hg.dx j).dx i) ((he.dx j).dx i) hu
  simp only [value,drive,bend,ground,hb,ht,P.same_test hf.lift.lift hg.lift.lift
    he.lift.lift hu]

def Silent (s : ℕ) (F : Vel → ℝ) := Van P.U (3-s) (P.value s F)

lemma carry (hf : Reg F) (hg : Reg G) (he : Same (lap F) G)
    (hs : ∀ i, P.Silent n (pd i F)) : P.Silent (n+1) G := by
  have hu (i : Fin 3) : Van P.U (3-(n+1)) (P.component n (pd i F) i) :=
    Van.reduce P.region (hs i) (P.value_axis (hf.dx i) n i)
  apply Van.of_eq P.region (((hu 0).plus (hu 1)).plus (hu 2)).flip
  intro u hx
  rw [←P.value_congr hf.lift hg he _ hx,P.shift hf n hx,Fin.sum_univ_three]

lemma test_origin (hs : P.Silent n F) (hn : 3 ≤ n) : P.value n F 0 = 0 := by
  rw [Silent,show 3-n=0 by omega,Van.zero_iff] at hs
  exact hs 0 P.zero

end Frame
end Gravity.QEI.Border
