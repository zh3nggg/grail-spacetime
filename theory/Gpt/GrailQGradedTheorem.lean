import Gpt.GrailQGradedLimit

/-! Classification of universal initial moment orders and zeroth-order
one-velocity tests, for all real weights. A prescribed power between 0 and
1 is attained by a smooth example with strictly positive data and support
in a future annulus. -/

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
open Gravity.QEI.Band

structure Grades (P : Tensor → Prop) (openTest shellTest singleTest : Prop)
    (linear shell : ℕ) : Prop where
  patch : ∀ n : ℕ, Expanding P n ↔ openTest ∧ n ≤ linear
  fixed : ∀ n : ℕ, Initial P n ↔ shellTest ∧ n ≤ shell
  pencil : Pencil P ↔ singleTest
  band : BandPencil P ↔ shellTest
  future : Uniqueness P ↔ openTest
  compactTest : P sample

theorem classification (σ : ℝ) :
    Grades (fun T => Bound T σ) (0 ≤ σ) (-1 < σ) (0 < σ)
      (⌈σ⌉₊+2) (2*⌈σ⌉₊+6) ∧
    Grades (fun T => Long T σ) (0 ≤ σ) (-1 < σ) (0 < σ)
      (⌈σ⌉₊+2) (2*⌈σ⌉₊+6) ∧
    Grades (fun T => Tiny T σ) (0 ≤ σ) (-1 ≤ σ) (0 ≤ σ)
      (⌊σ⌋₊+3) (2*⌊σ+1⌋₊+6) ∧
    Grades (fun T => Free T σ) (0 ≤ σ) (-1 ≤ σ) (0 ≤ σ)
      (⌊σ⌋₊+3) (2*⌊σ+1⌋₊+6) := by
  obtain ⟨hl,hf,hb,ht⟩ := future_iff σ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sample_price σ
  exact ⟨⟨expanding_bound_iff _,initial_bound_iff _,pencil_bound_iff _,
      band_pencil_bound_iff _,hb,h₁⟩,
    ⟨expanding_long_iff _,initial_long_iff _,pencil_long_iff _,
      band_pencil_long_iff _,hl,h₃⟩,
    ⟨expanding_tiny_iff _,initial_tiny_iff _,pencil_tiny_iff _,
      band_pencil_tiny_iff _,ht,h₂⟩,
    ⟨expanding_free_iff _,initial_free_iff _,pencil_free_iff _,
      band_pencil_free_iff _,hf,h₄⟩⟩

theorem positive_front (hb : 0 < β) (hu : β ≤ 1) :
    Smooth (front β) ∧ Symmetric (front β) ∧ Conserved (front β) ∧
    (∀ p, front β p ≠ 0 → 2 ≤ p 0 ∧ p 0/4-1 ≤ norm3 (spatialPart p) ∧
      norm3 (spatialPart p) ≤ p 0/2) ∧
    (∃ C : ℝ, 0 < C ∧ Tendsto (fun t : ℝ => t^β * totalMass (front β) t)
      atTop (𝓝 C)) ∧ Bound (front β) (β-1) ∧
    0 ∈ Stable (front β) ∧ (∀ b, 0 < amount (front β) 0 b) ∧
    (0 ∈ Patch (front β) ↔ β < 1) ∧
    (β < 1 → ∀ᶠ v in 𝓝 (0:Vel), ∀ b : Vel, 0 < amount (front β) v b) := by
  refine ⟨front_smooth _,front_symm _,front_conserved _,fun _ hp => front_annulus hp,
    ⟨_,asymptote β⟩,front_bound hb.le,front_stable _,single hb hu,
    ⟨?_,front_patch hb⟩,strict hb⟩
  intro hv
  exact lt_of_le_of_ne hu (fun he => single_outside.2.2 (he ▸ hv))

end Gravity.QEI.Graded
