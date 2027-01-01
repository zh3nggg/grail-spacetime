import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Two-sided affine cutoffs.  The relation is completely arbitrary: no order,
regularity, independence, or parametrization is imposed.  The two strips
are measured in affine endpoint coordinates.
-/

open MeasureTheory Set

namespace Gravity

def ClosedStrip (Γ : ℝ → ℝ → Prop) : Prop :=
  ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ volume A ≠ ⊤ ∧ volume B ≠ ⊤ ∧
    ∀ u v, Γ u v → u ∈ A ∨ v ∈ B

def Tail (Γ : ℝ → ℝ → Prop) (r : ℝ) (u v : ℝ) : Prop :=
  Γ u v ∧ r ≤ u ∧ r ≤ v

def Cofinal (Γ : ℝ → ℝ → Prop) : Prop :=
  ∀ r : ℝ, ∃ u v, Tail Γ r u v

end Gravity
