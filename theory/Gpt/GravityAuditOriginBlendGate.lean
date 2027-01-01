import Gpt.GravityAuditOriginWindows

/-!
A selector records membership by eventual unit values along the prescribed
centres. Every excluded origin sees zero at arbitrarily late samples.
-/
noncomputable section
namespace Gravity.Origin
open Set Filter
open scoped ContDiff

structure Gate (E : Set ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounds : ∀ t, f t ∈ Icc (0:ℝ) 1
  one : f 1 = 1
  hit : ∀ x ∈ E, ∀ᶠ m : ℕ in atTop, f (center m - x) = 1
  miss : ∀ x ∉ E, ∃ᶠ m : ℕ in atTop, f (center m - x) = 0

end Gravity.Origin
