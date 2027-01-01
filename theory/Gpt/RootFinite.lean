import Gpt.GravityFiniteTest
import Gpt.RootClosure

/-!
Sharp finite-interval classification at the uniformly local L¹ endpoint.
We can choose the observing radius before choosing any regular beam.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory

def FiniteTestL1 (m : ℝ) (Γ : ℝ → ℝ → Prop) : Prop :=
  ∀ R : ℝ → ℝ, Continuous R → (∃ C, UnitBudget (negative R) C) → ∀ r b, (∀ u v, Tail Γ r u v → b ≤ cut R u v) →
  ∀ a : ℝ, 0 ≤ a → ∀ ε : ℝ, 0 < ε → ∃ L, a ≤ L ∧
  ∀ T, L ≤ T → ∀ θ Q, Slab m T θ Q R → cost Q a < ε-b

variable {R : ℝ → ℝ} {a m : ℝ} {Γ : ℝ → ℝ → Prop}

theorem finite_test_of_no_thin (hm : 0 < m) (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s)) :
    FiniteTestL1 m Γ := by
  rintro R hR ⟨C,hu⟩ r b hb a ha ε hε
  have hh := relaxed_cut hΓ hR hu hb (show 0 < ε/8 by linarith)
  have he : ∀ x y, Tail (superpair (leftPrim R) (rightPrim R) (b-4*(ε/8))) 0 x y →
      b-4*(ε/8) ≤ cut R x y := by
    intro x y he
    rw [← split_prim hR]
    exact he.1
  obtain ⟨L,hL,h⟩ := finite_test_of_no_strip hm hh R hR 0 _ he a ha (ε/2) (by linarith)
  exact ⟨L,hL,fun T hT θ Q ho => by linarith [h T hT θ Q ho]⟩

theorem finite_testL1_iff (hm : 0 < m) :
    FiniteTestL1 m Γ ↔ ∀ s, ¬ ThinStrip (Tail Γ s) := by
  refine ⟨?_, finite_test_of_no_thin hm⟩
  intro ht r h
  obtain ⟨θ, hd, hu, s, δ, hδ, he⟩ := tiny_of_thin_tail hm zero_lt_one ⟨r, h⟩
  have ho := shear_free hm hd
  obtain ⟨L, _, hl⟩ := ht _ ho.ric ⟨_,hu.negative_of_abs ho.ric⟩ s δ he 0 le_rfl δ hδ
  simpa only [cost, cut, neg_zero, intervalIntegral.integral_same, sub_self, lt_self_iff_false]
    using hl L le_rfl _ _ (ho.slab L)

theorem FiniteTestL1.vanishing (ht : FiniteTestL1 m Γ) (hR : Continuous R)
    (hu : ∃ C, UnitBudget (negative R) C) (hs : SampledANCC Γ R) (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, a ≤ L ∧ ∀ T, L ≤ T → ∀ θ Q, Slab m T θ Q R → cost Q a < ε := by
  obtain ⟨r, hr⟩ := hs (ε/2) (by linarith)
  obtain ⟨L, hL, hh⟩ := ht R hR hu r _ hr a ha (ε/2) (by linarith)
  exact ⟨L, hL, fun T hT θ Q ho => by linarith [hh T hT θ Q ho]⟩

#print axioms finite_testL1_iff
#print axioms FiniteTestL1.vanishing
end Gravity
