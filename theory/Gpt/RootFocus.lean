import Gpt.RootLocal
import Gpt.GravityFocus

/-! Trace concentration affects the sampling threshold even for a
vector-valued conjugate point problem. The other components of the
tidal field need no growth bound. -/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem finite_beam_zeroL1 (hn : 0 < n) (hD : Continuous D)
    (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s))
    (hu : ∃ C, UnitBudget (negative (ric D)) C) (hs : SampledANCC Γ (ric D))
    (hb : ∀ L : ℝ, 0 ≤ L → ∃ T, L ≤ T ∧ ∃ B, Beam T B D) :
    ∀ x, D x = 0 := by
  intro x
  ext i j
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := finite_test_of_no_thin hm hΓ
  have hc : Continuous (fun t => D t i j) :=
    (eval i j).continuous_of_finiteDimensional.comp hD
  apply ht.probe_zero hm (ric_cont hD) hu hs hc _ x
  intro L hL
  obtain ⟨T, hl, B, ho⟩ := hb L hL
  exact ⟨T, hl, _, _, _, ho.slab hn hD, ho.probe hn i j⟩

theorem finite_obstructionL1 (hn : 0 < n) (hD : Continuous D)
    (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s))
    (hu : ∃ C, UnitBudget (negative (ric D)) C) (hs : SampledANCC Γ (ric D))
    (hgen : ∃ t, D t ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ T, L ≤ T → ∀ B, ¬ Beam T B D := by
  by_contra! h
  obtain ⟨x, hx⟩ := hgen
  apply hx
  refine finite_beam_zeroL1 hn hD hΓ hu hs ?_ x
  intro L hl
  obtain ⟨T, hl', B, ho⟩ := h (L+1) (by linarith)
  exact ⟨T, by linarith, B, ho⟩

def FixedWindowL1 (n : ℕ) (Γ : ℝ → ℝ → Prop) : Prop :=
  ∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
    (∃ C, UnitBudget (negative (ric D)) C) → SampledANCC Γ (ric D) → (∃ t, D t ≠ 0) →
    ∃ L : ℝ, 0 < L ∧ ∀ a, a < -L → ∃ s ∈ Icc (-L) L, Conjugate D a s

theorem fixed_windowL1 (hn : 0 < n) (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s)) :
    FixedWindowL1 n Γ := by
  intro D hD hsym hu hs hgen
  obtain ⟨L, hL, hr⟩ := finite_obstructionL1 hn hD hΓ hu hs hgen
  refine ⟨L, hL, ?_⟩
  intro a ha
  obtain ⟨J, V, h⟩ := exists_vertex hD (by linarith : a ≤ L)
  have he : ∃ t ∈ Icc (-L) L, (J t).det = 0 := by
    by_contra! hreg
    exact hr L le_rfl _ (h.beam hsym ha.le le_rfl hreg)
  obtain ⟨t, ht, hzero⟩ := he
  exact ⟨t, ht, h.conjugate (ha.trans_le ht.1) ht.2 hzero⟩

#print axioms fixed_windowL1
end Gravity.Parallel
