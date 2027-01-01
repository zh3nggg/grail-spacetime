import Gpt.GravityObservation

/-!
One entry point for the geometric profile, the coarsest universal
filter, the sharp lower-envelope test and the simultaneous extreme
counterexamples. The model class uses an actual metric and affine
curvature, not a hypothesized Riccati chart.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

theorem classification {n : ℕ} (hn : 0 < n) :
    (∀ D : ℝ → Mat n, Observed D ↔
      ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ ∀ a b, ¬ Conjugate D a b) ∧
    (∀ D : ℝ → Mat n, ∀ h : Observed D,
      ∃ (F : Parallel.Plane n) (A : Mat n),
        common D ≤ F ∧ Profile (canonical D) F A ∧
        (∀ x, Tendsto (projectedCut D x) (affineEnd ×ˢ affineEnd) (𝓝 (canonical D x))) ∧
        (∀ x, canonical D x = 0 ↔ x ∈ common D) ∧
        ∀ j, Tendsto (h.read j) (affineEnd ×ˢ affineEnd) (𝓝 (h.level j)) ∧
          h.level j ≤ 0 ∧
          (h.level j = 0 ↔ j.val + 1 ≤ finrank ℝ (common D)) ∧
          (⊥ < h.level j ↔ j.val + 1 ≤ finrank ℝ F) ∧
          ∀ c : ℝ, (c : EReal) ≤ h.level j ↔
            ∃ S : Parallel.Plane n, j.val+1 ≤ finrank ℝ S ∧
              ∀ x ∈ S, ((c * (x ⬝ᵥ x) : ℝ) : EReal) ≤ canonical D x) ∧
    (∀ q : Vec n → EReal,
      (∃ D : ℝ → Mat n, Observed D ∧
        ∀ x, Tendsto (projectedCut D x) (affineEnd ×ˢ affineEnd) (𝓝 (q x))) ↔
        ∃ F A, Profile q F A) ∧
    (∀ K F : Parallel.Plane n, K ≤ F →
      ∃ D : ℝ → Mat n, Observed D ∧ common D = K ∧
        ∀ x, x ∈ F ↔ ⊥ < canonical D x) ∧
    (∀ (j : Fin (Fintype.card (Fin n))) (L : Filter (ℝ × ℝ)),
      (∀ D : ℝ → Mat n, ∀ h : Observed D, Tendsto (h.read j) L (𝓝 (h.level j))) ↔
        L ≤ affineEnd ×ˢ affineEnd) ∧
    (∀ (j : Fin (Fintype.card (Fin n))) (Γ : ℝ → ℝ → Prop),
      (∀ D : ℝ → Mat n, ∀ h : Observed D, liminf (h.read j) (cutFilter Γ) ≤ h.level j) ↔
        ∀ r, ¬ ClosedStrip (Tail Γ r)) ∧
    (∀ Γ : ℝ → ℝ → Prop, Cofinal Γ → ∀ ε : ℝ, 0 < ε →
      ∃ (D : ℝ → Mat n) (h : Observed D), common D = ⊥ ∧ ScalarExcursions Γ D ∧
        ∃ q : EReal, ((-ε:ℝ) : EReal) < q ∧ q < 0 ∧ ∀ j, h.level j = q ∧
          liminf (h.read j) (cutFilter Γ) = ⊥ ∧ limsup (h.read j) (cutFilter Γ) = ⊤) :=
  ⟨observed_iff,fun _ h => h.data,observed_profiles,observed_flags,
    fun j _ => observed_filter j,fun j _ => observed_raw j,fun _ h _ he => observed_extremes hn h he⟩

end Gravity.Plane
