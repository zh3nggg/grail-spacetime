import Gpt.GravityDosly
import Gpt.GravitySpectralSharp

/-!
Comparison in terms of actual maximum eigenvalues, including the
boundary case of a zero two-sided lower limit without conjugacy.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem spectral_positive_iff_largest (hn : 0 < n) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) :
    SpectralPositive Γ D ↔ ∃ r c : ℝ, 0 < c ∧
      ∀ u v, Tail Γ r u v → c ≤ largest hn (mCut_hermitian hD hs u v) := by
  simp only [SpectralPositive, matrixHigh_iff_largest hn (mCut_hermitian hD hs _ _)]

theorem spectral_weak_iff_largest (hn : 0 < n) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) :
    SpectralWeak Γ D ↔ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ,
      ∀ u v, Tail Γ r u v → -ε ≤ largest hn (mCut_hermitian hD hs u v) := by
  simp only [SpectralWeak, matrixHigh_iff_largest hn (mCut_hermitian hD hs _ _)]

theorem nonnegative_window (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : 0 ≤ twoEnded hn hD hs) (hk : NoKernel D) : Target D :=
  spectral_weak_focus independent_no_strip hD hs ((twoEnded_nonneg_iff hn hD hs).mp h) hk

theorem twoEnded_boundary (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    twoEnded hn hD hs ≤ 0 ∧
    (twoEnded hn hD hs = 0 ↔ ¬ NoKernel D) ∧ (twoEnded hn hD hs < 0 ↔ NoKernel D) := by
  have ht : twoEnded hn hD hs ≤ 0 := by
    by_contra! h
    obtain ⟨a, b, hab⟩ := dosly_conjugate hn hD hs h
    exact ha a b hab
  have hk := (twoEnded_nonneg_iff hn hD hs).trans (weak_iff_kernel independent_no_strip hD hs ha)
  exact ⟨ht, ⟨fun h => hk.mp h.ge, fun h => le_antisymm ht (hk.mpr h)⟩, by
    rw [← not_le, hk, not_not]⟩

/-- Uniform negative definiteness away from two finite endpoint sets
whenever the common kernel is zero and there is no conjugate pair. -/
theorem negative_outside_strips (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hk : NoKernel D) :
    ∃ r δ : ℝ, 0 < δ ∧ ClosedStrip (Tail
      (fun u v => MatrixHigh (-δ) (mCut D u v)) r) := by
  by_contra! h
  obtain ⟨a, e, hp, hn, hb⟩ := hk.core hD
  have hl : Long D := by
    by_contra h'
    obtain ⟨x, y, hh⟩ := (target_of_not_long hD hs h').exists_pair
    exact ha x y hh
  have hh : ∀ K : ℝ, ∃ L, K ≤ L ∧ ∃ B, Beam L B D ∧ Lower e (mEnergy B a) := by
    intro K
    obtain ⟨L, hL, B, ho⟩ := hl (max K (a+1))
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hL
    exact ⟨L, h₁, B, ho, hb L h₂ B ho⟩
  apply h (max 0 (a+1)) (e/2) (by linarith)
  refine finite_spectral_strip hD hp.le (show 0 < e/8 by linarith) hh ?_
  rw [show 4*(e/8)-e = -(e/2) by ring]
  exact fun _ _ ht => ht.1

end Gravity.Parallel
