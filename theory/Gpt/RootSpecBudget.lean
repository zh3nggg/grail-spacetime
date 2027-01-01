import Gpt.RootRayleigh
import Gpt.RootTinyTidal

/-!
Sharp moving-direction criteria at the uniformly local L¹ endpoint.
The common kernel matters in the weak-sign formulation only.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C : ℝ}

theorem spectral_positive_L1 (hΓ : ∀ r, ¬ ThinStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (hu : DirectionBudget D C)
    (hpos : SpectralPositive Γ D) : Target D := by
  obtain ⟨r,c,hc,h⟩ := hpos
  have hh := lower_high_pairs hΓ hD hu h (show 0 < c/8 by linarith)
  apply spectral_positive_focus hh hD hs
  exact ⟨0,c-4*(c/8),by linarith,fun _ _ p => p.1⟩

theorem spectral_weak_L1 (hΓ : ∀ r, ¬ ThinStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (hu : DirectionBudget D C)
    (hw : SpectralWeak Γ D) (hk : NoKernel D) :
    Target D := by
  apply target_of_not_long hD hs
  intro hl
  obtain ⟨a,e,ha,he,hb⟩ := hk.core hD
  obtain ⟨r, hr⟩ := hw (e/4) (by linarith)
  have hn := lower_high_pairs hΓ hD hu hr (show 0 < e/16 by linarith)
  have hh : ∀ K : ℝ, ∃ L, K ≤ L ∧ ∃ B, Beam L B D ∧ Lower e (mEnergy B a) := by
    intro K
    obtain ⟨L, hL, B, ho⟩ := hl (max K (a+1))
    obtain ⟨hh, ht⟩ := max_le_iff.mp hL
    exact ⟨L, hh, B, ho, hb L ht B ho⟩
  apply hn (max 0 (a+1))
  refine finite_spectral_strip hD ha.le (show 0 < e/8 by linarith) hh ?_
  rw [show 4*(e/8)-e = -(e/4)-4*(e/16) by ring]
  exact fun _ _ h => h.1

theorem weak_L1_iff_kernel (hΓ : ∀ r, ¬ ThinStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (hu : DirectionBudget D C)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    SpectralWeak Γ D ↔ ¬ NoKernel D := by
  refine ⟨?_, weak_of_kernel hD⟩
  intro hw hk
  obtain ⟨a, b, hab⟩ := (spectral_weak_L1 hΓ hD hs hu hw hk).exists_pair
  exact ha a b hab

#print axioms spectral_positive_L1
#print axioms spectral_weak_L1
#print axioms weak_L1_iff_kernel
end Gravity.Parallel
