import Gpt.GravitySpectralBase
import Gpt.GravityAuditGlobal

/-!
Comparison in the original endpoint coordinates and an all-real
first-order solution. The eigenvalues indexed by Mathlib are
nonincreasing, so the largest has index zero.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n}

theorem interval_hermitian (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (a b : ℝ) :
    (∫ t in a..b, D t).IsHermitian := by
  simpa only [mCut, neg_neg] using mCut_hermitian hD hs (-a) b

theorem twoEnded_eq (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    twoEnded hn hD hs = liminf (fun p : ℝ × ℝ =>
      ((interval_hermitian hD hs p.1 p.2).eigenvalues₀ ⟨0, by simpa using hn⟩ : EReal))
      (atBot ×ˢ atTop) := by
  have aux {M N : Mat n} (h : M = N) (hm : M.IsHermitian) (hn' : N.IsHermitian) :
      largest hn hm = largest hn hn' := by cases h; rfl
  refine congrArg (fun f : ℝ × ℝ → EReal => liminf f (atBot ×ˢ atTop)) ?_
  funext p
  have he : mCut D (-p.1) p.2 = ∫ t in p.1..p.2, D t := by rw [mCut, neg_neg]
  exact congrArg (fun c : ℝ => (c : EReal)) (aux he (mCut_hermitian hD hs (-p.1) p.2)
    (interval_hermitian hD hs p.1 p.2))

theorem dosly_global (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : 0 < liminf (fun p : ℝ × ℝ =>
      ((interval_hermitian hD hs p.1 p.2).eigenvalues₀ ⟨0, by simpa using hn⟩ : EReal))
      (atBot ×ˢ atTop)) :
    ∃ a b, GlobalConjugate D a b := by
  obtain ⟨a,b,hab⟩ := dosly_conjugate hn hD hs (by rwa [twoEnded_eq])
  exact ⟨a,b,(conjugate_iff_global hD).mp hab⟩

theorem dosly_system (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : 0 < liminf (fun p : ℝ × ℝ =>
      ((interval_hermitian hD hs p.1 p.2).eigenvalues₀ ⟨0, by simpa using hn⟩ : EReal))
      (atBot ×ˢ atTop)) :
    ∃ a b, a < b ∧ ∃ y z : ℝ → Fin n → ℝ,
      (∀ t, HasDerivAt y (z t) t ∧ HasDerivAt z (-(D t *ᵥ y t)) t) ∧
        y a = 0 ∧ y b = 0 ∧ (y ≠ 0 ∨ z ≠ 0) := by
  obtain ⟨a,b,hab⟩ := dosly_global hn hD hs h
  exact ⟨a,b,(conjugate_iff_system hD).mp ((conjugate_iff_global hD).mpr hab)⟩

end Gravity.Parallel
