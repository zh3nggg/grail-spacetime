import Gpt.GravityFocus
import Gpt.GravityAuditHalfLine

/-!
Sharp per-path form of the divergent weight in Zhang–Zhou
(arXiv:2608.29556v4, Eq. 54), stated for vector screen conjugacy.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ} {U V : ℝ → ℝ}

theorem half_path_focus_iff (hn : 0 < n)
    (hU : ContDiffOn ℝ 1 U (Ici 0)) (hV : ContDiffOn ℝ 1 V (Ici 0))
    (pU : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin U (Ici 0) s)
    (pV : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin V (Ici 0) s)
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, -ε ≤ cut (ric D) (U s) (V s)) →
      (∃ t, D t ≠ 0) →
      ∃ L : ℝ, 0 < L ∧ ∀ a, a < -L → ∃ t ∈ Icc (-L) L, Conjugate D a t) ↔
      (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (halfWeight U V s)) = ⊤ := by
  simp_rw [← path_sampled_iff (half_monotone hU pU) eU eV]
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  exact (fixed_window_iff hn).trans (((detects_iff hm).symm).trans
    (half_path_detects_iff_lintegral hm hU hV pU pV eU eV))

end Gravity.Parallel
