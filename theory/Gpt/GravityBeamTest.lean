import Gpt.GravityParallel
import Gpt.GravityProbeTest

/-!
The obstruction is local in aperture but matrix-valued in curvature.
Trace-free tidal shear is detected too.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem finite_beam_zero (hn : 0 < n) (hD : Continuous D)
    (hΓ : ∀ s, ¬ ClosedStrip (Tail Γ s)) (hs : SampledANCC Γ (ric D))
    (hb : ∀ L : ℝ, 0 ≤ L → ∃ T, L ≤ T ∧ ∃ B, Beam T B D) :
    ∀ x, D x = 0 := by
  intro x
  ext i j
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := finite_test_of_no_strip hm hΓ
  have hc : Continuous (fun t => D t i j) :=
    (eval i j).continuous_of_finiteDimensional.comp hD
  apply ht.probe_zero hm (ric_cont hD) hs hc _ x
  intro L hL
  obtain ⟨T, hl, B, ho⟩ := hb L hL
  exact ⟨T, hl, _, _, _, ho.slab hn hD, ho.probe hn i j⟩

theorem finite_obstruction (hn : 0 < n) (hD : Continuous D)
    (hΓ : ∀ s, ¬ ClosedStrip (Tail Γ s)) (hs : SampledANCC Γ (ric D))
    (hgen : ∃ t, D t ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ T, L ≤ T → ∀ B, ¬ Beam T B D := by
  by_contra! h
  obtain ⟨x, hx⟩ := hgen
  apply hx
  refine finite_beam_zero hn hD hΓ hs ?_ x
  intro L hl
  obtain ⟨T, hl', B, ho⟩ := h (L+1) (by linarith)
  exact ⟨T, by linarith, B, ho⟩

end Gravity.Parallel
