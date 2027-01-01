import Gpt.GravityDirectional
import Gpt.GravityAuditKernel
import Gpt.GravityAuditBound
import Gpt.GravitySpectralFocus
import Mathlib.Analysis.Real.Sqrt

/-!
The shared kernel is the exact degeneracy for the weak spectral
condition. Local Riccati energies acquire a common positive-definite
lower bound on one fixed compact interval when this kernel is zero.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem lower_of_unit {e : ℝ} {M : Mat n}
    (hu : ∀ x : Fin n → ℝ, x ⬝ᵥ x = 1 → e ≤ x ⬝ᵥ (M *ᵥ x)) : Lower e M := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let r := Real.sqrt (x ⬝ᵥ x)
  have hr : 0 < r := Real.sqrt_pos.mpr (self_pos hx)
  have hsq : r * r = x ⬝ᵥ x := Real.mul_self_sqrt (self_nonneg x)
  have hn : (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hsq]
    field_simp
  have hh := hu _ hn
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hh
  rw [← hsq]
  field_simp at hh
  linarith

theorem NoKernel.core (hk : NoKernel D) (hD : Continuous D) :
    ∃ a e : ℝ, 0 < a ∧ 0 < e ∧
      ∀ L, a+1 ≤ L → ∀ B, Beam L B D → Lower e (mEnergy B a) := by
  obtain ⟨a, c, r, ha, hc, hr, hw⟩ := hk.window hD
  obtain ⟨C, hC, bound⟩ := beam_bound hD a
  refine ⟨a, charge c r / (1 + C/c), ha,
    div_pos (charge_pos hc hr) (by positivity), ?_⟩
  intro L hL B hb
  apply lower_of_unit
  intro x hx
  obtain ⟨i, t, ht, ht', hh⟩ := hw x hx
  exact hb.charge_lower ha.le (by linarith) hc hC hr (bound hL hb) i ht ht' hh

theorem spectral_weak_focus (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (hw : SpectralWeak Γ D) (hk : NoKernel D) :
    Target D := by
  apply target_of_not_long hD hs
  intro hl
  obtain ⟨a, e, ha, he, hb⟩ := hk.core hD
  obtain ⟨r, hr⟩ := hw (e/2) (by linarith)
  have hh : ∀ K : ℝ, ∃ L, K ≤ L ∧ ∃ B, Beam L B D ∧ Lower e (mEnergy B a) := by
    intro K
    obtain ⟨L, hL, B, ho⟩ := hl (max K (a+1))
    obtain ⟨hh, ht⟩ := max_le_iff.mp hL
    exact ⟨L, hh, B, ho, hb L ht B ho⟩
  apply hΓ (max r (a+1))
  refine finite_spectral_strip hD ha.le (show 0 < e/8 by linarith) hh ?_
  rwa [show 4*(e/8)-e = -(e/2) by ring]

end Gravity.Parallel
