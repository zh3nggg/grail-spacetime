import Gpt.GravityRestricted
import Gpt.GravityAuditMinMax

/-!
The multiplicity of the shared kernel is measured by ordered
eigenvalues of two-ended integrals. The high subspace can change
with both endpoints. No convergence of any eigenspace is assumed.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set
open scoped Matrix.Norms.Operator

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

def KWeak (Γ : ℝ → ℝ → Prop) (k : ℕ) (D : ℝ → Mat n) :=
  ∀ ε : ℝ, 0 < ε → ∃ r, ∀ u v, Tail Γ r u v → KHigh k (-ε) (mCut D u v)

theorem normalized_in_both {S T : Plane n} (h : ¬ Disjoint S T) :
    ∃ x ∈ S, x ∈ T ∧ x ⬝ᵥ x = 1 := by
  rw [Submodule.disjoint_def] at h
  push Not at h
  obtain ⟨x, hx, hy, hn⟩ := h
  let r := Real.sqrt (x ⬝ᵥ x)
  have hr : 0 < r := Real.sqrt_pos.mpr (self_pos hn)
  have he : r*r = x ⬝ᵥ x := Real.mul_self_sqrt (self_nonneg x)
  refine ⟨r⁻¹ • x, S.smul_mem _ hx, T.smul_mem _ hy, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← he]
  field_simp

theorem KWeak.restricted (hw : KWeak Γ k D) {S : Plane n}
    (hc : IsCompl (common D) S) (hk : finrank ℝ (common D) < k) :
    RestrictedWeak Γ (unitPart S) D := by
  intro ε hε
  obtain ⟨r, hr⟩ := hw ε hε
  refine ⟨r, ?_⟩
  intro u v huv
  obtain ⟨T, ht, hd⟩ := hr u v huv
  have hn : ¬ Disjoint T S := by
    intro he
    have hh := Submodule.finrank_add_finrank_le_of_disjoint he
    rw [← Submodule.finrank_add_eq_of_isCompl hc] at hh
    exact (hk.trans_le ht).not_ge (Nat.le_of_add_le_add_right hh)
  obtain ⟨x, hx, hy, he⟩ := normalized_in_both hn
  exact ⟨x, ⟨hy, he⟩, he, by simpa only [he, mul_one] using hd x hx⟩

theorem multiplicity_focus (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (hw : KWeak Γ k D)
    (hk : finrank ℝ (common D) < k) : Target D := by
  obtain ⟨S, hS⟩ := (common D).exists_isCompl
  apply restricted_focus hΓ hD hs (compact_part S) (hw.restricted hS hk)
  intro x hx he
  have hz := Submodule.disjoint_def.mp hS.disjoint x he hx.1
  have hu := hx.2
  simp [hz] at hu

theorem multiplicity_iff (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b) :
    KWeak Γ k D ↔ k ≤ finrank ℝ (common D) := by
  constructor
  · intro h
    by_contra! hne
    obtain ⟨a,b,hab⟩ := (multiplicity_focus hΓ hD hs h hne).exists_pair
    exact ha a b hab
  · intro h ε hε
    refine ⟨0, fun u v _ => ⟨common D, h, ?_⟩⟩
    intro x hx
    rw [common_integral hD hx]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (self_nonneg x)

theorem sampled_eigenvalue_iff (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (j : Fin (Fintype.card (Fin n))) :
    (∀ ε : ℝ, 0 < ε → ∃ r, ∀ u v, Tail Γ r u v →
      -ε ≤ (mCut_hermitian hD hs u v).eigenvalues₀ j) ↔
      j.val + 1 ≤ finrank ℝ (common D) := by
  simp only [← kHigh_iff_eigenvalue (mCut_hermitian hD hs _ _) j]
  exact multiplicity_iff hΓ hD hs ha

theorem plane_iff (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (S : Plane n) :
    RestrictedWeak Γ (unitPart S) D ↔ ¬ Disjoint S (common D) := by
  rw [restricted_iff hΓ hD hs ha (compact_part S)]
  constructor
  · rintro ⟨x, hx, he, hk⟩ h
    have hz := Submodule.disjoint_def.mp h x hx.1 hk
    simp [hz] at he
  · intro h
    obtain ⟨x, hx, hk, hu⟩ := normalized_in_both h
    exact ⟨x, ⟨hx, hu⟩, hu, hk⟩

end Gravity.Parallel
