import Gpt.GravityAuditSpectral
import Gpt.GravityBand
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Comparison with the literal greatest eigenvalue, in the nonincreasing
ordering of Mathlib's Hermitian spectrum. No continuity of eigenvectors.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix
open scoped Matrix.Norms.Operator

variable {n : ℕ} {M : Mat n} {c : ℝ}

def largest (hn : 0 < n) (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨0, by simpa using hn⟩

theorem MatrixHigh.eigen (hM : M.IsHermitian) (h : MatrixHigh c M) :
    ∃ z ∈ spectrum ℝ M, c ≤ z := by
  let Z : Mat n := c • (1 : Mat n) - M
  have hZ : Z.IsHermitian := by
    change Zᴴ = Z
    simp [Z, hM.isSymm.eq]
  have hne : ¬ Z.PosDef := by
    obtain ⟨x, hx, he⟩ := h
    intro hp
    have hh := hp.dotProduct_mulVec_pos hx
    unfold Z at hh
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hh
    linarith
  obtain ⟨i, hi⟩ := not_forall.mp (mt hZ.posDef_iff_eigenvalues_pos.mpr hne)
  let x := (hZ.eigenvectorBasis i).ofLp
  have hx : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| hZ.eigenvectorBasis.orthonormal.ne_zero i
  have hw : M *ᵥ x = (c - hZ.eigenvalues i) • x := by
    have he : Z *ᵥ x = hZ.eigenvalues i • x := hZ.mulVec_eigenvectorBasis i
    unfold Z at he
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    rw [sub_smul, ← he, sub_sub_cancel]
  refine ⟨c - hZ.eigenvalues i, ?_, by linarith⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hw, sub_self]⟩

theorem matrixHigh_iff_largest (hn : 0 < n) (hM : M.IsHermitian) :
    MatrixHigh c M ↔ c ≤ largest hn hM := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := h.eigen hM
    rw [hM.spectrum_real_eq_range_eigenvalues] at hz
    obtain ⟨i, rfl⟩ := hz
    exact he.trans (hM.eigenvalues₀_antitone (show
      (⟨0, by simpa using hn⟩ : Fin (Fintype.card (Fin n))) ≤
        (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i from Nat.zero_le _))
  · intro h
    let j : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    let i := e j
    have he : hM.eigenvalues i = largest hn hM := congrArg hM.eigenvalues₀ (e.symm_apply_apply j)
    let x := (hM.eigenvectorBasis i).ofLp
    have hx : x ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 <| hM.eigenvectorBasis.orthonormal.ne_zero i
    refine ⟨x, hx, ?_⟩
    rw [show M *ᵥ x = hM.eigenvalues i • x from hM.mulVec_eigenvectorBasis i, he,
      dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h (self_nonneg x)

end Gravity.Parallel
