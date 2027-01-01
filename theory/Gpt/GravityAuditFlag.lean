import Gpt.GravityAuditKernelModel
import Mathlib.Analysis.Matrix.Order

/-!
Prescribing a kernel and extending a quadratic form defined on a
subspace. The projection used for extension need not be orthogonal.
Its transpose in the congruence guarantees symmetry of the extension.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder

variable {n : ℕ}

theorem symmetric_kernel (S : Plane n) :
    ∃ P : Mat n, P.IsSymm ∧ ∀ x : Vec n, P *ᵥ x = 0 ↔ x ∈ S := by
  obtain ⟨P,hs,_,he,_⟩ := realize_common S
  refine ⟨P,hs,?_⟩
  intro x
  rw [← he]
  change P *ᵥ x = 0 ↔ ∀ _ : ℝ, P *ᵥ x = 0
  exact ⟨fun h _ => h,fun h => h 0⟩

theorem psd_symmetric_square (M : Mat n) (hm : M.PosSemidef) :
    ∃ P : Mat n, P.IsSymm ∧ ∀ x : Vec n,
      (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  let P := CFC.sqrt M
  have hs : P.IsSymm := (CFC.sqrt_nonneg M).posSemidef.isHermitian.isSymm
  have he : P * P = M := CFC.sqrt_mul_sqrt_self M hm.nonneg
  refine ⟨P,hs,fun x => ?_⟩
  have h : x ⬝ᵥ ((P * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x P,
      ← Matrix.mulVec_transpose,hs.eq]
  exact h.symm.trans (by rw [he])

private theorem compress_form (T M : Mat n) (x y : Vec n) :
    x ⬝ᵥ ((Tᵀ * M * T) *ᵥ y) = (T *ᵥ x) ⬝ᵥ (M *ᵥ (T *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Tᵀ,Matrix.vecMul_transpose]

theorem psd_extension_pair (F : Plane n) (M : Mat n) (hs : M.IsSymm)
    (hp : ∀ x ∈ F, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    ∃ A : Mat n, A.PosSemidef ∧
      ∀ x ∈ F, ∀ y ∈ F, x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (M *ᵥ y) := by
  obtain ⟨S,hS⟩ := F.exists_isCompl
  let T := LinearMap.toMatrix' (F.projection S hS)
  have he (x : Vec n) (hx : x ∈ F) : T *ᵥ x = x := by
    unfold T
    rw [LinearMap.toMatrix'_mulVec,Submodule.projection_apply_of_mem_left hS hx]
  have hi (x : Vec n) : T *ᵥ x ∈ F := by
    unfold T
    rw [LinearMap.toMatrix'_mulVec]
    exact (F.projectionOnto S hS x).property
  refine ⟨Tᵀ * M * T, ?_, ?_⟩
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · have h : (Tᵀ * M * T)ᵀ = Tᵀ * M * T := by
        rw [transpose_mul,transpose_mul,transpose_transpose,hs.eq,Matrix.mul_assoc]
      change (Tᵀ * M * T)ᴴ = _
      simpa using h
    · intro x
      rw [star_trivial,compress_form]
      exact hp _ (hi x)
  · intro x hx y hy
    rw [compress_form,he x hx,he y hy]

theorem psd_extension (F : Plane n) (M : Mat n) (hs : M.IsSymm)
    (hp : ∀ x ∈ F, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    ∃ A : Mat n, A.PosSemidef ∧ ∀ x ∈ F, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  obtain ⟨A,hA,h⟩ := psd_extension_pair F M hs hp
  exact ⟨A,hA,fun x hx => h x hx x hx⟩

theorem square_extension (F : Plane n) (M : Mat n) (hs : M.IsSymm)
    (hp : ∀ x ∈ F, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    ∃ P : Mat n, P.IsSymm ∧ ∀ x ∈ F,
      (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  obtain ⟨A,hA,h⟩ := psd_extension F M hs hp
  obtain ⟨P,hP,he⟩ := psd_symmetric_square A hA
  exact ⟨P,hP,fun x hx => (he x).trans (h x hx)⟩

end Gravity.Parallel
