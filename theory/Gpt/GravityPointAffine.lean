import Gpt.GravityPointMirror
import Gpt.GravityAuditFlag
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
The uniform condition on sampling positions is exactly full
affine span. A set of at most n positions always admits a pair
of indistinguishable events in the flat example, while n+1
positions suffice if chosen affinely independent.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter AffineSubspace
open scoped Matrix.Norms.Operator Topology Pointwise

variable {n : ℕ} {S : Set (FieldVec n)}

theorem FullSites.span (h : FullSites S) : vectorSpan ℝ S = ⊤ := by
  obtain ⟨P,hs,hk⟩ := symmetric_kernel (vectorSpan ℝ S)
  apply top_unique
  intro x _
  apply (hk x).mp
  apply h.2
  intro y hy z hz
  have hh : P *ᵥ (y-z) = 0 := (hk (y-z)).mpr (vsub_mem_vectorSpan ℝ hy hz)
  rw [symm_dot hs,hh,zero_dotProduct]

theorem fullSites_iff_affineSpan (S : Set (FieldVec n)) :
    FullSites S ↔ affineSpan ℝ S = ⊤ := by
  constructor
  · intro h
    exact (affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (FieldVec n)
      (FieldVec n) h.1).mpr h.span
  · intro h
    have hh := vectorSpan_eq_top_of_affineSpan_eq_top ℝ (FieldVec n) (FieldVec n) h
    refine ⟨nonempty_of_affineSpan_eq_top ℝ (FieldVec n) (FieldVec n) h,?_⟩
    intro z hz
    let L : FieldVec n →ₗ[ℝ] ℝ := {
      toFun := fun x => x ⬝ᵥ z
      map_add' := fun x y => add_dotProduct x y z
      map_smul' := fun c x => smul_dotProduct c x z }
    have hi : vectorSpan ℝ S ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact hz x hx y hy
    rw [hh] at hi
    exact dotProduct_self_eq_zero.mp (show z ⬝ᵥ z = 0 from hi (Submodule.mem_top))

theorem uniform_identification (S : Set (FieldVec n)) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      Function.Injective (pastSample D S)) ↔ affineSpan ℝ S = ⊤ :=
  (universal_past_iff S).trans (fullSites_iff_affineSpan S)

theorem too_few_sites (h : S.encard ≤ n) : ¬ Function.Injective (pastSample 0 S) := by
  rw [flat_past_injective_iff,fullSites_iff_affineSpan]
  have hh : S.encard ≤ Module.finrank ℝ (FieldVec n) := by
    simpa [FieldVec,Module.finrank_pi] using h
  simpa using affineSpan_image_ne_top_of_encard_le_finrank ℝ hh id

end Gravity.Plane
