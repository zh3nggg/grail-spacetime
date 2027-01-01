import Gpt.GravityEnergyPlane
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
The finite part is an honest positive semidefinite quadratic form
with a minus sign. Polarization of sharp primitive limits determines
its mixed terms and hence the whole compression.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {x y : Vec n}

def Profile (q : Vec n → EReal) (F : Plane n) (A : Mat n) : Prop :=
  A.PosSemidef ∧ (∀ x ∈ F, q x = ((-(x ⬝ᵥ (A *ᵥ x)) : ℝ) : EReal)) ∧
    ∀ x, x ∉ F → q x = ⊥

def mixedCost (D : ℝ → Mat n) (x y : Vec n) :=
  ((canonical D x).toReal + (canonical D y).toReal - (canonical D (x+y)).toReal) / 2

theorem WholeBeam.toReal_limit (h : WholeBeam B D) (hD : Continuous D)
    (hx : x ∈ energyPlane h) :
    Tendsto (fun p : ℝ × ℝ => x ⬝ᵥ (mCut D p.1 p.2 *ᵥ x)) (affineEnd ×ˢ affineEnd)
      (𝓝 (canonical D x).toReal) := by
  have he : canonical D x ≠ ⊤ := by
    rw [h.canonical_eq hD x]
    exact (lt_of_le_of_lt (deficit_nonpos _) EReal.zero_lt_top).ne
  have hh : Tendsto (projectedCut D x) (affineEnd ×ˢ affineEnd) (𝓝 (canonical D x)) := by
    rw [h.canonical_eq hD x]
    exact h.direction_limit hD x
  simpa only [Function.comp_def,projectedCut,EReal.toReal_coe] using
    (EReal.tendsto_toReal he ((mem_energyPlane h hD x).mp hx).ne').comp hh

theorem WholeBeam.mixed_limit (h : WholeBeam B D) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (hx : x ∈ energyPlane h) (hy : y ∈ energyPlane h) :
    Tendsto (fun p : ℝ × ℝ => -(x ⬝ᵥ (mCut D p.1 p.2 *ᵥ y))) (affineEnd ×ˢ affineEnd)
      (𝓝 (mixedCost D x y)) := by
  have h₁ := h.toReal_limit hD hx
  have h₂ := h.toReal_limit hD hy
  have h₃ := h.toReal_limit hD ((energyPlane h).add_mem hx hy)
  refine (((h₁.add h₂).sub h₃).div_const 2).congr' (Eventually.of_forall fun p => ?_)
  have he : y ⬝ᵥ (mCut D p.1 p.2 *ᵥ x) = x ⬝ᵥ (mCut D p.1 p.2 *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec y (mCut D p.1 p.2), ← Matrix.mulVec_transpose,
      (mCut_hermitian hD hs p.1 p.2).isSymm.eq, dotProduct_comm]
  rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,he]
  ring

def compressedCost (D : ℝ → Mat n) (P : Mat n) : Mat n :=
  Matrix.of fun i j => mixedCost D (P.col i) (P.col j)

theorem compressed_symm (D : ℝ → Mat n) (P : Mat n) :
    (compressedCost D P).IsSymm := by
  ext i j
  simp only [compressedCost, Matrix.transpose_apply, Matrix.of_apply, mixedCost]
  rw [add_comm (P.col j), add_comm (canonical D (P.col j)).toReal]

theorem WholeBeam.compressed_limit (h : WholeBeam B D) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (P : Mat n) (hP : ∀ j, P.col j ∈ energyPlane h)
    (x : Vec n) :
    Tendsto (fun p : ℝ × ℝ => -((P *ᵥ x) ⬝ᵥ (mCut D p.1 p.2 *ᵥ (P *ᵥ x))))
      (affineEnd ×ˢ affineEnd) (𝓝 (x ⬝ᵥ (compressedCost D P *ᵥ x))) := by
  have hh : Tendsto (fun p : ℝ × ℝ => x ⬝ᵥ ((-(Pᵀ * mCut D p.1 p.2 * P)) *ᵥ x))
      (affineEnd ×ˢ affineEnd) (𝓝 (x ⬝ᵥ (compressedCost D P *ᵥ x))) := by
    simp only [Matrix.mulVec,dotProduct]
    refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
    refine tendsto_finsetSum _ fun j _ => Tendsto.mul ?_ tendsto_const_nhds
    simp only [Matrix.neg_apply,energy_congruence,compressedCost,Matrix.of_apply]
    exact h.mixed_limit hD hs (hP i) (hP j)
  refine hh.congr' (Eventually.of_forall fun p => ?_)
  rw [Matrix.neg_mulVec,dotProduct_neg,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Pᵀ,Matrix.vecMul_transpose]

theorem WholeBeam.represent (h : WholeBeam B D) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) :
    ∃ A : Mat n, Profile (canonical D) (energyPlane h) A := by
  obtain ⟨T,ht⟩ := (energyPlane h).exists_isCompl
  let P := LinearMap.toMatrix' ((energyPlane h).projection T ht)
  have he : ∀ x ∈ energyPlane h, P *ᵥ x = x := by
    intro x hx
    unfold P
    rw [LinearMap.toMatrix'_mulVec,Submodule.projection_apply_of_mem_left ht hx]
  have hp : ∀ x, P *ᵥ x ∈ energyPlane h := by
    intro x
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem ht x
  have hc : ∀ j, P.col j ∈ energyPlane h := fun j => by
    simpa [Matrix.mulVec_single] using hp (Pi.single j 1)
  have hq (x : Vec n) : canonical D (P *ᵥ x) = ((-(x ⬝ᵥ (compressedCost D P *ᵥ x)) : ℝ) : EReal) := by
    have hh := (h.compressed_limit hD hs P hc x).neg
    have hl := h.direction_limit hD (P *ᵥ x)
    rw [h.canonical_eq hD]
    apply tendsto_nhds_unique hl
    simpa only [Function.comp_def,neg_neg,projectedCut] using!
      (EReal.tendsto_coe.mpr hh)
  refine ⟨compressedCost D P,?_,fun x hx => by simpa [he x hx] using hq x,?_⟩
  · have hm : (compressedCost D P).IsHermitian := by
      change (compressedCost D P)ᴴ = _
      simp [(compressed_symm D P).eq]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hm
    intro x
    rw [star_trivial, ← neg_nonpos]
    have hn : canonical D (P *ᵥ x) ≤ 0 := by
      rw [h.canonical_eq hD]
      exact deficit_nonpos _
    rw [hq] at hn
    simpa using hn
  · intro x hx
    exact bot_unique (le_of_not_gt (fun hn => hx ((mem_energyPlane h hD x).mpr hn)))

end Gravity.Parallel
