import Gpt.GravityParallel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Fin

/-!
Finite-dimensional Courant-Fischer characterization in the order of
Mathlib's sorted real eigenvalues of a Hermitian matrix. The coordinates
used to certify dimensions and Rayleigh bounds come from one orthonormal
eigenbasis at a time.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module
open scoped Matrix.Norms.Operator

variable {n : ℕ} {M : Mat n} {c : ℝ}

def KHigh (k : ℕ) (c : ℝ) (M : Mat n) : Prop :=
  ∃ S : Submodule ℝ (Fin n → ℝ), k ≤ Module.finrank ℝ S ∧
    ∀ x ∈ S, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)

private abbrev Idx (n : ℕ) := Fin (Fintype.card (Fin n))

private def coords (hM : M.IsHermitian) : (Fin n → ℝ) →ₗ[ℝ] (Idx n → ℝ) where
  toFun x := (((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    finrank_euclideanSpace).repr (WithLp.toLp 2 x)).ofLp
  map_add' x y := by simp
  map_smul' c x := by simp

private theorem coords_inner (hM : M.IsHermitian) (x y : Fin n → ℝ) :
    (coords hM x) ⬝ᵥ (coords hM y) = x ⬝ᵥ y := by
  let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
    finrank_euclideanSpace
  have hh := e.repr.inner_map_map (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp] using! hh

private theorem coords_apply (hM : M.IsHermitian) (x : Fin n → ℝ) (i : Idx n) :
    coords hM (M *ᵥ x) i = hM.eigenvalues₀ i * coords hM x i := by
  have hh := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis_apply_self_apply
    finrank_euclideanSpace (WithLp.toLp 2 x) i
  exact hh

private def pick (hM : M.IsHermitian) (s : Set (Idx n)) :
    (Fin n → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun x i := coords hM x i
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

private theorem score (hM : M.IsHermitian) (x : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, hM.eigenvalues₀ i * (coords hM x i)^2 := by
  rw [← coords_inner hM x (M *ᵥ x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coords_apply]
  ring

private theorem norm_score (hM : M.IsHermitian) (x : Fin n → ℝ) (r : ℝ) :
    r * (x ⬝ᵥ x) = ∑ i, r * (coords hM x i)^2 := by
  rw [← coords_inner hM x x, dotProduct, Finset.mul_sum]
  simp only [sq]

theorem kHigh_iff_eigenvalue (hM : M.IsHermitian) (j : Fin (Fintype.card (Fin n))) :
    KHigh (j.val+1) c M ↔ c ≤ hM.eigenvalues₀ j := by
  constructor
  · rintro ⟨S,hS,h⟩
    let T := (pick hM (Set.Iio j)).comp S.subtype
    have hdim : finrank ℝ (Set.Iio j → ℝ) < finrank ℝ S := by
      rw [finrank_pi, Fintype.card_Iio, Fin.card_Iio]
      exact hS
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hdim)
    have hne : (x : Fin n → ℝ) ≠ 0 := Submodule.coe_eq_zero.ne.mpr hn
    have hpos : 0 < (x : Fin n → ℝ) ⬝ᵥ (x : Fin n → ℝ) := by
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x.val i))
        (Ne.symm (dotProduct_self_eq_zero.ne.mpr hne))
    apply (mul_le_mul_iff_left₀ hpos).mp
    refine (h x x.property).trans ?_
    rw [score hM, norm_score hM]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge i j with hi | hi
    · have hzero : coords hM x i = 0 := congrFun (LinearMap.mem_ker.mp hx)
        (⟨i,hi⟩ : Set.Iio j)
      simp [hzero]
    exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone hi) (sq_nonneg _)
  · intro hc
    let T := pick hM (Set.Ioi j)
    refine ⟨T.ker, ?_, ?_⟩
    · have hn := T.finrank_range_add_finrank_ker
      have hb := T.range.finrank_le
      rw [finrank_pi] at hn
      rw [finrank_pi, Fintype.card_Ioi, Fin.card_Ioi] at hb
      have hj := j.isLt
      omega
    · intro x hx
      rw [score hM, norm_score hM]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases le_or_gt i j with hi | hi
      · exact mul_le_mul_of_nonneg_right (hc.trans (hM.eigenvalues₀_antitone hi)) (sq_nonneg _)
      have hzero : coords hM x i = 0 := congrFun (LinearMap.mem_ker.mp hx)
        (⟨i,hi⟩ : Set.Ioi j)
      simp [hzero]

end Gravity.Parallel

