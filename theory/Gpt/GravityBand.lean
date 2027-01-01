import Gpt.GravityParallel
import Gpt.GravityPatch
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
Symmetric endpoint neighborhoods that control *all* Rayleigh quotients
of a continuous matrix primitive. No uniform bound on the derivative
or on the matrix entries at infinity is assumed.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {d : ℝ} {M : Mat n} {F : ℝ → Mat n} {x : Fin n → ℝ}

def amplitude (M : Mat n) : ℝ := ∑ i, ∑ j, |M i j|

theorem self_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem self_pos (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (self_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

theorem pair_le_self (x : Fin n → ℝ) (i j : Fin n) : |x i * x j| ≤ x ⬝ᵥ x := by
  have he : ∀ k, x k * x k ≤ x ⬝ᵥ x := fun k =>
    Finset.single_le_sum (f := fun z => x z * x z)
      (fun z _ => mul_self_nonneg (x z)) (Finset.mem_univ k)
  rw [abs_le]
  constructor <;> nlinarith [he i, he j, sq_nonneg (x i + x j), sq_nonneg (x i - x j)]

theorem form_bound (M : Mat n) (x : Fin n → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ amplitude M * (x ⬝ᵥ x) := by
  rw [show x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * (M i j * x j) by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]]
  unfold amplitude
  simp_rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show x i * (M i j * x j) = M i j * (x i * x j) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (pair_le_self x i j) (abs_nonneg _)

theorem amplitude_cont (hF : Continuous F) :
    Continuous (fun t => amplitude (F t)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((eval i j).continuous_of_finiteDimensional.comp hF).abs

def band (F : ℝ → Mat n) (d t : ℝ) :=
  {s | |s - t| < 1 ∧ amplitude (F s - F t) < d}

theorem band_neighborhoods (hF : Continuous F) (hd : 0 < d) :
    Neighborhoods (band F d) := by
  constructor
  · intro t
    exact (isOpen_lt (continuous_id'.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (amplitude_cont (hF.sub continuous_const)) continuous_const)
  · intro t
    simp [band, amplitude, hd]
  · rintro t s ⟨h1, h2⟩
    refine ⟨by rwa [abs_sub_comm], ?_⟩
    rw [← neg_sub, show ∀ A : Mat n, amplitude (-A) = amplitude A by
      intro A; simp [amplitude]]
    exact h2

theorem form_stability {s t : ℝ} (h : s ∈ band F d t) (x : Fin n → ℝ) :
    x ⬝ᵥ (F t *ᵥ x) - d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (F s *ᵥ x) := by
  have hh := (form_bound (F s - F t) x).trans
    (mul_le_mul_of_nonneg_right h.2.le (self_nonneg x))
  rw [sub_mulVec, dotProduct_sub, abs_le] at hh
  linarith

end Gravity.Parallel
