import Gpt.GravityProbe
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NoncommRing

/-!
Parallel, orthonormal, positive-dimensional screen. B is the
symmetric shape operator and D is the optical tidal matrix.
The trace is not required to vanish or to be sign-definite.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ} {M : Mat n}

theorem row_form (hs : M.IsSymm) (i j : Fin n) :
    (M * M) i j = ∑ k, M i k * M j k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [hs.apply j k]

theorem row_diag (hs : M.IsSymm) (i : Fin n) :
    (M * M) i i = ∑ k, M i k ^ 2 := by simp only [row_form hs, sq]

theorem diag_nonneg (hs : M.IsSymm) (i : Fin n) : 0 ≤ (M * M) i i := by
  rw [row_diag hs]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem row_le (hs : M.IsSymm) (i : Fin n) : (M * M) i i ≤ (M * M).trace :=
  Finset.single_le_sum (f := fun j => (M * M) j j)
    (fun j _ => diag_nonneg hs j) (Finset.mem_univ i)

theorem entry_le (hs : M.IsSymm) (i j : Fin n) : M i j ^ 2 ≤ (M * M) i i := by
  rw [row_diag hs]
  exact Finset.single_le_sum (f := fun k => M i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem quadratic_le (hs : M.IsSymm) (i j : Fin n) : |(M * M) i j| ≤ (M * M).trace := by
  have he : (M * M) i j ^ 2 ≤ (M * M) i i * (M * M) j j := by
    rw [row_form hs, row_diag hs, row_diag hs]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hn := (diag_nonneg hs i).trans (row_le hs i)
  have ht := he.trans (mul_le_mul (row_le hs i) (row_le hs j) (diag_nonneg hs j) hn)
  rw [← sq ((M * M).trace), sq_le_sq, abs_of_nonneg hn] at ht
  exact ht

theorem trace_bound (hs : M.IsSymm) : M.trace ^ 2 ≤ n * (M * M).trace := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1:ℝ)) (fun k => M k k)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => entry_le hs i i))
    (Nat.cast_nonneg _))

def eval (i j : Fin n) : Mat n →ₗ[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_deriv {F : ℝ → Mat n} {t : ℝ} (hd : HasDerivAt F M t) (i j : Fin n) :
    HasDerivAt (fun s => F s i j) (M i j) t :=
  (eval i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

theorem trace_deriv {F : ℝ → Mat n} {t : ℝ} (hd : HasDerivAt F M t) :
    HasDerivAt (fun s => (F s).trace) M.trace t :=
  (traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

def ric (D : ℝ → Mat n) (s : ℝ) := (D s).trace
def rate (B : ℝ → Mat n) (s : ℝ) := (B s).trace
def bulk (B : ℝ → Mat n) (s : ℝ) := (B s * B s).trace

def Beam (L : ℝ) (B D : ℝ → Mat n) : Prop :=
  ∀ t ∈ Icc (-L) L, (B t).IsSymm ∧ HasDerivAt B (-(B t * B t + D t)) t

variable {L : ℝ} {B D : ℝ → Mat n}

theorem ric_cont (hD : Continuous D) : Continuous (ric D) :=
  (traceLinearMap (Fin n) ℝ ℝ).continuous_of_finiteDimensional.comp hD

theorem Beam.slab (hn : 0 < n) (hD : Continuous D) (h : Beam L B D) :
    Slab n L (rate B) (bulk B) (ric D) := by
  refine ⟨by exact_mod_cast hn, ?_, (ric_cont hD).continuousOn,
    fun t ht => trace_bound (h t ht).1, ?_⟩
  · intro t ht
    have d := (h t ht).2
    exact (trace_deriv (d.fun_mul d)).continuousAt.continuousWithinAt
  · intro t ht
    have d := trace_deriv (h t ht).2
    rw [trace_neg, trace_add, add_comm] at d
    exact d

theorem Beam.probe (hn : 0 < n) (h : Beam L B D) (i j : Fin n) :
    Probe n L (bulk B) (fun t => B t i j) (fun t => D t i j) := by
  intro t ht
  obtain ⟨hs, hd⟩ := h t ht
  have he := entry_deriv hd i j
  refine ⟨?_, he.differentiableAt, ?_⟩
  · have hh := (entry_le hs i j).trans (row_le hs i)
    exact hh.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hh)
      (by exact_mod_cast hn : (1:ℝ) ≤ n))
  · rw [he.deriv, Matrix.neg_apply, Matrix.add_apply]
    have hc := quadratic_le hs i j
    rw [show -( (B t * B t) i j + D t i j) + D t i j = -(B t * B t) i j by ring, abs_neg]
    exact hc

end Gravity.Parallel
