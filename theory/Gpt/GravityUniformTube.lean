import Gpt.GravitySpectralBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
For a fixed continuous coefficient, local symmetric charts on large
intervals are uniformly bounded and equi-Lipschitz on each compact
interior interval. No uniform bound on the coefficient at infinity.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology NNReal

variable {n : ℕ} {D : ℝ → Mat n}

theorem norm_of_quadratic_bound {M : Mat n} {C : ℝ} (hc : 0 < C)
    (h : ∀ x : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C * (x ⬝ᵥ x)) :
    ‖M‖ ≤ (n:ℝ) * (C + 1) := by
  let k : ℝ≥0 := ⟨C+1, by positivity⟩
  have he : ‖M‖₊ ≤ ∑ _j : Fin n, k := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hp := h (Pi.single j 1)
    have hh := pair_le_self (M *ᵥ Pi.single j (1:ℝ)) i i
    have hl := hh.trans hp
    rw [abs_of_nonneg (mul_self_nonneg _)] at hl
    simp [Matrix.mulVec, dotProduct_single] at hl
    rw [← NNReal.coe_le_coe]
    change ‖M i j‖ ≤ C + 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [← NNReal.coe_le_coe] at he
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, NNReal.coe_nsmul, nsmul_eq_mul] at he
  exact he

theorem uniform_tube (hD : Continuous D) (a : ℝ) :
    ∃ C K : ℝ, ∀ {L : ℝ} {B : ℝ → Mat n}, a+1 ≤ L → Beam L B D →
      (∀ t ∈ Icc (-a) a, ‖B t‖ ≤ C) ∧
      ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, ‖B t - B s‖ ≤ K * ‖t-s‖ := by
  obtain ⟨c,hc,h⟩ := beam_bound hD a
  obtain ⟨d,hd⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hD.continuousOn
  let C := (n:ℝ) * (c+1)
  refine ⟨C,C*C+d,?_⟩
  intro L B hL hb
  have hs : Icc (-a) a ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) (by linarith)
  have he : ∀ t ∈ Icc (-a) a, ‖B t‖ ≤ C :=
    fun t ht => norm_of_quadratic_bound hc (h hL hb t ht)
  refine ⟨he, fun s hs' t ht => ?_⟩
  refine (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x => -(B x * B x + D x))
    (fun x hx => (hb x (hs hx)).2.hasDerivWithinAt) ?_ hs' ht
  intro x hx
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hd x hx))
  exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) (he x hx))

end Gravity.Parallel
