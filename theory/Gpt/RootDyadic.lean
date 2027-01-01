import Gpt.RootWave

/-! The variable-width obstruction persists for an arbitrarily small
local L¹ budget on the absolute Ricci contraction of the central ray. -/
noncomputable section
namespace Gravity
open Set
open scoped ContDiff

def dyadic_grid : Grid 1 where
  left n _ := n
  right n _ := (n:ℝ)+(2⁻¹:ℝ)^n
  lower _ _ := le_rfl
  order _ _ := le_add_of_nonneg_right (by positivity)
  upper n _ := by
    gcongr
    exact pow_le_one₀ (by norm_num) (by norm_num)
  small _ := by
    simp only [add_sub_cancel_left]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem dyadic_thin (s : ℝ) : ThinStrip (Tail dyadicBoxes s) := by
  refine ⟨1,1,dyadic_grid,dyadic_grid,?_⟩
  rintro u v ⟨⟨n,h,_⟩,_,_⟩
  exact Or.inl ⟨n,0,h⟩

namespace Wave
open Axis

theorem tiny_variable_width {C : ℝ} (hC : 0 < C) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧
      (∀ i j, ContDiff ℝ ∞ (fun p => g k p i j)) ∧
      (∀ p a b, pair (g k) p (frame k p a) (frame k p b) =
        -(a u * b u) + a v * b v + a x * b x + a y * b y) ∧
      (∀ p i j, (∑ l, g k p i l * inverse k p l j) = if i = j then 1 else 0) ∧
      nullAffineAxis (g k) (inverse k) ∧ generic (g k) (inverse k) ∧
      ¬ hasConjugates (g k) (inverse k) ∧
      ContDiff ℝ ∞ (alongRic (g k) (inverse k)) ∧
      UnitBudget (fun t => |alongRic (g k) (inverse k) t|) C ∧
      (∀ ε : ℝ, 0 < ε → ∀ t₁ t₂ : ℝ, t₁ < t₂ → ∃ d : ℝ, 0 < d ∧
        AffineIntervals (alongRic (g k) (inverse k)) ε d t₁ t₂) ∧
      ¬ UniformWidth (alongRic (g k) (inverse k)) ∧
      (∀ A : ℝ, ∃ t, alongRic (g k) (inverse k) t < A) ∧
      (∀ C : ℝ, ∃ t, C < alongRic (g k) (inverse k) t) := by
  obtain ⟨k, θ, hk, _, hg, hgen, hn, ho, hu, hm⟩ :=
    tiny_wave_mask hC dyadicBoxes_cofinal ⟨0,dyadic_thin 0⟩
  refine ⟨k, hk, metric_smooth hk, signature k, inverse_check k, hg, hgen, hn, ?_, hu,
    variableWidth_iff_affine.mp hm.dyadic_variableWidth, hm.dyadic_not_uniform ho,
    hm.dyadic_unbounded_below ho, hm.dyadic_unbounded_above ho⟩
  have he : alongRic (g k) (inverse k) = fun t => -2 * k t :=
    funext (ray_ricci (hk.differentiable (by simp)))
  rw [he]
  exact contDiff_const.mul hk

#print axioms tiny_variable_width
end Wave
end Gravity
