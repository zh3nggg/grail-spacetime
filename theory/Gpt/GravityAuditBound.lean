import Gpt.GravityAuditSpectral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
A bound uniform over all Riccati tensors existing on the same larger
compact segment. The multiplier (s-u)^2 uses only a one-sided lower bound
on the tidal quadratic form and does not divide by an expansion.
-/

noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a L M : ℝ} {D B : ℝ → Mat n}

def quadLinear (x : Fin n → ℝ) : Mat n →ₗ[ℝ] ℝ where
  toFun A := x ⬝ᵥ (A *ᵥ x)
  map_add' A B := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

theorem quad_deriv {t : ℝ} {A : Mat n} (hd : HasDerivAt B A t) (x : Fin n → ℝ) :
    HasDerivAt (fun s => x ⬝ᵥ (B s *ᵥ x)) (x ⬝ᵥ (A *ᵥ x)) t :=
  (quadLinear x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

theorem quad_sq {A : Mat n} (hs : A.IsSymm) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ (A *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec x A, ← Matrix.mulVec_transpose, hs.eq]

private theorem self_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- Continuous tidal data admit a uniform quadratic lower bound on
each compact interval, with no symmetry assumption on D. -/
theorem compact_quad_lower (hD : Continuous D) (a : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-a) a, ∀ x : Fin n → ℝ,
      -(x ⬝ᵥ (D t *ᵥ x)) ≤ M * (x ⬝ᵥ x) := by
  have hc : Continuous (fun t => ((D t)ᵀ * D t).trace) :=
    (traceLinearMap (Fin n) ℝ ℝ).continuous_of_finiteDimensional.comp
      (((flipLinear n).continuous_of_finiteDimensional.comp hD).mul hD)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -a) (b := a)).bddAbove_image hc.continuousOn
  refine ⟨(1 + |K|) / 2, by positivity, ?_⟩
  intro t ht x
  have htk : ((D t)ᵀ * D t).trace ≤ |K| := (hK (mem_image_of_mem _ ht)).trans (le_abs_self K)
  have he := (frobenius_mulVec_le (D t) x).trans
    (mul_le_mul_of_nonneg_right htk (self_nonneg x))
  have hs := self_nonneg (x + D t *ᵥ x)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (D t *ᵥ x) x] at hs
  linarith

theorem operator_of_quad {A : Mat n} (hs : A.IsSymm) (hM : 0 < M)
    (h : ∀ x : Fin n → ℝ, |x ⬝ᵥ (A *ᵥ x)| ≤ M * (x ⬝ᵥ x)) (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ M ^ 2 * (x ⬝ᵥ x) := by
  have hp := (abs_le.mp (h (M • x + A *ᵥ x))).2
  have hn := (abs_le.mp (h (M • x - A *ᵥ x))).1
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, quad_sq hs x] at hp hn
  apply (mul_le_mul_iff_right₀ hM).mp
  linarith only [hp, hn]

private theorem complete_quad (x y : Fin n → ℝ) (r : ℝ) :
    2 * r * (x ⬝ᵥ y) - r ^ 2 * (y ⬝ᵥ y) ≤ x ⬝ᵥ x := by
  have hh := self_nonneg (x - r • y)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_comm y x] at hh
  simp only [smul_eq_mul] at hh
  linarith

private theorem weighted_rate {t u : ℝ} (hb : Beam L B D) (ht : t ∈ Icc (-L) L)
    (hu : |t - u| ≤ 1) (hm : 0 ≤ M) (x : Fin n → ℝ)
    (hd : -(x ⬝ᵥ (D t *ᵥ x)) ≤ M * (x ⬝ᵥ x)) :
    ∃ r : ℝ, HasDerivAt (fun s => (s - u) ^ 2 * (x ⬝ᵥ (B s *ᵥ x))) r t ∧
      r ≤ (1 + M) * (x ⬝ᵥ x) := by
  obtain ⟨hs, he⟩ := hb t ht
  have hh := ((((hasDerivAt_id' t).sub_const u).pow 2).fun_mul (quad_deriv he x))
  rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, quad_sq hs] at hh
  norm_num at hh
  refine ⟨_, hh, ?_⟩
  have hsq : (t - u) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hcost := (mul_le_mul_of_nonneg_left hd (sq_nonneg (t-u))).trans
    (mul_le_of_le_one_left (mul_nonneg hm (self_nonneg x)) hsq)
  linarith only [hcost, complete_quad x (B t *ᵥ x) (t-u)]

private theorem weighted_unit {l r u : ℝ} (hb : Beam L B D) (hL : a + 1 ≤ L)
    (hl : -(a+1) ≤ l) (hr : r ≤ a+1) (hlen : r - l = 1)
    (hu : u ∈ Icc l r) (hm : 0 ≤ M) (x : Fin n → ℝ)
    (hd : ∀ s ∈ Icc (-(a+1)) (a+1), -(x ⬝ᵥ (D s *ᵥ x)) ≤ M * (x ⬝ᵥ x)) :
    (r-u)^2 * (x ⬝ᵥ (B r *ᵥ x)) - (l-u)^2 * (x ⬝ᵥ (B l *ᵥ x)) ≤
      (1 + M) * (x ⬝ᵥ x) := by
  let f (s : ℝ) := (s-u)^2 * (x ⬝ᵥ (B s *ᵥ x))
  have hg : ∀ t ∈ Icc l r, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ (1+M) * (x ⬝ᵥ x) := by
    intro t ht
    have hs : t ∈ Icc (-(a+1)) (a+1) := Icc_subset_Icc hl hr ht
    refine weighted_rate hb (Icc_subset_Icc (neg_le_neg hL) hL hs) ?_ hm x (hd t hs)
    exact abs_le.mpr ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
  have hf : ContinuousOn f (Icc l r) := by
    intro t ht
    obtain ⟨d, d', _⟩ := hg t ht
    exact d'.continuousAt.continuousWithinAt
  have hf' : DifferentiableOn ℝ f (Ioo l r) := by
    intro t ht
    obtain ⟨d, d', _⟩ := hg t (Ioo_subset_Icc_self ht)
    exact d'.differentiableAt.differentiableWithinAt
  have lr : l ≤ r := by linarith
  have hh : f r - f l ≤ (1+M) * (x ⬝ᵥ x) * (r-l) := by
    refine (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le hf ?_ ?_ l
      (left_mem_Icc.mpr lr) r (right_mem_Icc.mpr lr) lr
    · rwa [interior_Icc]
    · intro t ht
      obtain ⟨d, d', h⟩ := hg t (interior_subset ht)
      rwa [d'.deriv]
  rw [hlen, mul_one] at hh
  exact hh

/-- The constant is uniform in the size of the outer slab, in the
choice of beam, and in the test vector. -/
theorem Beam.operator_bound (hL : a + 1 ≤ L) (hb : Beam L B D) (hm : 0 ≤ M)
    (hd : ∀ s ∈ Icc (-(a+1)) (a+1), ∀ x : Fin n → ℝ,
      -(x ⬝ᵥ (D s *ᵥ x)) ≤ M * (x ⬝ᵥ x)) (t : ℝ) (ht : t ∈ Icc (-a) a)
    (x : Fin n → ℝ) : (B t *ᵥ x) ⬝ᵥ (B t *ᵥ x) ≤ (1+M)^2 * (x ⬝ᵥ x) := by
  have htL : t ∈ Icc (-L) L := Icc_subset_Icc (neg_le_neg (by linarith : a ≤ L))
    (by linarith : a ≤ L) ht
  refine operator_of_quad (hb t htL).1 (by linarith : 0 < 1+M) ?_ x
  intro y
  have hp := weighted_unit (l := t-1) (r := t) (u := t-1) hb hL
    (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
    (left_mem_Icc.mpr (by linarith)) hm y (fun s hs => hd s hs y)
  have hn := weighted_unit (l := t) (r := t+1) (u := t+1) hb hL
    (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
    (right_mem_Icc.mpr (by linarith)) hm y (fun s hs => hd s hs y)
  exact abs_le.mpr ⟨by linarith only [hn], by linarith only [hp]⟩

theorem beam_bound (hD : Continuous D) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ} {B : ℝ → Mat n}, a + 1 ≤ L → Beam L B D →
      ∀ t ∈ Icc (-a) a, ∀ x : Fin n → ℝ,
        (B t *ᵥ x) ⬝ᵥ (B t *ᵥ x) ≤ C * (x ⬝ᵥ x) := by
  obtain ⟨M, hm, hd⟩ := compact_quad_lower hD (a+1)
  exact ⟨(1+M)^2, sq_pos_of_pos (by linarith), fun {_} {_} hL hb => hb.operator_bound hL hm hd⟩

end Gravity.Parallel

