import Gpt.GravityBudget

/-!
Scalar Raychaudhuri data on the whole affine line.  In D spacetime
dimensions the geometric substitution is m = D-2, θ = expansion,
Q = θ²/m + squared shear, R = Ric(k,k).  The differential equation is
local. No integrated equation or endpoint conclusion is a field.
-/

noncomputable section
namespace Gravity
open MeasureTheory Set Filter

structure Optical (m : ℝ) (θ Q R : ℝ → ℝ) : Prop where
  dim : 0 < m
  bulk : Continuous Q
  ric : Continuous R
  trace : ∀ t, θ t ^ 2 ≤ m * Q t
  ray : ∀ t, HasDerivAt θ (-(R t + Q t)) t

def cut (R : ℝ → ℝ) (u v : ℝ) : ℝ := ∫ t in -u..v, R t
def cost (Q : ℝ → ℝ) (a : ℝ) : ℝ := cut Q a a

variable {m : ℝ} {θ Q R : ℝ → ℝ} {Γ : ℝ → ℝ → Prop}

theorem Optical.expansion (h : Optical m θ Q R) : Continuous θ :=
  continuous_iff_continuousAt.mpr fun t => (h.ray t).continuousAt

theorem Optical.nonneg (h : Optical m θ Q R) (t : ℝ) : 0 ≤ Q t :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.trace t)) h.dim

theorem Optical.nonzero_cost (h : Optical m θ Q R) (hne : ∃ t, Q t ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ 0 < cost Q a := by
  obtain ⟨t, ht⟩ := hne
  have ha := abs_nonneg t
  refine ⟨|t| + 1, by linarith, intervalIntegral.integral_pos (by linarith)
    h.bulk.continuousOn (fun x _ => h.nonneg x) ?_⟩
  exact ⟨t, ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩,
    lt_of_le_of_ne (h.nonneg t) (Ne.symm ht)⟩

theorem Optical.cut_formula (h : Optical m θ Q R) (u v : ℝ) :
    cut R u v = θ (-u) - θ v - cut Q u v := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -u) (b := v) (f := θ) (f' := fun t => -(R t + Q t))
    (fun t _ => h.ray t) ((h.ric.add h.bulk).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_add (h.ric.intervalIntegrable _ _) (h.bulk.intervalIntegrable _ _)] at hi
  unfold cut
  linarith

theorem Optical.split_cut (h : Optical m θ Q R) (a u v : ℝ) :
    cut R u v =
      credit a (fun x => θ (-x)) (fun x => Q (-x)) u +
      credit a (fun x => -θ x) Q v - cost Q a := by
  rw [h.cut_formula]
  unfold credit cost cut
  rw [intervalIntegral.integral_comp_neg]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (h.bulk.intervalIntegrable (-u) (-a) (μ := volume)) (h.bulk.intervalIntegrable (-a) a)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (h.bulk.intervalIntegrable (-u) a (μ := volume)) (h.bulk.intervalIntegrable a v)
  linarith

/-- At every finite scale, all pairs that miss a target deficit are
covered by two small closed sets of endpoints. The split c,d is free. -/
theorem Optical.strip_bound (h : Optical m θ Q R) (a : ℝ)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧
      volume A ≤ ENNReal.ofReal (m / c) ∧ volume B ≤ ENNReal.ofReal (m / d) ∧
      ∀ u v : ℝ, a ≤ u → a ≤ v →
        c + d - cost Q a ≤ cut R u v → u ∈ A ∨ v ∈ B := by
  have hθ : Continuous (fun x => θ (-x)) := h.expansion.comp continuous_neg
  have hb : Continuous (fun x => Q (-x)) := h.bulk.comp continuous_neg
  refine ⟨high a c (fun x => θ (-x)) (fun x => Q (-x)),
    high a d (fun x => -θ x) Q,
    high_closed hθ hb a c, high_closed h.expansion.neg h.bulk a d,
    high_volume hθ hb (fun x => h.nonneg (-x)) (fun x => h.trace (-x)) h.dim hc a,
    high_volume h.expansion.neg h.bulk h.nonneg
      (fun x => by simpa using h.trace x) h.dim hd a, ?_⟩
  intro u v hu hv hi
  rw [h.split_cut a] at hi
  by_cases hu' : c ≤ credit a (fun x => θ (-x)) (fun x => Q (-x)) u
  · exact Or.inl ⟨hu, hu'⟩
  · exact Or.inr ⟨hv, show d ≤ credit a (fun x => -θ x) Q v by linarith⟩

/-- Every sample relation outside the strip ideal detects a value below
any threshold strictly greater than minus the cost in any chosen core,
arbitrarily far out in both endpoint coordinates. -/
def Detects (m : ℝ) (Γ : ℝ → ℝ → Prop) : Prop :=
  ∀ θ Q R : ℝ → ℝ, Optical m θ Q R → ∀ a b r : ℝ, -cost Q a < b →
    ∃ u v, Tail Γ r u v ∧ cut R u v < b

theorem detects_of_no_strip (hΓ : ∀ s, ¬ ClosedStrip (Tail Γ s)) : Detects m Γ := by
  intro θ Q R h a b r hb
  by_contra hn
  have hc : 0 < (b + cost Q a)/2 := by linarith
  obtain ⟨A, B, hA, hB, mA, mB, he⟩ := h.strip_bound a hc hc
  refine hΓ (max a r) ⟨A, B, hA, hB, (lt_of_le_of_lt mA ENNReal.ofReal_lt_top).ne,
    (lt_of_le_of_lt mB ENNReal.ofReal_lt_top).ne, ?_⟩
  rintro u v ⟨huv, hu, hv⟩
  have le : b ≤ cut R u v := le_of_not_gt fun hlt =>
    hn ⟨u, v, ⟨huv, le_trans (le_max_right _ _) hu, le_trans (le_max_right _ _) hv⟩, hlt⟩
  exact he u v (le_trans (le_max_left _ _) hu) (le_trans (le_max_left _ _) hv) (by linarith)

/-- A weak sign axiom using only the sampled lower limit. -/
def SampledANCC (Γ : ℝ → ℝ → Prop) (R : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, ∀ u v, Tail Γ r u v → -ε ≤ cut R u v

theorem Detects.rigidity (hd : Detects m Γ) (h : Optical m θ Q R)
    (hs : SampledANCC Γ R) : (∀ t, Q t = 0) ∧ (∀ t, θ t = 0) ∧ (∀ t, R t = 0) := by
  have hQ : ∀ t, Q t = 0 := by
    by_contra! hne
    obtain ⟨a, _, hp⟩ := h.nonzero_cost hne
    obtain ⟨r, hr⟩ := hs (cost Q a / 2) (by linarith)
    obtain ⟨u, v, huv, hlt⟩ := hd θ Q R h a (-(cost Q a / 2)) r (by linarith)
    exact (not_lt.mpr (hr u v huv)) hlt
  have hθ : ∀ t, θ t = 0 := by
    intro t
    have le := h.trace t
    rw [hQ, mul_zero] at le
    exact sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))
  refine ⟨hQ, hθ, ?_⟩
  intro t
  have hz : HasDerivAt θ 0 t := by
    rw [show θ = fun _ => 0 from funext hθ]
    exact hasDerivAt_const _ _
  have he := (h.ray t).unique hz
  linarith [hQ t]

theorem closedStrip_tail_iff (hpos : ∀ u v, Γ u v → 0 ≤ u ∧ 0 ≤ v) (r : ℝ) :
    ClosedStrip (Tail Γ r) ↔ ClosedStrip Γ := by
  constructor
  · rintro ⟨A, B, hA, hB, mA, mB, cov⟩
    refine ⟨A ∪ Icc 0 r, B ∪ Icc 0 r, hA.union isClosed_Icc, hB.union isClosed_Icc,
      measure_union_ne_top mA measure_Icc_lt_top.ne,
      measure_union_ne_top mB measure_Icc_lt_top.ne, ?_⟩
    intro u v huv
    obtain ⟨hu, hv⟩ := hpos u v huv
    by_cases h1 : r ≤ u
    · by_cases h2 : r ≤ v
      · exact (cov u v ⟨huv, h1, h2⟩).imp Or.inl Or.inl
      · exact Or.inr (Or.inr ⟨hv, le_of_not_ge h2⟩)
    · exact Or.inl (Or.inr ⟨hu, le_of_not_ge h1⟩)
  · rintro ⟨A, B, hA, hB, mA, mB, cov⟩
    exact ⟨A, B, hA, hB, mA, mB, fun u v huv => cov u v huv.1⟩

end Gravity
