import Gpt.RootRanks
import Gpt.RootPowers
import Gpt.GravityBilateral

/-!
One-indexed spectral classification for arbitrary paired cutoffs.
Each test quantifies over all admissible continuous real symmetric
profiles and uses the actual ordered eigenvalue with multiplicity.
The tested relation is not pruned before taking the extended liminf.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter MeasureTheory
open scoped Matrix.Norms.Operator

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C p : ℝ}

/-- The kth largest eigenvalue starts at k = 1. -/
def rankIndex (hk : 0 < k) (hkn : k ≤ n) : Fin (Fintype.card (Fin n)) :=
  ⟨k-1, by rw [Fintype.card_fin]; omega⟩

theorem rankIndex_succ (hk : 0 < k) (hkn : k ≤ n) :
    (rankIndex hk hkn).val + 1 = k := Nat.sub_add_cancel hk

/-- Raw two-ended, relation-restricted, ordered spectral test. -/
def GlobalTests (Γ : ℝ → ℝ → Prop) (hk : 0 < k) (hkn : k ≤ n)
    (P : (ℝ → Mat n) → Prop) : Prop :=
  ∀ (D : ℝ → Mat n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm), P D →
    0 ≤ sampledLimit Γ (rankIndex hk hkn) hD hs →
    finrank ℝ (common D) < k → ∃ a b, GlobalConjugate D a b

theorem rank_limit_iff (hk : 0 < k) (hkn : k ≤ n)
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    0 ≤ sampledLimit Γ (rankIndex hk hkn) hD hs ↔ KWeak Γ k D := by
  rw [sampled_nonneg_iff, rankIndex_succ]

theorem global_pair_iff_target (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    (∃ a b, GlobalConjugate D a b) ↔ Target D := by
  rw [← bilateral_iff_target hD hs, bilateral_iff_pair hD hs]
  simp only [conjugate_iff_global hD]

theorem globalTests_iff (hk : 0 < k) (hkn : k ≤ n) (P : (ℝ → Mat n) → Prop) :
    GlobalTests Γ hk hkn P ↔ Tests Γ k P := by
  constructor
  · intro h D hD hs hp hw hd
    exact (global_pair_iff_target hD hs).mp
      (h D hD hs hp ((rank_limit_iff hk hkn hD hs).mpr hw) hd)
  · intro h D hD hs hp hw hd
    exact (global_pair_iff_target hD hs).mpr
      (h D hD hs hp ((rank_limit_iff hk hkn hD hs).mp hw) hd)

/-- A signed scalar lower envelope at exponent one is equivalent
to a nonnegative envelope for the negative part, at the same budget. -/
theorem directionPower_one_iff :
    DirectionPower D 1 C ↔ DirectionBudget D C := by
  constructor
  · rintro ⟨W,hw,hlo,hu⟩
    refine ⟨negative W,hw.neg.max continuous_const,fun t => le_max_right _ _,?_,?_⟩
    · simpa only [Real.rpow_one] using hu
    intro t x
    have hh : -(negative W t) ≤ W t := by
      exact neg_le.mpr (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hh (self_nonneg x)).trans (hlo t x)
  · rintro ⟨W,hw,hn,hu,hlo⟩
    refine ⟨-W,hw.neg,hlo,?_⟩
    have hh (t : ℝ) : negative (-W) t = W t := by
      simp only [negative, Pi.neg_apply, neg_neg, max_eq_left (hn t)]
    simpa only [hh, Real.rpow_one] using hu

/-- The six constraint classes, with both pointwise and short-integral
versions of the trace lower bound. No uniformity in D is required for
the resulting conjugate times. -/
theorem rank_classification (hk : 0 < k) (hkn : k ≤ n) (hΓ : Cofinal Γ)
    (hC : 0 < C) (hp : 1 < p) :
    let T := GlobalTests Γ hk hkn
    let closed := ∀ r, ¬ ClosedStrip (Tail Γ r)
    let thin := ∀ r, ¬ ThinStrip (Tail Γ r)
    (T (fun _ => True) ↔ closed) ∧
    (T (fun D => UnitBudget (negative (ric D)) C) ↔ if k = n then thin else closed) ∧
    (T (fun D => ∀ t, -C ≤ ric D t) ↔ k = n ∨ closed) ∧
    (T (fun D => ShortLower (ric D)) ↔ k = n ∨ closed) ∧
    (T (fun D => DirectionBudget D C) ↔ thin) ∧
    (T (fun D => DirectionPower D 1 C) ↔ thin) ∧
    T (fun D => DirectionPower D p C) ∧
    T ShortMatrix := by
  dsimp only
  simp only [globalTests_iff, directionPower_one_iff]
  have hw : Tests Γ k (fun _ : ℝ → Mat n => True) ↔ ∀ r, ¬ ClosedStrip (Tail Γ r) := by
    simpa only [Tests, true_implies] using (multiplicity_window_iff (Γ := Γ) hk hkn)
  have hd : Tests Γ k (fun D : ℝ → Mat n => DirectionBudget D C) ↔
      ∀ r, ¬ ThinStrip (Tail Γ r) := directional_iff hk hkn hC
  refine ⟨hw, trace_unit_iff hk hkn hC, trace_bound_iff hk hkn hΓ hC,
    trace_short_iff hk hkn hΓ, hd, hd, ?_, ?_⟩
  · exact fun _ hD hs => rank_power hΓ hD hs hp hC.le
  · exact fun _ hD hs => rank_short hΓ hD hs

end Gravity.Parallel
