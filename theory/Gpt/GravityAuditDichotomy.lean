import Gpt.GravityAuditCofinal

/-!
Sharp sampling conditions without a cofinality convention. These are
the tests on the raw relation Γ, with ordered spectral multiplicity,
a nonnegative lower-envelope cost and global Jacobi fields.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix
open scoped Matrix.Norms.Operator

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C p : ℝ}

def PowerBudget (D : ℝ → Mat n) (p C : ℝ) : Prop :=
  ∃ W : ℝ → ℝ, Continuous W ∧ (∀ t, 0 ≤ W t) ∧
    UnitBudget (fun t => W t ^ p) C ∧ ∀ t, Lower (-W t) (D t)

theorem powerBudget_iff : PowerBudget D p C ↔ DirectionPower D p C := by
  constructor
  · rintro ⟨W,hw,hn,hu,hlo⟩
    refine ⟨-W,hw.neg,hlo,?_⟩
    have hh (t : ℝ) : negative (-W) t = W t := by
      simp only [negative, Pi.neg_apply, neg_neg, max_eq_left (hn t)]
    simpa only [hh] using hu
  · rintro ⟨W,hw,hlo,hu⟩
    refine ⟨negative W,hw.neg.max continuous_const,fun t => le_max_right _ _,hu,?_⟩
    intro t x
    have hh : -(negative W t) ≤ W t := neg_le.mpr (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hh (self_nonneg x)).trans (hlo t x)

theorem powerBudget_one_iff : PowerBudget D 1 C ↔ DirectionBudget D C :=
  powerBudget_iff.trans directionPower_one_iff

/-- All six rows for arbitrary relations. On the third row the
pointwise and the short-integral versions each have the same answer. -/
theorem rank_dichotomy (hk : 0 < k) (hkn : k ≤ n) (hC : 0 < C) (hp : 1 < p) :
    let T := GlobalTests Γ hk hkn
    let closed := ∀ r, ¬ ClosedStrip (Tail Γ r)
    let thin := ∀ r, ¬ ThinStrip (Tail Γ r)
    (T (fun _ => True) ↔ closed) ∧
    (T (fun D => UnitBudget (negative (ric D)) C) ↔ if k = n then thin else closed) ∧
    (T (fun D => ∀ t, -C ≤ ric D t) ↔ Cofinal Γ ∧ (k = n ∨ closed)) ∧
    (T (fun D => ShortLower (ric D)) ↔ Cofinal Γ ∧ (k = n ∨ closed)) ∧
    (T (fun D => PowerBudget D 1 C) ↔ thin) ∧
    (T (fun D => PowerBudget D p C) ↔ Cofinal Γ) ∧
    (T ShortMatrix ↔ Cofinal Γ) := by
  dsimp only
  obtain ⟨hb,hr,hp',hq⟩ := rank_classification_cofinal (Γ := Γ) hk hkn hC hp
  refine ⟨?_,?_,hb,hr,?_,?_,hq⟩
  · rw [globalTests_iff]
    simpa only [Tests, true_implies] using (multiplicity_window_iff (Γ := Γ) hk hkn)
  · rw [globalTests_iff]
    exact trace_unit_iff hk hkn hC
  · simp only [powerBudget_one_iff, globalTests_iff]
    exact directional_iff hk hkn hC
  · simp only [powerBudget_iff]
    exact hp'

end Gravity.Parallel
