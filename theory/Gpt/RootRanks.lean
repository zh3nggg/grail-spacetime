import Gpt.RootDirectional
import Gpt.RootFull

/-!
Sharp sampling classes for the ordered spectral tests. No sign hypothesis
is placed on the trace. In the converse it is enough to use absolute
budgets and smooth examples with an invertible tidal matrix at one date.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C : ℝ}

/-- The chosen constraint is imposed on the entire admissible class.
The quantifier order in Target permits the compact window to depend on D. -/
def Tests (Γ : ℝ → ℝ → Prop) (k : ℕ) (P : (ℝ → Mat n) → Prop) :=
  ∀ D, Continuous D → (∀ t, (D t).IsSymm) → P D →
    KWeak Γ k D → finrank ℝ (common D) < k → Target D

theorem TracePrice.neg_budget (hD : Continuous D) (hC : 0 < C) (h : TracePrice D C) :
    UnitBudget (negative (ric D)) C := by
  intro a b hab hw
  have hc : Continuous (negative (ric D)) := (ric_cont hD).neg.max continuous_const
  have hh (t) : negative (ric D) t ≤ C :=
    max_le (by linarith [(h.2.1 t).1]) hC.le
  have hm := intervalIntegral.integral_mono_on hab
    (hc.intervalIntegrable a b (μ:=volume)) (continuous_const.intervalIntegrable a b)
    (fun t _ => hh t)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  exact hm.trans (mul_le_of_le_one_left hC.le hw)

theorem trace_unit_iff (hk : 0 < k) (hkn : k ≤ n) (hC : 0 < C) :
    Tests (n:=n) Γ k (fun D => UnitBudget (negative (ric D)) C) ↔
      (if k = n then ∀ s, ¬ ThinStrip (Tail Γ s) else ∀ s, ¬ ClosedStrip (Tail Γ s)) := by
  rcases eq_or_lt_of_le hkn with rfl|hkn'
  · rw [ite_eq_left rfl]
    constructor
    · intro h r hr
      obtain ⟨D,hd,hs,hu,_,hz,hh,hn⟩ :=
        simultaneous_example_L1 hk le_rfl hC ⟨r,hr⟩
      obtain ⟨a,b,he⟩ := (h D hd.continuous hs (hu.negative_of_abs (ric_cont hd.continuous))
        hh.weak (by omega)).exists_pair
      exact hn a b he
    · intro h D hD hs hu hw hd
      exact fixed_windowL1 hk h D hD hs ⟨_,hu⟩ (hw.full_trace hk hD) (has_tidal hd)
  · rw [ite_eq_right hkn'.ne]
    refine ⟨?_,fun h _ hD hs _ => multiplicity_focus h hD hs⟩
    intro ht
    apply (trace_price_iff hk hkn' hC).mp
    exact fun D hD hs h => ht D hD hs (h.neg_budget hD hC)

theorem trace_short_iff (hk : 0 < k) (hkn : k ≤ n) (hc : Cofinal Γ) :
    Tests (n:=n) Γ k (fun D => ShortLower (ric D)) ↔
      k = n ∨ ∀ s, ¬ ClosedStrip (Tail Γ s) := by
  constructor
  · intro ht
    apply (last_rank_iff hk hkn hc zero_lt_one).mp
    exact fun D hD hs h => ht D hD hs
      (ShortLower.of_bound (ric_cont hD) zero_le_one (fun t => (h.2.1 t).1))
  rintro (rfl|h) D hD hs hu
  · exact rank_full hk hc hD hs hu
  · exact multiplicity_focus h hD hs

theorem trace_bound_iff (hk : 0 < k) (hkn : k ≤ n) (hc : Cofinal Γ) (hC : 0 < C) :
    Tests (n:=n) Γ k (fun D => ∀ t, -C ≤ ric D t) ↔
      k = n ∨ ∀ s, ¬ ClosedStrip (Tail Γ s) := by
  constructor
  · intro ht
    apply (last_rank_iff hk hkn hc hC).mp
    exact fun D hD hs h => ht D hD hs (fun t => (h.2.1 t).1)
  · intro h D hD hs hu
    exact (trace_short_iff hk hkn hc).mpr h D hD hs (ShortLower.of_bound (ric_cont hD) hC.le hu)

#print axioms trace_unit_iff
#print axioms trace_short_iff
#print axioms trace_bound_iff
end Gravity.Parallel
