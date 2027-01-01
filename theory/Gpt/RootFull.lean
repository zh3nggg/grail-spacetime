import Gpt.RootTraceSharp
import Gpt.RootUniform

/-!
The last direction is genuinely different. Short-interval trace control
alone makes the weakest eigenvalue test sufficient on *every* cofinal
schedule. For all smaller ranks even simultaneous arbitrarily small
global L¹ and L∞ trace bounds do not improve the sampling class. -/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C : ℝ}

theorem KHigh.full_trace {A : Mat n} {c : ℝ} (h : KHigh n c A) :
    c * n ≤ A.trace := by
  obtain ⟨S,hS,h⟩ := h
  have he : S = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm S.finrank_le ?_)
    simpa only [finrank_pi,Fintype.card_fin] using hS
  have hd (i : Fin n) : c ≤ A i i := by
    have := h (Pi.single i (1:ℝ)) (by simp [he])
    simpa only [single_dotProduct,mulVec_single_one,one_mul,Pi.single_eq_same,mul_one,Matrix.col_apply] using this
  calc
    c * n = ∑ _ : Fin n, c := by simp [mul_comm]
    _ ≤ A.trace := Finset.sum_le_sum (fun i _ => hd i)

theorem KWeak.full_trace (hn : 0 < n) (hD : Continuous D) (hw : KWeak Γ n D) :
    SampledANCC Γ (ric D) := by
  intro ε he
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨r,h⟩ := hw (ε/n) (div_pos he hp)
  refine ⟨r,?_⟩
  intro u v huv
  have hh := (traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.intervalIntegral_comp_comm
    (μ:=volume) (hD.intervalIntegrable (-u) v)
  change cut (ric D) u v = (mCut D u v).trace at hh
  have ht := (h u v huv).full_trace
  rw [neg_mul,div_mul_cancel₀ _ hp.ne'] at ht
  exact ht.trans_eq hh.symm

theorem has_tidal (hk : finrank ℝ (common D) < n) : ∃ t, D t ≠ 0 := by
  by_contra! h
  have ht : common D = ⊤ := by
    refine top_unique ?_
    intro x _
    change ∀ t, D t *ᵥ x = 0
    simp [h]
  have hr : finrank ℝ (common D) = n := by
    rw [ht]
    exact (finrank_top ℝ (Fin n → ℝ)).trans (by simp)
  exact (ne_of_lt hk) hr

theorem rank_full (hn : 0 < n) (hc : Cofinal Γ) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (hu : ShortLower (ric D))
    (hw : KWeak Γ n D) (hk : finrank ℝ (common D) < n) : Target D :=
  focus_of_short_lower hn hD hs hc hu (hw.full_trace hn hD) (has_tidal hk)

def TraceTest (Γ : ℝ → ℝ → Prop) (n k : ℕ) (C : ℝ) : Prop :=
  ∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
    TracePrice D C → KWeak Γ k D → finrank ℝ (common D) < k → Target D

theorem last_rank_iff (hk : 0 < k) (hkn : k ≤ n) (hc : Cofinal Γ) (hC : 0 < C) :
    TraceTest Γ n k C ↔ k = n ∨ ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  rcases eq_or_lt_of_le hkn with rfl|h
  · refine ⟨fun _ => Or.inl rfl,?_⟩
    intro _ D hD hs hu
    exact rank_full hk hc hD hs (ShortLower.of_bound (ric_cont hD) hC.le (fun t => (hu.2.1 t).1))
  · simpa only [TraceTest,h.ne,false_or] using
      (trace_price_iff (Γ:=Γ) hk h hC)

#print axioms rank_full
#print axioms last_rank_iff
end Gravity.Parallel
