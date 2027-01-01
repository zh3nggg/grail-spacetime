import Gpt.RootFocus
import Gpt.RootTinyTidal

/-! Any strictly positive absolute trace allowance yields the same
classification as an unspecified uniform unit budget on negative trace.
The converse works even for non-cofinal sampling relations. -/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator ContDiff

def UniversalAbs (n : ℕ) (Γ : ℝ → ℝ → Prop) (C : ℝ) : Prop :=
  ∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
    UnitBudget (fun t => |ric D t|) C → SampledANCC Γ (ric D) →
    (∃ t, D t ≠ 0) → ∃ a b, Conjugate D a b

variable {n : ℕ} {Γ : ℝ → ℝ → Prop} {C : ℝ}

theorem FixedWindowL1.universal (hf : FixedWindowL1 n Γ) (C : ℝ) :
    UniversalAbs n Γ C := by
  intro D hd hs hu ha hg
  obtain ⟨L,_,h⟩ := hf D hd hs ⟨C,hu.negative_of_abs (ric_cont hd)⟩ ha hg
  obtain ⟨s,_,he⟩ := h (-L-1) (by linarith)
  exact ⟨_,s,he⟩

theorem universalAbs_iff (hn : 0 < n) (hC : 0 < C) :
    UniversalAbs n Γ C ↔ ∀ s, ¬ ThinStrip (Tail Γ s) := by
  refine ⟨?_,fun h => (fixed_windowL1 hn h).universal C⟩
  intro h s hs
  obtain ⟨D,hd,hsym,hu,hm,hg,he⟩ := tiny_tidal hn hC ⟨s,hs⟩
  obtain ⟨a,b,hab⟩ := h D hd.continuous hsym hu hm.sampled hg
  exact he a b hab

theorem fixed_windowL1_iff (hn : 0 < n) :
    FixedWindowL1 n Γ ↔ ∀ s, ¬ ThinStrip (Tail Γ s) :=
  ⟨fun h => (universalAbs_iff hn zero_lt_one).mp (h.universal 1),fixed_windowL1 hn⟩

theorem unit_budget_upgrade (hn : 0 < n) (hC : 0 < C) :
    UniversalAbs n Γ C ↔ FixedWindowL1 n Γ :=
  (universalAbs_iff hn hC).trans (fixed_windowL1_iff hn).symm

#print axioms fixed_windowL1_iff
#print axioms universalAbs_iff
#print axioms unit_budget_upgrade
end Gravity.Parallel
