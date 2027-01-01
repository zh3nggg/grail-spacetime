import Gpt.GravityPairCover
import Gpt.GravityOriginPairTheorem

/-! Existence of a model with a uniform margin on the negative side. -/
noncomputable section
namespace Gravity.Parallel
open Matrix Module MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ}

def MarginOrigins (j : Fin (Fintype.card (Fin n))) (A B : Set ℝ) : Prop :=
  ∃ (Γ : ℝ → ℝ → Prop) (D : ℝ → Mat n) (hd : Continuous D) (hs : ∀ s, (D s).IsSymm),
    Cofinal Γ ∧ (∀ r s, ¬ GlobalConjugate D r s) ∧ finrank ℝ (common D) ≤ j.val ∧
    A = {x | 0 < sampledLimit (translated Γ x) j hd hs} ∧
    B = {x | 0 ≤ sampledLimit (translated Γ x) j hd hs} ∧
    ∃ t : ℝ, t < 0 ∧ ∀ x ∉ B, sampledLimit (translated Γ x) j hd hs ≤ (t:EReal)

theorem margin_classification (j : Fin (Fintype.card (Fin n))) (A B : Set ℝ) :
    MarginOrigins j A B ↔ A ⊆ B ∧ NullFsigma A ∧ NullFsigma B := by
  constructor
  · rintro ⟨Γ,D,hd,hs,hc,ha,hk,rfl,rfl,t,ht,h⟩
    obtain ⟨hsu,hf,_,hz⟩ := pair_necessary hc hd hs ha j hk
    have hm := weak_margin_fsigma Γ hd hs j ht (fun x hx => h x (not_le.mpr hx))
    exact ⟨hsu,hf.null_of_small (hz.mono hsu),hm.null_of_small hz⟩
  · rintro ⟨hab,hA,hB⟩
    have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
    have cl : PairClass A B := by
      obtain ⟨K,hK,_,e⟩ := hA
      obtain ⟨L,hL,hz,f⟩ := hB
      exact ⟨hab,⟨K,hK,e⟩,⟨fun _ => B,fun _ => ⟨L,hL,f⟩,by ext x; simp only [mem_iInter]; exact ⟨fun h _ => h,fun h => h 0⟩⟩,⟨L,hL,hz,f.subset⟩⟩
    obtain ⟨D,hd,hs,hk,ha,_,hh⟩ :=
      paired_profiles hn cl hB (Subset.rfl) zero_lt_one (show (-1:ℝ) < 0 by norm_num)
    have ht := (hh j).2
    obtain ⟨h1,h2⟩ := ht.loci hab zero_lt_one
    refine ⟨Origin.schedule,D,hd.continuous,hs,Origin.schedule_cofinal,ha,?_,h1,h2,
      -1,by norm_num,fun x hx => ((ht x).2.2.2 hx).le⟩
    rw [hk,finrank_bot]
    exact Nat.zero_le _

end Gravity.Parallel

