import Gpt.GravityPairNecessary

/-! Negative readings arbitrarily close to zero in every F-sigma cover. -/
noncomputable section
namespace Gravity
open Set MeasureTheory Module Filter
open scoped Topology ContDiff

theorem IsFσ.inter {S T : Set ℝ} (h : IsFσ S) (k : IsFσ T) : IsFσ (S ∩ T) := by
  obtain ⟨K,hK,rfl⟩ := h
  obtain ⟨L,hL,rfl⟩ := k
  refine ⟨fun n => K (Nat.unpair n).1 ∩ L (Nat.unpair n).2,
    fun n => (hK _).inter (hL _),?_⟩
  ext x
  simp only [mem_inter_iff,mem_iUnion]
  constructor
  · rintro ⟨⟨i,hi⟩,j,hj⟩
    exact ⟨Nat.pair i j,by simpa only [Nat.unpair_pair] using And.intro hi hj⟩
  · rintro ⟨n,hk,hl⟩
    exact ⟨⟨_,hk⟩,_,hl⟩

theorem IsFσ.null_of_small {S : Set ℝ} (h : IsFσ S) (hs : SmallOrigins S) :
    NullFsigma S := by
  obtain ⟨K,hK,rfl⟩ := h
  exact ⟨K,hK,fun i => measure_mono_null (subset_iUnion K i) hs.null,rfl⟩

namespace Parallel
variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem near_misses (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) {B H : Set ℝ}
    (he : B = {x | 0 ≤ sampledLimit (translated Γ x) j hd hs})
    (hn : ¬ IsFσ B) (hH : IsFσ H) (hsub : B ⊆ H)
    {t : ℝ} (ht : t < 0) :
    ∃ x ∈ H, (t:EReal) < sampledLimit (translated Γ x) j hd hs ∧
      sampledLimit (translated Γ x) j hd hs < 0 := by
  by_contra! h
  apply hn
  have eq : B = H ∩ {x | (t:EReal) < sampledLimit (translated Γ x) j hd hs} := by
    apply subset_antisymm
    · intro x hx
      refine ⟨hsub hx,?_⟩
      have h0 : 0 ≤ sampledLimit (translated Γ x) j hd hs := by rw [he] at hx; exact hx
      exact lt_of_lt_of_le (by exact_mod_cast ht : (t:EReal) < 0) h0
    · intro x hx
      rw [he]
      exact h x hx.1 hx.2
  rw [eq]
  exact hH.inter (strict_level_fsigma Γ hd hs j t)

end Parallel
end Gravity

