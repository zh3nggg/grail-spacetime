import Gpt.GravityFilterThreshold
import Gpt.GravityAuditDense

/-!
The unrestricted sample never has to be pruned for the lower/upper
envelope test. Conversely even the best cofinal relation admits one
smooth disconjugate system with positive upper limits at every rank,
although all its canonical limits are strictly negative.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem sample_bracket {f : ℝ × ℝ → EReal} {q : EReal}
    (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r)) (ht : Tendsto f (affineEnd ×ˢ affineEnd) (𝓝 q)) :
    liminf f (cutFilter Γ) ≤ q ∧ q ≤ limsup f (cutFilter Γ) := by
  let L := cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd)
  have hn : L.NeBot := (cut_affineEnd_neBot_iff Γ).mpr hΓ
  have he : Tendsto f L (𝓝 q) := ht.mono_left inf_le_right
  have hl : L ≤ cutFilter Γ := inf_le_left
  exact ⟨(liminf_le_liminf_of_le hl (u := f)).trans he.liminf_eq.le,
    he.limsup_eq.ge.trans (limsup_le_limsup_of_le hl)⟩

theorem ordered_bracket (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r)) (hc : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (j : Fin (Fintype.card (Fin n))) :
    sampledLimit Γ j hc hs ≤ canonicalLevel hc hs j ∧
      canonicalLevel hc hs j ≤ limsup (spectralCut hc hs j) (cutFilter Γ) :=
  sample_bracket hΓ (canonicalLevel_limit hc hs ha j).1

theorem directed_bracket (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r)) (hc : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b) (x : Vec n) :
    liminf (projectedCut D x) (cutFilter Γ) ≤ canonical D x ∧
      canonical D x ≤ limsup (projectedCut D x) (cutFilter Γ) :=
  sample_bracket hΓ ((disconjugate_limit hc hs ha).2.1 x)

theorem ordered_raw_iff (j : Fin (Fintype.card (Fin n))) :
    (∀ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      (∀ a b, ¬ Conjugate D a b) →
      sampledLimit Γ j hd.continuous hs ≤ canonicalLevel hd.continuous hs j) ↔
      ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  refine ⟨?_,fun h _ hd hs ha => (ordered_bracket h hd.continuous hs ha j).1⟩
  intro h r hr
  have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
  obtain ⟨D,hd,hs,hz,ha,hp⟩ := simultaneous_example hn ⟨r,hr⟩
  have h₁ := h _ hd hs ha
  have h₂ := canonicalLevel_negative hd.continuous hs ha hz j
  have h₃ : 0 ≤ sampledLimit Γ j hd.continuous hs := by
    exact (sampled_nonneg_iff j hd.continuous hs).mpr
      (weak_every_rank (by simpa using j.isLt) hp)
  exact h₂.not_ge (h₃.trans h₁)

theorem directed_raw_iff {x : Vec n} (hx : x ≠ 0) :
    (∀ D : ℝ → Mat n, ContDiff ℝ ∞ D → (∀ t, (D t).IsSymm) →
      (∀ a b, ¬ Conjugate D a b) →
      liminf (projectedCut D x) (cutFilter Γ) ≤ canonical D x) ↔
      ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  refine ⟨?_,fun h _ hd hs ha => (directed_bracket h hd.continuous hs ha x).1⟩
  intro h r hr
  have hn : 0 < n := by
    by_contra h₀
    apply hx
    funext i
    exact (h₀ (Nat.zero_lt_of_lt i.isLt)).elim
  obtain ⟨D,hd,hs,hz,ha,t,c,hc,hp⟩ := simultaneous_example hn ⟨r,hr⟩
  have hh : 0 ≤ liminf (projectedCut D x) (cutFilter Γ) := by
    refine le_liminf_of_le (h := ?_)
    rw [cut_eventually]
    refine ⟨t,fun u v huv => ?_⟩
    simpa [projectedCut] using (mul_nonneg hc.le (self_nonneg x)).trans (hp u v huv x)
  obtain ⟨h₁,h₂⟩ := (disconjugate_limit hd.continuous hs ha).2.2.1 x
  exact hx (by simpa [hz] using h₂.mp (le_antisymm h₁ (hh.trans (h _ hd hs ha))))

theorem escape_subrelation (hΓ : Cofinal Γ) :
    ∃ Δ, Cofinal Δ ∧ ClosedStrip Δ ∧ ∀ u v, Δ u v → Γ u v := by
  choose U V h using fun i : ℕ => hΓ i
  have hu : Tendsto U atTop atTop :=
    tendsto_atTop_mono (fun i => (h i).2.1) tendsto_natCast_atTop_atTop
  refine ⟨sequenceTrace U V,?_,sequenceTrace_closedStrip hu,?_⟩
  · intro r
    obtain ⟨i,hi⟩ := exists_nat_ge r
    exact ⟨U i,V i,⟨i,rfl,rfl⟩,hi.trans (h i).2.1,hi.trans (h i).2.2⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact (h i).1

theorem all_orders_spike (hn : 0 < n) (hΓ : Cofinal Γ) :
    ∃ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      common D = ⊥ ∧ (∀ a b, ¬ Conjugate D a b) ∧
      ∃ c : ℝ, 0 < c ∧ (∃ᶠ p in cutFilter Γ, Lower c (mCut D p.1 p.2)) ∧
        ∀ j, canonicalLevel hd.continuous hs j < 0 ∧
          (c : EReal) ≤ limsup (spectralCut hd.continuous hs j) (cutFilter Γ) := by
  obtain ⟨Δ,hco,⟨A,B,hA,hB,ha,hb,hc⟩,hΔ⟩ := escape_subrelation hΓ
  obtain ⟨D,hd,hs,hz,hn',r,c,hc₀,hr⟩ := simultaneous_example (Γ := Δ) hn
    ⟨0,A,B,hA,hB,ha,hb,fun u v huv => hc u v huv.1⟩
  have hh : ∃ᶠ p in cutFilter Γ, Lower c (mCut D p.1 p.2) := by
    rw [Filter.Frequently,cut_eventually]
    rintro ⟨s,hs'⟩
    obtain ⟨u,v,huv,hu,hv⟩ := hco (max r s)
    exact hs' u v ⟨hΔ u v huv,(max_le_iff.mp hu).2,(max_le_iff.mp hv).2⟩
      (hr u v ⟨huv,(max_le_iff.mp hu).1,(max_le_iff.mp hv).1⟩)
  exact ⟨D,hd,hs,hz,hn',c,hc₀,hh,fun j =>
    ⟨canonicalLevel_negative hd.continuous hs hn' hz j,
      le_limsup_of_frequently_le (hh.mono fun _ h => h.spectral hd.continuous hs j)⟩⟩

end Gravity.Parallel
