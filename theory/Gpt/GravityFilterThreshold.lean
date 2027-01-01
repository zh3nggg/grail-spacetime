import Gpt.GravityAffineDetection

/-!
The coarsest filter giving convergence of even one specified ordered
eigenvalue for all disconjugate profiles. No escape assumption on
the filter, including its nontriviality, is built into the statement.
It suffices to test whether the integrated matrix eventually fails to
be positive semidefinite in each smooth example with zero common kernel.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {L : Filter (ℝ × ℝ)} {Γ : ℝ → ℝ → Prop}

def NegativeTests (n : ℕ) (L : Filter (ℝ × ℝ)) : Prop :=
  ∀ D : ℝ → Mat n, ContDiff ℝ ∞ D → (∀ t, (D t).IsSymm) → common D = ⊥ →
    (∀ a b, ¬ Conjugate D a b) → ∀ᶠ p in L, ¬ Lower 0 (mCut D p.1 p.2)

theorem NegativeTests.escape (h : NegativeTests n L) (r : ℝ) :
    ∀ᶠ p in L, r ≤ p.1 ∧ r ≤ p.2 := by
  obtain ⟨D,hd,hs,hz,ha,h₁⟩ := localized_test (n := n) (-r-2)
  obtain ⟨E,he,ht,hy,hb,h₂⟩ := localized_test (n := n) (r+2)
  filter_upwards [h D hd hs hz ha,h E he ht hy hb] with p hp hq
  constructor
  · linarith [(h₁ _ _ hp).1]
  · linarith [(h₂ _ _ hq).2]

theorem NegativeTests.avoid (h : NegativeTests n L) (hn : 0 < n) (hc : ClosedStrip Γ) :
    ∀ᶠ p in L, ¬ Γ p.1 p.2 := by
  obtain ⟨A,B,hA,hB,ha,hb,hc'⟩ := hc
  obtain ⟨D,hd,hs,hz,hw,r,c,hc₀,hr⟩ := simultaneous_example (Γ := Γ) hn
    ⟨0,A,B,hA,hB,ha,hb,fun u v huv => hc' u v huv.1⟩
  filter_upwards [h.escape r,h D hd hs hz hw] with p hp hm
  intro he
  apply hm
  intro x
  exact (mul_le_mul_of_nonneg_right hc₀.le (self_nonneg x)).trans
    (hr p.1 p.2 ⟨he,hp⟩ x)

theorem NegativeTests.refine (h : NegativeTests n L) (hn : 0 < n) :
    L ≤ affineEnd ×ˢ affineEnd := by
  intro S hs
  obtain ⟨P,hP,Q,hQ,hS⟩ := eventually_prod_iff (p := fun p => p ∈ S) |>.mp hs
  obtain ⟨a,A,hA,ha,hp⟩ := eventually_affineEnd.mp hP
  obtain ⟨b,B,hB,hb,hq⟩ := eventually_affineEnd.mp hQ
  have hc : ClosedStrip (fun u v => u ∈ A ∨ v ∈ B) :=
    ⟨A,B,hA,hB,ha,hb,fun _ _ h => h⟩
  change ∀ᶠ p in L, p ∈ S
  filter_upwards [h.escape (max a b),h.avoid hn hc] with p he hn'
  exact hS (hp _ ((le_max_left a b).trans he.1) (fun x => hn' (Or.inl x)))
    (hq _ ((le_max_right a b).trans he.2) (fun x => hn' (Or.inr x)))

theorem negativeTests_iff (hn : 0 < n) : NegativeTests n L ↔ L ≤ affineEnd ×ˢ affineEnd := by
  refine ⟨fun h => h.refine hn,?_⟩
  intro hl D hd hs hz ha
  let j : Fin (Fintype.card (Fin n)) := ⟨0,by simpa using hn⟩
  have ht := (canonicalLevel_limit hd.continuous hs ha j).1.mono_left hl
  have hn' := canonicalLevel_negative hd.continuous hs ha hz j
  filter_upwards [ht.eventually (gt_mem_nhds hn')] with p hp
  exact fun h => (show spectralCut hd.continuous hs j p < 0 from hp).not_ge
    (by simpa using h.spectral hd.continuous hs j)

theorem spectral_filter_iff (j : Fin (Fintype.card (Fin n))) :
    (∀ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      (∀ a b, ¬ Conjugate D a b) →
      Tendsto (spectralCut hd.continuous hs j) L (𝓝 (canonicalLevel hd.continuous hs j))) ↔
      L ≤ affineEnd ×ˢ affineEnd := by
  constructor
  · intro h
    apply (negativeTests_iff (n := n) (by simpa using Nat.zero_lt_of_lt j.isLt)).mp
    intro D hd hs hz ha
    have hn' := canonicalLevel_negative hd.continuous hs ha hz j
    filter_upwards [(h D hd hs ha).eventually (gt_mem_nhds hn')] with p hp
    intro he
    exact (show spectralCut hd.continuous hs j p < 0 from hp).not_ge
      (by simpa using he.spectral hd.continuous hs j)
  · intro hl D hd hs ha
    exact (canonicalLevel_limit hd.continuous hs ha j).1.mono_left hl

theorem directional_filter_iff {x : Vec n} (hx : x ≠ 0) :
    (∀ D : ℝ → Mat n, ContDiff ℝ ∞ D → (∀ t, (D t).IsSymm) →
      (∀ a b, ¬ Conjugate D a b) →
      Tendsto (projectedCut D x) L (𝓝 (canonical D x))) ↔ L ≤ affineEnd ×ˢ affineEnd := by
  constructor
  · intro h
    have hn : 0 < n := by
      by_contra h₀
      apply hx
      funext i
      exact (h₀ (Nat.zero_lt_of_lt i.isLt)).elim
    apply (negativeTests_iff hn).mp
    intro D hd hs hz ha
    obtain ⟨hp,he⟩ := (disconjugate_limit hd.continuous hs ha).2.2.1 x
    have hn' : canonical D x < 0 := lt_of_le_of_ne hp (by simpa [he,hz] using hx)
    filter_upwards [(h D hd hs ha).eventually (gt_mem_nhds hn')] with p hh
    intro h₁
    exact (show projectedCut D x p < 0 from hh).not_ge (by
      simpa [projectedCut] using h₁ x)
  · intro hl D hd hs ha
    exact ((disconjugate_limit hd.continuous hs ha).2.1 x).mono_left hl

end Gravity.Parallel
