import Gpt.GravityMultiplicity

/-!
Under disconjugacy, exactly the leading dim(common kernel) ordered
two-ended lower limits are zero. Every remaining one is strictly
negative, possibly minus infinity. Endpoints tend independently.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n}

def orderedLimit (j : Fin (Fintype.card (Fin n))) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) : EReal :=
  liminf (fun p : ℝ × ℝ =>
    ((mCut_hermitian hD hs (-p.1) p.2).eigenvalues₀ j : EReal)) (atBot ×ˢ atTop)

theorem ordered_eventually_iff (j : Fin (Fintype.card (Fin n))) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (c : ℝ) :
    (∀ᶠ p : ℝ × ℝ in atBot ×ˢ atTop,
      (c : EReal) ≤ (mCut_hermitian hD hs (-p.1) p.2).eigenvalues₀ j) ↔
      ∃ r : ℝ, ∀ u v, Tail (fun _ _ => True) r u v → KHigh (j.val+1) c (mCut D u v) := by
  rw [eventually_prod_iff]
  constructor
  · rintro ⟨pa, ha, pb, hb, hh⟩
    obtain ⟨u, hu⟩ := eventually_atBot.mp ha
    obtain ⟨v, hv⟩ := eventually_atTop.mp hb
    refine ⟨max (-u) v, ?_⟩
    rintro x y ⟨_, hx, hy⟩
    have h₁ : -u ≤ x := (le_max_left _ _).trans hx
    have h₂ : v ≤ y := (le_max_right _ _).trans hy
    have he := hh (hu (-x) (by linarith)) (hv y h₂)
    simp only [neg_neg, EReal.coe_le_coe_iff] at he
    exact (kHigh_iff_eigenvalue (mCut_hermitian hD hs x y) j).mpr he
  · rintro ⟨r, hr⟩
    refine ⟨_, eventually_le_atBot (-r), _, eventually_ge_atTop r, ?_⟩
    intro x hx y hy
    apply EReal.coe_le_coe
    exact (kHigh_iff_eigenvalue (mCut_hermitian hD hs (-x) y) j).mp
      (hr _ _ ⟨trivial, by linarith, hy⟩)

theorem ordered_nonneg_iff (j : Fin (Fintype.card (Fin n))) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    0 ≤ orderedLimit j hD hs ↔ KWeak (fun _ _ => True) (j.val+1) D := by
  constructor
  · intro h ε hε
    have he : ((-ε:ℝ) : EReal) < orderedLimit j hD hs := lt_of_lt_of_le (by simpa) h
    exact (ordered_eventually_iff j hD hs _).mp
      ((eventually_lt_of_lt_liminf he).mono fun _ hz => hz.le)
  · intro h
    by_contra! hne
    obtain ⟨c, hc, he⟩ := EReal.exists_between_coe_real hne
    have hn' : 0 < -c := by simpa using he
    have hh := h (-c) hn'
    simp only [neg_neg] at hh
    exact hc.not_ge (le_liminf_of_le (h := (ordered_eventually_iff j hD hs c).mpr hh))

theorem ordered_boundary (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (j : Fin (Fintype.card (Fin n))) :
    orderedLimit j hD hs ≤ 0 ∧
    (orderedLimit j hD hs = 0 ↔ j.val + 1 ≤ finrank ℝ (common D)) ∧
    (orderedLimit j hD hs < 0 ↔ finrank ℝ (common D) < j.val + 1) := by
  have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
  have htop : orderedLimit j hD hs ≤ twoEnded hn hD hs := by
    refine liminf_le_liminf ?_
    exact Eventually.of_forall fun p => EReal.coe_le_coe
      ((mCut_hermitian hD hs (-p.1) p.2).eigenvalues₀_antitone
        (show (⟨0, by simpa using hn⟩ : Fin (Fintype.card (Fin n))) ≤ j from Nat.zero_le _))
  have he := htop.trans (twoEnded_boundary hn hD hs ha).1
  have hk := (ordered_nonneg_iff j hD hs).trans (multiplicity_iff independent_no_strip hD hs ha)
  exact ⟨he, ⟨fun h => hk.mp h.ge, fun h => le_antisymm he (hk.mpr h)⟩,
    by rw [← not_le, hk, not_le]⟩

end Gravity.Parallel
