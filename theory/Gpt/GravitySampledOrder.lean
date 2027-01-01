import Gpt.GravityOrderSharp

/-!
Sampled ordered eigenvalues in the extended reals. The product
atTop filter is restricted to the prescribed relation. The strip
hypothesis ensures the restricted filter is nontrivial.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

def cutFilter (Γ : ℝ → ℝ → Prop) : Filter (ℝ × ℝ) :=
  atTop ⊓ principal {p | Γ p.1 p.2}

theorem cut_eventually {P : ℝ × ℝ → Prop} :
    (∀ᶠ p in cutFilter Γ, P p) ↔ ∃ r : ℝ, ∀ u v, Tail Γ r u v → P (u,v) := by
  rw [cutFilter, eventually_inf_principal, eventually_atTop]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨max a b, fun u v huv => h (u,v)
      ⟨(le_max_left _ _).trans huv.2.1, (le_max_right _ _).trans huv.2.2⟩ huv.1⟩
  · rintro ⟨r,h⟩
    exact ⟨(r,r), fun p hp hΓ => h p.1 p.2 ⟨hΓ,hp.1,hp.2⟩⟩

theorem cut_neBot (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r)) : (cutFilter Γ).NeBot := by
  rw [← frequently_true_iff_neBot, Filter.Frequently, cut_eventually]
  rintro ⟨r,h⟩
  exact hΓ r ⟨∅,∅,isClosed_empty,isClosed_empty,by simp,by simp,
    fun u v huv => (h u v huv trivial).elim⟩

def sampledLimit (Γ : ℝ → ℝ → Prop) (j : Fin (Fintype.card (Fin n))) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) : EReal :=
  liminf (fun p : ℝ × ℝ => ((mCut_hermitian hD hs p.1 p.2).eigenvalues₀ j : EReal))
    (cutFilter Γ)

theorem sampled_nonneg_iff (j : Fin (Fintype.card (Fin n))) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) :
    0 ≤ sampledLimit Γ j hD hs ↔ KWeak Γ (j.val+1) D := by
  have he (c : ℝ) : (∀ᶠ p in cutFilter Γ,
      (c : EReal) ≤ (mCut_hermitian hD hs p.1 p.2).eigenvalues₀ j) ↔
      ∃ r : ℝ, ∀ u v, Tail Γ r u v → KHigh (j.val+1) c (mCut D u v) := by
    simp only [cut_eventually, EReal.coe_le_coe_iff, kHigh_iff_eigenvalue (mCut_hermitian hD hs _ _) j]
  constructor
  · intro h ε hε
    have hh : ((-ε:ℝ) : EReal) < sampledLimit Γ j hD hs := lt_of_lt_of_le (by simpa) h
    exact (he _).mp ((eventually_lt_of_lt_liminf hh).mono fun _ hz => hz.le)
  · intro h
    by_contra! hne
    obtain ⟨c, hc, hh⟩ := EReal.exists_between_coe_real hne
    have hn' : 0 < -c := by simpa using hh
    have hp := h (-c) hn'
    simp only [neg_neg] at hp
    exact hc.not_ge (le_liminf_of_le (h := (he c).mpr hp))

theorem sampled_positive (j : Fin (Fintype.card (Fin n))) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (h : 0 < sampledLimit Γ j hD hs) :
    SpectralPositive Γ D := by
  have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
  obtain ⟨c,hc,he⟩ := EReal.exists_between_coe_real h
  obtain ⟨r, hr⟩ := cut_eventually.mp (eventually_lt_of_lt_liminf he)
  refine ⟨r,c,EReal.coe_pos.mp hc,?_⟩
  intro u v huv
  have hw : c ≤ (mCut_hermitian hD hs u v).eigenvalues₀ j :=
    EReal.coe_le_coe_iff.mp (hr u v huv).le
  apply (matrixHigh_iff_largest hn (mCut_hermitian hD hs u v)).mpr
  exact hw.trans ((mCut_hermitian hD hs u v).eigenvalues₀_antitone
    (show (⟨0, by simpa using hn⟩ : Fin (Fintype.card (Fin n))) ≤ j from Nat.zero_le _))

theorem sampled_boundary (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (j : Fin (Fintype.card (Fin n))) :
    sampledLimit Γ j hD hs ≤ 0 ∧
    (sampledLimit Γ j hD hs = 0 ↔ j.val + 1 ≤ finrank ℝ (common D)) ∧
    (sampledLimit Γ j hD hs < 0 ↔ finrank ℝ (common D) < j.val + 1) := by
  have he : sampledLimit Γ j hD hs ≤ 0 := by
    by_contra! h
    obtain ⟨a,b,hab⟩ := (spectral_positive_focus hΓ hD hs (sampled_positive j hD hs h)).exists_pair
    exact ha a b hab
  have hk := (sampled_nonneg_iff j hD hs).trans (multiplicity_iff hΓ hD hs ha)
  exact ⟨he, ⟨fun h => hk.mp h.ge, fun h => le_antisymm he (hk.mpr h)⟩,
    by rw [← not_le, hk, not_le]⟩

end Gravity.Parallel
