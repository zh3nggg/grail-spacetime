import Gpt.GravityMultiplicity

/-!
Sharpness holds at each nonempty rank. One isotropic example makes
all n eigenvalues strictly positive on all deep sampled pairs.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set
open scoped Matrix.Norms.Operator ContDiff

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem isotropic_every_direction (hn : 0 < n) {R : ℝ → ℝ} (hm : Mask Γ R) :
    ∃ r c : ℝ, 0 < c ∧ ∀ u v, Tail Γ r u v → Lower c (mCut (isotropic n R) u v) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨r, c, hc, hr⟩ := hm
  refine ⟨r, c/n, div_pos hc hp, ?_⟩
  intro u v huv x
  unfold mCut isotropic
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hr u v huv) hp.le)
    (self_nonneg x)

theorem simultaneous_example (hn : 0 < n) (hs : ∃ s, ClosedStrip (Tail Γ s)) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ common D = ⊥ ∧
      (∀ a b, ¬ Conjugate D a b) ∧
      ∃ r c : ℝ, 0 < c ∧ ∀ u v, Tail Γ r u v → Lower c (mCut D u v) := by
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Mask Γ (isoR n θ) ∧ ∃ t, isoR n θ t ≠ 0 := by
    by_cases hc : Cofinal Γ
    · obtain ⟨θ, hd, _, _, _, _, he⟩ := smooth_mask hm zero_lt_one hs
      exact ⟨θ, hd, he, he.nonzero hc⟩
    · unfold Cofinal at hc
      push Not at hc
      obtain ⟨r, hr⟩ := hc
      refine ⟨fun _ => 1, contDiff_const,
        ⟨r, 1, zero_lt_one, fun u v huv => (hr u v huv).elim⟩, 0, ?_⟩
      simp [isoR, isoQ, hm.ne']
  obtain ⟨θ, hd, he, t, ht⟩ := hex
  refine ⟨isotropic n (isoR n θ), ((isoR_smooth hd n).div_const _).smul contDiff_const,
    ?_, ?_, isotropic_no_conjugate ((scale_jacobi hm hd).no_segment_zeros (scale_pos _ _)),
    isotropic_every_direction hn he⟩
  · intro s
    unfold IsSymm
    simp [isotropic]
  · apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hn'
    have h := hx t
    rw [isotropic, smul_mulVec, one_mulVec] at h
    exact smul_ne_zero (div_ne_zero ht hm.ne') hn' h

theorem weak_every_rank (hk : k ≤ n)
    (hh : ∃ r c : ℝ, 0 < c ∧ ∀ u v, Tail Γ r u v → Lower c (mCut D u v)) :
    KWeak Γ k D := by
  obtain ⟨r,c,hc,hr⟩ := hh
  intro ε hε
  refine ⟨r, fun u v huv => ⟨⊤, ?_, ?_⟩⟩
  · rwa [finrank_top, Module.finrank_pi, Fintype.card_fin]
  · intro x _
    exact (mul_le_mul_of_nonneg_right (show -ε ≤ c by linarith) (self_nonneg x)).trans
      (hr u v huv x)

theorem multiplicity_universal (hk : 0 < k) (hn : k ≤ n) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) → (∀ a b, ¬ Conjugate D a b) →
      (KWeak Γ k D ↔ k ≤ finrank ℝ (common D))) ↔ ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  refine ⟨?_, fun h _ hD hs ha => multiplicity_iff h hD hs ha⟩
  intro h r hr
  obtain ⟨D, hd, hs, hz, ha, hp⟩ := simultaneous_example (hk.trans_le hn) ⟨r,hr⟩
  have he := (h D hd.continuous hs ha).mp (weak_every_rank hn hp)
  rw [Submodule.finrank_eq_zero.mpr hz] at he
  exact hk.not_ge he

theorem multiplicity_window_iff (hk : 0 < k) (hn : k ≤ n) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) → KWeak Γ k D →
      finrank ℝ (common D) < k → Target D) ↔ ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  refine ⟨?_, fun h _ hD hs => multiplicity_focus h hD hs⟩
  intro h r hr
  obtain ⟨D, hd, hs, hz, ha, hp⟩ := simultaneous_example (hk.trans_le hn) ⟨r,hr⟩
  have ht := h D hd.continuous hs (weak_every_rank hn hp)
    (by rwa [Submodule.finrank_eq_zero.mpr hz])
  obtain ⟨a,b,hab⟩ := ht.exists_pair
  exact ha a b hab

end Gravity.Parallel
