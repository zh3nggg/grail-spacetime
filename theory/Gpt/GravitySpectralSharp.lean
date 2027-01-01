import Gpt.GravityCore

/-!
Sharp spectral criteria. A nontrivial common kernel forces weak
nonnegativity for every sampled relation; under the strip condition
it is the only way to be weakly nonnegative without any conjugate pair.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem Target.exists_pair (ht : Target D) : ∃ a b, Conjugate D a b := by
  obtain ⟨L, _, ht⟩ := ht
  obtain ⟨t, _, he⟩ := ht (-L-1) (by linarith)
  exact ⟨_, t, he⟩

theorem SpectralPositive.weak (h : SpectralPositive Γ D) : SpectralWeak Γ D := by
  obtain ⟨r, c, hc, hh⟩ := h
  intro ε hε
  refine ⟨r, ?_⟩
  intro u v huv
  obtain ⟨x, hx, he⟩ := hh u v huv
  exact ⟨x, hx, (mul_le_mul_of_nonneg_right (by linarith : -ε ≤ c) (self_nonneg x)).trans he⟩

theorem weak_of_kernel (hD : Continuous D) (hk : ¬ NoKernel D) :
    SpectralWeak Γ D := by
  unfold NoKernel at hk
  push Not at hk
  obtain ⟨x, hx, hz⟩ := hk
  intro ε hε
  refine ⟨0, fun u v _ => ⟨x, hx, ?_⟩⟩
  have he := (formLin x).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (hD.intervalIntegrable (-u) v)
  change (∫ t in -u..v, x ⬝ᵥ (D t *ᵥ x)) = x ⬝ᵥ (mCut D u v *ᵥ x) at he
  rw [← he]
  simp only [hz, dotProduct_zero, intervalIntegral.integral_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (self_nonneg x)

theorem weak_iff_kernel (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b) :
    SpectralWeak Γ D ↔ ¬ NoKernel D := by
  refine ⟨?_, weak_of_kernel hD⟩
  intro hw hk
  obtain ⟨a, b, hab⟩ := (spectral_weak_focus hΓ hD hs hw hk).exists_pair
  exact ha a b hab

theorem Mask.spectral_isotropic {R : ℝ → ℝ} (hn : 0 < n) (hm : Mask Γ R) :
    SpectralPositive Γ (isotropic n R) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨r, c, hc, hr⟩ := hm
  refine ⟨r, c/n, div_pos hc hp, ?_⟩
  intro u v huv
  let x : Fin n → ℝ := fun _ => 1
  have hx : x ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩)
  refine ⟨x, hx, ?_⟩
  unfold mCut isotropic
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hr u v huv) hp.le)
    (self_nonneg x)

theorem spectral_counterexample (hn : 0 < n) (hs : ∃ s, ClosedStrip (Tail Γ s)) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ NoKernel D ∧
      SpectralPositive Γ D ∧ ∀ a b, ¬ Conjugate D a b := by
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
    ?_, ?_, Mask.spectral_isotropic hn he, isotropic_no_conjugate
      ((scale_jacobi hm hd).no_segment_zeros (scale_pos _ _))⟩
  · intro s
    unfold IsSymm
    simp [isotropic]
  · intro x hx
    refine ⟨t, ?_⟩
    rw [isotropic, smul_mulVec, one_mulVec]
    exact smul_ne_zero (div_ne_zero ht hm.ne') hx

theorem strict_iff (hn : 0 < n) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      SpectralPositive Γ D → Target D) ↔ ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  refine ⟨?_, fun h _ hD hs => spectral_positive_focus h hD hs⟩
  intro h r hr
  obtain ⟨D, hd, hs, _, hp, ha⟩ := spectral_counterexample hn ⟨r, hr⟩
  obtain ⟨a, b, hab⟩ := (h D hd.continuous hs hp).exists_pair
  exact ha a b hab

theorem weak_iff (hn : 0 < n) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      SpectralWeak Γ D → NoKernel D → Target D) ↔ ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  refine ⟨?_, fun h _ hD hs => spectral_weak_focus h hD hs⟩
  intro h r hr
  obtain ⟨D, hd, hs, hk, hp, ha⟩ := spectral_counterexample hn ⟨r, hr⟩
  obtain ⟨a, b, hab⟩ := (h D hd.continuous hs hp.weak hk).exists_pair
  exact ha a b hab

end Gravity.Parallel
