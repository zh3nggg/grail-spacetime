import Gpt.RootSpecBudget

/-! Exact criteria at any strictly positive, prescribed budget. -/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {R : ℝ → ℝ} {Γ : ℝ → ℝ → Prop} {C : ℝ}

theorem iso_budget (hn : 0 < n) (hr : Continuous R)
    (hu : UnitBudget (fun t => |R t|) C) : DirectionBudget (isotropic n R) C := by
  refine ⟨_,hr.abs,fun _ => abs_nonneg _,hu,?_⟩
  intro t x
  rw [isotropic,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine mul_le_mul_of_nonneg_right ?_ (self_nonneg x)
  rw [le_div_iff₀ (by linarith : 0 < (n:ℝ))]
  have hh := mul_le_mul_of_nonneg_left hm (abs_nonneg (R t))
  linarith [neg_abs_le (R t)]

theorem spectral_tiny_counterexample (hn : 0 < n) (hC : 0 < C) (hs : ∃ s, ThinStrip (Tail Γ s)) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ DirectionBudget D C ∧ NoKernel D ∧
      SpectralPositive Γ D ∧ ∀ a b, ¬ Conjugate D a b := by
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨θ, hd, hu, he, t, ht⟩ := nonzero_tiny_mask hm hC hs
  refine ⟨isotropic n (isoR n θ), ((isoR_smooth hd n).div_const _).smul contDiff_const,
    ?_, ?_, ?_, Mask.spectral_isotropic hn he, isotropic_no_conjugate
      ((scale_jacobi hm hd).no_segment_zeros (scale_pos _ _))⟩
  · intro s
    unfold IsSymm
    simp [isotropic]
  · exact iso_budget hn (shear_free hm hd).ric hu
  · intro x hx
    refine ⟨t, ?_⟩
    rw [isotropic, smul_mulVec, one_mulVec]
    exact smul_ne_zero (div_ne_zero ht hm.ne') hx

theorem strict_L1_iff (hn : 0 < n) (hC : 0 < C) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      DirectionBudget D C → SpectralPositive Γ D → Target D) ↔ ∀ r, ¬ ThinStrip (Tail Γ r) := by
  refine ⟨?_, fun h _ hD hs => spectral_positive_L1 h hD hs⟩
  intro h r hr
  obtain ⟨D, hd, hs, hu, _, hp, ha⟩ := spectral_tiny_counterexample hn hC ⟨r, hr⟩
  obtain ⟨a, b, hab⟩ := (h D hd.continuous hs hu hp).exists_pair
  exact ha a b hab

theorem weak_L1_iff (hn : 0 < n) (hC : 0 < C) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      DirectionBudget D C → SpectralWeak Γ D → NoKernel D → Target D) ↔ ∀ r, ¬ ThinStrip (Tail Γ r) := by
  refine ⟨?_, fun h _ hD hs => spectral_weak_L1 h hD hs⟩
  intro h r hr
  obtain ⟨D, hd, hs, hu, hk, hp, ha⟩ := spectral_tiny_counterexample hn hC ⟨r, hr⟩
  obtain ⟨a, b, hab⟩ := (h D hd.continuous hs hu hp.weak hk).exists_pair
  exact ha a b hab

#print axioms strict_L1_iff
#print axioms weak_L1_iff
end Gravity.Parallel
