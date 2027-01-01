import Gpt.RootCone
import Gpt.RootSpecSharp
import Gpt.RootTraceSharp
import Gpt.RootEndpoint

/-! All ordered tests fail simultaneously on a thin tail. -/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C : ℝ}

theorem isotropic_high {R : ℝ → ℝ} (hn : 0 < n) (hk : k ≤ n) (hm : Mask Γ R) :
    PersistentlyHigh Γ k (isotropic n R) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨r,c,hc,hr⟩ := hm
  refine ⟨r,c/n,div_pos hc hp,?_⟩
  intro u v huv
  refine ⟨⊤,?_,?_⟩
  · simpa using hk
  intro x _
  unfold mCut isotropic
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hr u v huv) hp.le) (self_nonneg x)

theorem simultaneous_example_L1 (hn : 0 < n) (hk : k ≤ n) (hC : 0 < C)
    (ht : ∃ r, ThinStrip (Tail Γ r)) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
      UnitBudget (fun t => |ric D t|) C ∧ DirectionBudget D C ∧
      finrank ℝ (common D) = 0 ∧ PersistentlyHigh Γ k D ∧ ∀ a b, ¬ Conjugate D a b := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨θ,hd,hu,hm,t,ht⟩ := nonzero_tiny_mask hp hC ht
  refine ⟨isotropic n (isoR n θ), ((isoR_smooth hd n).div_const _).smul contDiff_const,
    ?_, ?_, iso_budget hn (shear_free hp hd).ric hu, ?_, isotropic_high hn hk hm,
    isotropic_no_conjugate ((scale_jacobi hp hd).no_segment_zeros (scale_pos _ _))⟩
  · intro s
    unfold IsSymm
    simp [isotropic]
  · rwa [ric_isotropic hn]
  · apply trivial_common (t:=t)
    intro x hx
    rw [isotropic,smul_mulVec,one_mulVec]
    exact smul_ne_zero (div_ne_zero ht hp.ne') hx

theorem directional_iff (hk : 0 < k) (hkn : k ≤ n) (hC : 0 < C) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      DirectionBudget D C → KWeak Γ k D → finrank ℝ (common D) < k → Target D) ↔
      ∀ s, ¬ ThinStrip (Tail Γ s) := by
  refine ⟨?_,fun h _ hD hs => ranks_L1 h hD hs⟩
  intro h r hr
  obtain ⟨D,hd,hs,_,hu,hz,hh,hn⟩ :=
    simultaneous_example_L1 (hk.trans_le hkn) hkn hC ⟨r,hr⟩
  obtain ⟨a,b,he⟩ := (h D hd.continuous hs hu hh.weak (by omega)).exists_pair
  exact hn a b he

#print axioms simultaneous_example_L1
#print axioms directional_iff
end Gravity.Parallel
