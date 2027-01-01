import Gpt.RootDichotomy
import Gpt.GravityFocus

/-! Sharp examples use arbitrarily little absolute trace per unit interval. -/
noncomputable section
namespace Gravity

open MeasureTheory Set
open scoped ContDiff

variable {m ε : ℝ} {Γ : ℝ → ℝ → Prop}

theorem nonzero_tiny_mask (hm : 0 < m) (he : 0 < ε) (hs : ∃ s, ThinStrip (Tail Γ s)) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ UnitBudget (fun t => |isoR m θ t|) ε ∧
      Mask Γ (isoR m θ) ∧ ∃ t, isoR m θ t ≠ 0 := by
  by_cases hc : Cofinal Γ
  · obtain ⟨θ,hd,hu,h⟩ := tiny_of_thin_tail hm he hs
    exact ⟨θ,hd,hu,h,h.nonzero hc⟩
  unfold Cofinal at hc
  push Not at hc
  obtain ⟨r, hr⟩ := hc
  let θ : ℝ → ℝ := fun _ => Real.sqrt (ε*m)
  have heq (t) : isoR m θ t = -ε := by
    simp [isoR,isoQ,θ,Real.sq_sqrt (mul_pos he hm).le,hm.ne']
  refine ⟨θ,contDiff_const,?_,⟨r,1,zero_lt_one,fun u v h => (hr u v h).elim⟩,
    0,by rw [heq]; exact neg_ne_zero.mpr he.ne'⟩
  intro a b _ hw
  simp_rw [heq,abs_neg,abs_of_pos he,intervalIntegral.integral_const,smul_eq_mul]
  exact mul_le_of_le_one_left he.le hw

namespace Parallel
open Matrix
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem tiny_tidal (hn : 0 < n) (he : 0 < ε) (hs : ∃ s, ThinStrip (Tail Γ s)) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
      UnitBudget (fun t => |ric D t|) ε ∧ Mask Γ (ric D) ∧
      (∃ t, D t ≠ 0) ∧ ∀ a b, ¬ Conjugate D a b := by
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨θ, hd, hu, he, t, ht⟩ := nonzero_tiny_mask hm he hs
  refine ⟨isotropic n (isoR n θ), ((isoR_smooth hd n).div_const _).smul contDiff_const,
    ?_, ?_, ?_, ⟨t, ?_⟩, isotropic_no_conjugate ((scale_jacobi hm hd).no_segment_zeros
      (scale_pos _ _))⟩
  · intro s
    unfold IsSymm
    simp [isotropic]
  · rwa [ric_isotropic hn]
  · rwa [ric_isotropic hn]
  · intro hz
    apply ht
    rw [← ric_isotropic hn (isoR n θ), ric, hz, trace_zero]

#print axioms tiny_tidal
end Parallel
end Gravity
