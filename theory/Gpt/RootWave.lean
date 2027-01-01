import Gpt.RootDichotomy
import Gpt.GravityWaveGeometry
import Gpt.GravityAuditWidths

/-!
Countermodels to a variable-width reading of a ray-wise averaged
curvature condition. This makes no assertion about any mass theorem,
asymptotically flat spacetimes, vacuum waves, or all geodesics.
-/

noncomputable section
namespace Gravity.Wave
open Axis Set
open scoped ContDiff

theorem tiny_wave_mask {ε : ℝ} (he : 0 < ε) {Γ : ℝ → ℝ → Prop} (hc : Cofinal Γ)
    (hs : ∃ s, ThinStrip (Tail Γ s)) :
    ∃ k θ : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ θ ∧
      nullAffineAxis (g k) (inverse k) ∧ generic (g k) (inverse k) ∧
      ¬ hasConjugates (g k) (inverse k) ∧
      Optical 2 θ (isoQ 2 θ) (alongRic (g k) (inverse k)) ∧
      UnitBudget (fun t => |alongRic (g k) (inverse k) t|) ε ∧
      Mask Γ (alongRic (g k) (inverse k)) := by
  obtain ⟨θ, hd, hu, hm⟩ :=
    tiny_of_thin_tail (m := 2) (by norm_num) he hs
  let k := tidal 2 (isoR 2 θ)
  have hk : ContDiff ℝ ∞ k := (isoR_smooth hd 2).neg.div_const 2
  have dk := hk.differentiable (by simp)
  have e : alongRic (g k) (inverse k) = isoR 2 θ := by
    funext t
    rw [alongRic, ray_ricci dk]
    unfold k tidal
    ring
  obtain ⟨t, ht⟩ := hm.nonzero hc
  have kn : k t ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht) (by norm_num)
  have hj : NoSegmentZeros k :=
    (scale_jacobi (by norm_num : (0:ℝ) < 2) hd).no_segment_zeros (scale_pos 2 θ)
  refine ⟨k, θ, hk, hd, axis_geodesic dk, axis_generic dk kn, axis_no_conjugates dk hj, ?_⟩
  rw [e]
  exact ⟨shear_free (by norm_num) hd, hu, hm⟩

#print axioms tiny_wave_mask
end Gravity.Wave
