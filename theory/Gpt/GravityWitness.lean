import Gpt.GravityOptical
import Gpt.GravityPlateau
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-!
Sharpness of the strip criterion, already in the smooth, shear-free
class. The countermodel may be chosen small in both L¹ and L∞ expansion.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ContDiff

def isoQ (m : ℝ) (θ : ℝ → ℝ) (t : ℝ) := θ t ^ 2 / m
def isoR (m : ℝ) (θ : ℝ → ℝ) (t : ℝ) := -(deriv θ t + isoQ m θ t)

def Mask (Γ : ℝ → ℝ → Prop) (R : ℝ → ℝ) : Prop :=
  ∃ r δ : ℝ, 0 < δ ∧ ∀ u v, Tail Γ r u v → δ ≤ cut R u v

variable {Γ : ℝ → ℝ → Prop} {m ε : ℝ} {θ Q R : ℝ → ℝ}

theorem Mask.sampled (h : Mask Γ R) : SampledANCC Γ R := by
  obtain ⟨r, δ, hδ, ht⟩ := h
  exact fun ε hε => ⟨r, fun u v huv => le_trans (by linarith : -ε ≤ δ) (ht u v huv)⟩

theorem Mask.nonzero (h : Mask Γ R) (hc : Cofinal Γ) : ∃ t, R t ≠ 0 := by
  by_contra! hz
  obtain ⟨r, δ, hδ, ht⟩ := h
  obtain ⟨u, v, huv⟩ := hc r
  have hp := ht u v huv
  simp [cut, hz] at hp
  exact (not_le.mpr hδ) hp

theorem shear_free (hm : 0 < m) (hθ : ContDiff ℝ ∞ θ) :
    Optical m θ (isoQ m θ) (isoR m θ) := by
  have hQ : Continuous (isoQ m θ) := (hθ.continuous.pow 2).div_const _
  refine ⟨hm, hQ, ((hθ.continuous_deriv (by simp)).add hQ).neg, ?_, ?_⟩
  · intro t
    unfold isoQ
    rw [mul_div_cancel₀ _ hm.ne']
  · intro t
    have D := (hθ.differentiable (by simp) t).hasDerivAt
    have he : -(isoR m θ t + isoQ m θ t) = deriv θ t := by unfold isoR; ring
    rw [he]
    exact D

/-- Small amplitude keeps total quadratic action strictly below the
linear boundary gain. The small parameter is independent of the cover. -/
theorem smooth_mask (hm : 0 < m) (hε : 0 < ε)
    (hstrip : ∃ s, ClosedStrip (Tail Γ s)) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Integrable θ ∧
      (∀ t, |θ t| ≤ m * ε) ∧ (∫ t, ‖θ t‖) < m * ε ∧
      Integrable (isoQ m θ) ∧ Mask Γ (isoR m θ) := by
  obtain ⟨s, hs⟩ := hstrip
  obtain ⟨f, fd, fi, fi2, fb, gain⟩ := signed_plateaus hs
  let K := ∫ t, f t ^ 2
  let L := ∫ t, ‖f t‖
  have hK : 0 ≤ K := integral_nonneg (fun _ => sq_nonneg _)
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  let d := min (m / (K+1)) (min (m*ε / (L+1)) (m*ε))
  have hd : 0 < d := by unfold d; positivity
  have dk : d * K < m := by
    have e : d ≤ m / (K+1) := min_le_left _ _
    have := (le_div_iff₀ (by linarith : 0 < K + 1)).mp e
    linarith
  have dl : d * L < m * ε := by
    have e : d ≤ m*ε / (L+1) := le_trans (min_le_right _ _) (min_le_left _ _)
    have := (le_div_iff₀ (by linarith : 0 < L + 1)).mp e
    linarith
  have dp : d ≤ m*ε := le_trans (min_le_right _ _) (min_le_right _ _)
  let θ (t : ℝ) := d * f t
  have td : ContDiff ℝ ∞ θ := contDiff_const.mul fd
  have eqQ : isoQ m θ = fun t => (d^2 / m) * f t ^ 2 := by
    funext t
    unfold isoQ θ
    ring
  have qi : Integrable (isoQ m θ) := eqQ.symm ▸ (fi2.const_mul _)
  refine ⟨θ, td, fi.const_mul _, ?_, ?_, qi, ?_⟩
  · intro t
    unfold θ
    rw [abs_mul, abs_of_pos hd]
    exact le_trans (mul_le_of_le_one_right hd.le (fb t)) dp
  · simp_rw [θ, norm_mul, Real.norm_of_nonneg hd.le]
    rw [integral_const_mul]
    exact dl
  · let δ := d - ∫ t, isoQ m θ t
    have hδ : 0 < δ := by
      unfold δ
      rw [eqQ, integral_const_mul, sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hm]
      exact (by nlinarith [mul_lt_mul_of_pos_left dk hd] : d^2 * K < d * m)
    refine ⟨max s 1, δ, hδ, ?_⟩
    rintro u v ⟨huv, hu, hv⟩
    obtain ⟨hus, hu1⟩ := max_le_iff.mp hu
    obtain ⟨hvs, hv1⟩ := max_le_iff.mp hv
    have he := gain u v ⟨⟨huv, hus, hvs⟩, hu1, hv1⟩
    have bound : d ≤ θ (-u) - θ v := by
      unfold θ
      nlinarith [mul_le_mul_of_nonneg_left he hd.le]
    have h := shear_free hm td
    have sub : cut (isoQ m θ) u v ≤ ∫ t, isoQ m θ t := by
      unfold cut
      rw [intervalIntegral.integral_of_le (by linarith : -u ≤ v)]
      exact setIntegral_le_integral qi (Eventually.of_forall h.nonneg)
    rw [h.cut_formula]
    exact sub_le_sub bound sub

theorem Mask.not_detects (h : Mask Γ R) (ho : Optical m θ Q R) :
    ¬ Detects m Γ := by
  obtain ⟨r, δ, hδ, ht⟩ := h
  intro hd
  obtain ⟨u, v, huv, hp⟩ := hd θ Q R ho 0 δ r (by simpa [cost, cut])
  exact (not_lt.mpr (ht u v huv)) hp

/-- Exact characterization. The forward counterexample can always be
taken smooth and shear-free, with arbitrarily small total expansion. -/
theorem detects_iff (hm : 0 < m) :
    Detects m Γ ↔ ∀ s, ¬ ClosedStrip (Tail Γ s) := by
  refine ⟨?_, detects_of_no_strip⟩
  intro hd s hs
  obtain ⟨θ, hθ, _, _, _, _, h⟩ := smooth_mask hm zero_lt_one ⟨s, hs⟩
  exact h.not_detects (shear_free hm hθ) hd

theorem detects_iff_no_strip (hm : 0 < m) (hpos : ∀ u v, Γ u v → 0 ≤ u ∧ 0 ≤ v) :
    Detects m Γ ↔ ¬ ClosedStrip Γ := by
  rw [detects_iff hm]
  simp [closedStrip_tail_iff hpos]

theorem rigidity_iff (hm : 0 < m) (hc : Cofinal Γ) :
    (∀ θ Q R, Optical m θ Q R → SampledANCC Γ R → ∀ t, R t = 0) ↔ Detects m Γ := by
  refine ⟨?_, fun hd _ _ _ h hs => (hd.rigidity h hs).2.2⟩
  intro hr
  rw [detects_iff hm]
  intro s hs
  obtain ⟨θ, hθ, _, _, _, _, h⟩ := smooth_mask hm zero_lt_one ⟨s, hs⟩
  obtain ⟨t, ht⟩ := h.nonzero hc
  exact ht (hr _ _ _ (shear_free hm hθ) h.sampled t)

end Gravity
