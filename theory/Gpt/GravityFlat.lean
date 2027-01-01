import Gpt.GravityJacobi

/-!
Flat FLRW restricted to a comoving-momentum-one affine light ray.
For m = D-2, dt/dλ = 1/a, so da/dλ = H. Units 8πG = 1 and Λ = 0.
The fluid is reconstructed, with no equation of state assumed.
This file proves implications between reduced equations, not a theorem
on an arbitrary Lorentzian manifold.
-/

noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ContDiff

structure Flat (m : ℝ) (a H ρ p : ℝ → ℝ) : Prop where
  dim : 0 < m
  pos : ∀ t, 0 < a t
  pressure : Continuous p
  expansion : ∀ t, HasDerivAt a (H t) t
  friedmann : ∀ t, ρ t = m * (m + 1) / 2 * H t ^ 2
  evolution : ∀ t, HasDerivAt H (-(ρ t + p t) / (m * a t)) t

def nullSource (a ρ p : ℝ → ℝ) (t : ℝ) := (ρ t + p t) / a t ^ 2
def screenRate (m : ℝ) (a H : ℝ → ℝ) (t : ℝ) := m * H t / a t

variable {m ε : ℝ} {a H ρ p : ℝ → ℝ} {Γ : ℝ → ℝ → Prop}

theorem Flat.continuity (h : Flat m a H ρ p) (t : ℝ) :
    HasDerivAt ρ (-(m + 1) * H t * (ρ t + p t) / a t) t := by
  have he : ρ = fun x => m * (m + 1) / 2 * H x ^ 2 := funext h.friedmann
  have hr := ((h.evolution t).pow 2).const_mul (m * (m + 1) / 2)
  have heq : -(m + 1) * H t * (ρ t + p t) / a t =
      m * (m + 1) / 2 * ((2 : ℝ) * H t ^ (2 - 1 : ℕ) * (-(ρ t + p t) / (m * a t))) := by
    have := h.dim
    have := h.pos t
    norm_num
    field_simp
    ring
  rw [heq]
  rw [he] at hr ⊢
  simpa using hr

theorem Flat.optical (h : Flat m a H ρ p) :
    Optical m (screenRate m a H) (isoQ m (screenRate m a H)) (nullSource a ρ p) := by
  have ca := continuous_iff_continuousAt.mpr fun t => (h.expansion t).continuousAt
  have cH := continuous_iff_continuousAt.mpr fun t => (h.evolution t).continuousAt
  have cρ := continuous_iff_continuousAt.mpr fun t => (h.continuity t).continuousAt
  have ct : Continuous (screenRate m a H) :=
    (continuous_const.mul cH).div ca (fun t => (h.pos t).ne')
  have hm := h.dim
  refine ⟨hm, (ct.pow 2).div_const _,
    (cρ.add h.pressure).div (ca.pow 2) (fun t => pow_ne_zero _ (h.pos t).ne'), ?_, ?_⟩
  · intro t
    unfold isoQ
    rw [mul_div_cancel₀ _ hm.ne']
  · intro t
    have ha := h.pos t
    convert ((h.evolution t).const_mul m).div (h.expansion t) ha.ne' using 1
    · rfl
    unfold isoQ screenRate nullSource
    field_simp
    ring

theorem Flat.jacobi (h : Flat m a H ρ p) : Jacobi (tidal m (nullSource a ρ p)) a := by
  refine ⟨fun t => (h.expansion t).differentiableAt, ?_⟩
  intro t
  have he : deriv a = H := funext fun s => (h.expansion s).deriv
  rw [he]
  have hm := h.dim
  have ha := h.pos t
  convert h.evolution t using 1
  unfold tidal nullSource
  field_simp

theorem Flat.static (h : Flat m a H ρ p) (hd : Detects m Γ)
    (hs : SampledANCC Γ (nullSource a ρ p)) :
    (∀ t, a t = a 0) ∧ (∀ t, H t = 0) ∧ (∀ t, ρ t = 0) ∧ (∀ t, p t = 0) := by
  obtain ⟨_, hz, hz'⟩ := hd.rigidity h.optical hs
  have hH : ∀ t, H t = 0 := by
    intro t
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (hz t)).resolve_right
      (h.pos t).ne')).resolve_left h.dim.ne'
  have hρ : ∀ t, ρ t = 0 := fun t => by rw [h.friedmann, hH]; ring
  refine ⟨fun t => is_const_of_deriv_eq_zero
    (fun s => (h.expansion s).differentiableAt)
    (fun s => (h.expansion s).deriv.trans (hH s)) t 0, hH, hρ, ?_⟩
  intro t
  have he := (div_eq_zero_iff.mp (hz' t)).resolve_right (pow_ne_zero _ (h.pos t).ne')
  linarith [hρ t]

/-- Every integrable smooth expansion profile has a positive, global
affine scale and a perfect fluid solving the reduced Einstein equations. -/
theorem flat_of_profile {θ : ℝ → ℝ} (hm : 0 < m) (hθ : ContDiff ℝ ∞ θ) :
    ∃ H ρ p : ℝ → ℝ, Flat m (scale m θ) H ρ p ∧
      screenRate m (scale m θ) H = θ ∧ nullSource (scale m θ) ρ p = isoR m θ ∧
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ p := by
  let a := scale m θ
  let H := deriv a
  let ρ (t : ℝ) := m * (m + 1) / 2 * H t ^ 2
  let p (t : ℝ) := a t ^ 2 * isoR m θ t - ρ t
  have ap : ∀ t, 0 < a t := scale_pos m θ
  have da : ContDiff ℝ ∞ a := scale_smooth hθ m
  have dH : ContDiff ℝ ∞ H := (contDiff_infty_iff_deriv.mp da).2
  have dρ : ContDiff ℝ ∞ ρ := contDiff_const.mul (dH.pow 2)
  have dp : ContDiff ℝ ∞ p := ((da.pow 2).mul (isoR_smooth hθ m)).sub dρ
  have hj := scale_jacobi hm hθ
  have hp : ∀ t, ρ t + p t = a t ^ 2 * isoR m θ t := fun t => by unfold p; ring
  refine ⟨H, ρ, p, ⟨hm, ap, dp.continuous, fun t => (hj.1 t).hasDerivAt,
    fun _ => rfl, ?_⟩, ?_, ?_, dH, dρ, dp⟩
  · intro t
    rw [hp]
    change HasDerivAt H (-(a t ^ 2 * isoR m θ t) / (m * a t)) t
    have ha := ap t
    convert hj.2 t using 1
    unfold tidal
    change -(a t ^ 2 * isoR m θ t) / (m * a t) = -isoR m θ t / m * a t
    field_simp
  · funext t
    change m * deriv (scale m θ) t / scale m θ t = θ t
    rw [(scale_hasDeriv hθ.continuous m t).deriv]
    have ha := scale_pos m θ t
    field_simp
  · funext t
    change (ρ t + p t) / a t ^ 2 = isoR m θ t
    rw [hp, mul_div_cancel_left₀ _ (pow_ne_zero _ (ap t).ne')]

/-- The mask can be realized by smooth, nonstatic FLRW matter data
on the entire affine line, with the scale uniformly near 1. -/
theorem flat_mask (hm : 0 < m) (hε : 0 < ε) (hc : Cofinal Γ)
    (hs : ∃ s, ClosedStrip (Tail Γ s)) :
    ∃ a H ρ p : ℝ → ℝ, Flat m a H ρ p ∧
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ p ∧
      (∀ t, Real.exp (-ε) < a t ∧ a t < Real.exp ε) ∧
      (∀ t, |screenRate m a H t| ≤ m * ε) ∧
      (∃ t, 0 < ρ t) ∧ Mask Γ (nullSource a ρ p) ∧
      Disconjugate (tidal m (nullSource a ρ p)) := by
  obtain ⟨θ, hd, hi, hb, hi', _, mask⟩ := smooth_mask hm hε hs
  obtain ⟨H, ρ, p, h, ht, he, dH, dρ, dp⟩ := flat_of_profile hm hd
  rw [← he] at mask
  refine ⟨scale m θ, H, ρ, p, h, scale_smooth hd m, dH, dρ, dp,
    scale_bounds hm hi hi', by rwa [ht], ?_, mask, h.jacobi.no_pair h.pos⟩
  have hn : ∃ t, H t ≠ 0 := by
    by_contra! hz
    obtain ⟨s, hs'⟩ := mask.nonzero hc
    have h0 : HasDerivAt H 0 s := by
      rw [show H = fun _ => 0 from funext hz]
      exact hasDerivAt_const _ _
    have heq := (h.evolution s).unique h0
    have hsum := neg_eq_zero.mp ((div_eq_zero_iff.mp heq).resolve_right
      (mul_ne_zero hm.ne' (h.pos s).ne'))
    exact hs' (by unfold nullSource; rw [hsum, zero_div])
  obtain ⟨s, hne⟩ := hn
  exact ⟨s, by rw [h.friedmann]; positivity⟩

end Gravity
