import Gpt.GravitySlab

/-!
A finite core can witness a single nonzero tidal component, even
when the Ricci trace vanishes identically. A parallel orthonormal screen
gives |(B²)ᵢⱼ| ≤ tr(B²) and Bᵢⱼ² ≤ tr(B²) for symmetric B.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory Filter
open scoped Topology

/-- Scalar component of a matrix Riccati equation with a quadratic remainder. -/
def Probe (m L : ℝ) (Q f D : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (-L) L, f t ^ 2 ≤ m * Q t ∧
    DifferentiableAt ℝ f t ∧ |deriv f t + D t| ≤ Q t

variable {m L B : ℝ} {Q θ R f D : ℝ → ℝ}

theorem Slab.probe (h : Slab m L θ Q R) : Probe m L Q θ R := by
  intro t ht
  have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.trace t ht)) h.dim
  refine ⟨h.trace t ht, (h.ray t ht).differentiableAt, ?_⟩
  rw [(h.ray t ht).deriv, show -(R t + Q t) + R t = -Q t by ring, abs_neg, abs_of_nonneg hn]

theorem Probe.neg (h : Probe m L Q f D) : Probe m L Q (-f) (-D) := by
  intro t ht
  obtain ⟨ht1, ht2, ht3⟩ := h t ht
  refine ⟨by simpa only [Pi.neg_apply, neg_sq], ht2.neg, ?_⟩
  simpa only [deriv.neg, Pi.neg_apply, ← neg_add, abs_neg] using ht3

theorem subcost {x y : ℝ} (hQ : Continuous Q) (hp : ∀ t, 0 ≤ Q t)
    (hx : -B ≤ x) (hxy : x ≤ y) (hy : y ≤ B) :
    (∫ t in x..y, Q t) ≤ cost Q B :=
  intervalIntegral.integral_mono_interval hx hxy hy (Eventually.of_forall hp)
    (hQ.intervalIntegrable _ _)

theorem Probe.small {x y d : ℝ} (h : Probe m L Q f D) (hm : 0 < m)
    (hQ : Continuous Q) (hp : ∀ t, 0 ≤ Q t)
    (hL : B ≤ L) (hx : -B ≤ x) (hxy : x ≤ y) (hy : y ≤ B)
    (hd : 0 < d) (he : cost Q B < (y-x)*d^2 / m) :
    ∃ t ∈ Icc x y, |f t| < d := by
  by_contra! hne
  have base : ∀ t ∈ Icc x y, d ^ 2 / m ≤ Q t := by
    intro t ht
    have hl := pow_le_pow_left₀ hd.le (hne t ht) 2
    rw [sq_abs] at hl
    have htl : t ∈ Icc (-L) L := ⟨(neg_le_neg hL).trans (hx.trans ht.1), ht.2.trans (hy.trans hL)⟩
    exact (div_le_iff₀' hm).mpr (hl.trans (h t htl).1)
  have he' := (intervalIntegral.integral_mono_on hxy intervalIntegrable_const
    (hQ.intervalIntegrable _ _) base).trans (subcost hQ hp hx hxy hy)
  rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc] at he'
  exact he.not_ge he'

theorem Probe.drop {x y c : ℝ} (h : Probe m L Q f D)
    (hQ : Continuous Q) (hp : ∀ t, 0 ≤ Q t)
    (hL : B ≤ L) (hx : -B ≤ x) (hxy : x ≤ y) (hy : y ≤ B)
    (hc : ∀ t ∈ Icc x y, c ≤ D t) :
    f y - f x ≤ cost Q B - (y-x)*c := by
  have sub : Icc x y ⊆ Icc (-L) L :=
    Icc_subset_Icc ((neg_le_neg hL).trans hx) (hy.trans hL)
  have hd : ContinuousOn f (Icc x y) :=
    fun t ht => (h t (sub ht)).2.1.continuousAt.continuousWithinAt
  have hi := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := deriv f) (φ := fun t => Q t - c) hxy hd
    (fun t ht => (h t (sub (Ioo_subset_Icc_self ht))).2.1.hasDerivAt.hasDerivWithinAt)
    (hQ.sub continuous_const).continuousOn.integrableOn_Icc (fun t ht => by
      have hh := Ioo_subset_Icc_self ht
      have he := (abs_le.mp (h t (sub hh)).2.2).2
      linarith [hc t hh])
  rw [intervalIntegral.integral_sub (hQ.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hi
  exact hi.trans (sub_le_sub (subcost hQ hp hx hxy hy) le_rfl)

theorem Probe.local_bound {x c r : ℝ} (h : Probe m L Q f D) (hm : 0 < m)
    (hQ : Continuous Q) (hp : ∀ t, 0 ≤ Q t)
    (hL : B ≤ L) (hx : -B ≤ x) (hy : x + 3*r ≤ B)
    (hc : 0 < c) (hr : 0 < r) (he : ∀ t ∈ Icc x (x + 3*r), c ≤ D t) :
    min (r * (c*r/4)^2 / m) (c*r/4) ≤ cost Q B := by
  by_contra! hn
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hn
  have hd : 0 < c*r/4 := by positivity
  obtain ⟨s, ⟨hs, hs'⟩, hfs⟩ := h.small hm hQ hp hL hx (show x ≤ x+r by linarith)
    (by linarith) hd (by rw [add_sub_cancel_left]; exact h1)
  obtain ⟨t, ⟨ht, ht'⟩, hft⟩ := h.small hm hQ hp hL (by linarith : -B ≤ x+2*r)
    (show x+2*r ≤ x+3*r by linarith) hy hd (by rw [show x+3*r-(x+2*r) = r by ring]; exact h1)
  have hh := h.drop hQ hp hL (hx.trans hs) (by linarith : s ≤ t) (ht'.trans hy)
    (fun z hz => he z ⟨hs.trans hz.1, hz.2.trans ht'⟩)
  have le : r*c ≤ (t-s)*c := mul_le_mul_of_nonneg_right (by linarith) hc.le
  linarith [(abs_lt.mp hfs).2, (abs_lt.mp hft).1]

end Gravity
