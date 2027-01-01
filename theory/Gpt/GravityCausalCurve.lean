import Gpt.GravityPlaneFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
Causal reachability is defined by absolutely continuous curves,
with their tangents in the closed future cone a.e. Zero velocity
and vertical null segments are allowed. The future orientation
is checked against a unit timelike field of the computed metric.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {G : MetricField n} {p q k : Point n}

def future (G : MetricField n) (p k : Point n) : Prop :=
  0 ≤ k u ∧ pair G p k k ≤ 0 ∧ (k u = 0 → 0 ≤ k v)

def orientation (D : ℝ → Mat n) (p : Point n) : Point n :=
  co 1 ((1 + profile D p)/2) 0

theorem unit_timelike (D : ℝ → Mat n) (p : Point n) :
    pair (g D) p (orientation D p) (orientation D p) = -1 := by
  simp only [pair_formula,orientation,co,trans_co,dotProduct_zero]
  ring

theorem future_iff_time (D : ℝ → Mat n) (p k : Point n) :
    future (g D) p k ↔
      pair (g D) p k k ≤ 0 ∧ pair (g D) p k (orientation D p) ≤ 0 := by
  have he : 2 * k u * pair (g D) p k (orientation D p) =
      pair (g D) p k k - (k u)^2 - trans k ⬝ᵥ trans k := by
    simp only [pair_formula,orientation,co,trans_co,dotProduct_zero]
    ring
  have hx := self_nonneg (trans k)
  constructor
  · rintro ⟨hu,hg,hv⟩
    refine ⟨hg,?_⟩
    rcases hu.eq_or_lt with h|h
    · simp [pair_formula,orientation,h.symm,co,trans_co,hv h.symm]
    · apply nonpos_of_mul_nonpos_right _ (show 0 < 2 * k u by positivity)
      rw [he]
      linarith [sq_nonneg (k u)]
  · rintro ⟨hg,ht⟩
    refine ⟨?_,hg,?_⟩
    · by_contra! h
      have hh := mul_nonneg_of_nonpos_of_nonpos (show 2 * k u ≤ 0 by linarith) ht
      linarith [sq_pos_of_ne_zero h.ne]
    · intro h
      simpa [pair_formula,orientation,co,trans_co,h] using ht

theorem future.vertical (h : future (g D) p k) (hu : k u = 0) : trans k = 0 := by
  have hg := h.2.1
  simp [pair_formula,hu] at hg
  exact dotProduct_self_eq_zero.mp (le_antisymm hg (self_nonneg _))

def Reach (G : MetricField n) (p q : Point n) : Prop :=
  ∃ (a b : ℝ) (P : ℝ → Point n), a ≤ b ∧ P a = p ∧ P b = q ∧
    AbsolutelyContinuousOnInterval P a b ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), ∃ k, HasDerivAt P k t ∧ future G (P t) k

def diamond (G : MetricField n) (p q : Point n) : Set (Point n) :=
  {z | Reach G p z ∧ Reach G z q}

def CompactDiamonds (G : MetricField n) : Prop :=
  ∀ p q, IsCompact (diamond G p q)

def CausalOrder (G : MetricField n) : Prop :=
  (∀ p, Reach G p p) ∧ (∀ p q z, Reach G p q → Reach G q z → Reach G p z) ∧
    ∀ p q, Reach G p q → Reach G q p → p = q

theorem Reach.nondec (h : Reach G p q) {f : Point n → ℝ} (hf : ContDiff ℝ 1 f)
    (hr : ∀ {P : ℝ → Point n} {t : ℝ} {w : Point n}, HasDerivAt P w t →
      future G (P t) w → ∃ d : ℝ, HasDerivAt (f ∘ P) d t ∧ 0 ≤ d) :
    f p ≤ f q := by
  obtain ⟨a,b,P,hab,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hf.locallyLipschitz.locallyLipschitzOn
  have he := hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP
  change (f ∘ P) a ≤ (f ∘ P) b
  rw [← sub_nonneg,← he.integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hab
  filter_upwards [ht] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  obtain ⟨d,hd,h₀⟩ := hr hk hv
  rw [hd.deriv]
  exact h₀

theorem Reach.u_le (h : Reach G p q) : p u ≤ q u :=
  h.nondec (f := fun z => z u) (contDiff_apply ℝ _ u)
    fun hp hk => ⟨_,hasDerivAt_pi.mp hp u,hk.1⟩

theorem reach_of_curve {a b : ℝ} {P : ℝ → Point n} (hab : a ≤ b)
    (hp : ContDiff ℝ 1 P) (h : ∀ t, ∃ k, HasDerivAt P k t ∧ future G (P t) k) :
    Reach G (P a) (P b) :=
  ⟨a,b,P,hab,rfl,rfl,hp.contDiffOn.absolutelyContinuousOnInterval,Eventually.of_forall h⟩

end Gravity.Plane
