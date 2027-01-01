import Gpt.GravityMProjection
import Gpt.GravityFocus

/-!
Sample-dependent Rayleigh directions. For strict positive lower
bounds no nondegeneracy of the source is needed. The all-pairs case
matches Došlý's positive two-ended condition in quadratic form.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a d e r : ℝ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

def SpectralPositive (Γ : ℝ → ℝ → Prop) (D : ℝ → Mat n) : Prop :=
  ∃ r c : ℝ, 0 < c ∧ ∀ u v, Tail Γ r u v → MatrixHigh c (mCut D u v)

def SpectralWeak (Γ : ℝ → ℝ → Prop) (D : ℝ → Mat n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, ∀ u v, Tail Γ r u v → MatrixHigh (-ε) (mCut D u v)

def Long (D : ℝ → Mat n) : Prop :=
  ∀ K : ℝ, ∃ L, K ≤ L ∧ ∃ B, Beam L B D

def Target (D : ℝ → Mat n) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ a, a < -L → ∃ t ∈ Icc (-L) L, Conjugate D a t

theorem target_of_not_long (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (h : ¬ Long D) :
    Target D := by
  unfold Long at h
  push Not at h
  obtain ⟨K, hK⟩ := h
  let L := max K 1
  have hl : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨L, hl, ?_⟩
  intro a ha
  obtain ⟨J, V, hv⟩ := exists_vertex hD (by linarith : a ≤ L)
  have he : ∃ t ∈ Icc (-L) L, (J t).det = 0 := by
    by_contra! hreg
    exact hK L (le_max_left _ _) _ (hv.beam hs ha.le le_rfl hreg)
  obtain ⟨t, ht, hzero⟩ := he
  exact ⟨t, ht, hv.conjugate (ha.trans_le ht.1) ht.2 hzero⟩

/-- Matrix primitive buffers permit a uniform global cover even when
the beams have unrelated launch times or intermediate conjugate points
outside their inspected segments. -/
theorem finite_spectral_strip (hD : Continuous D) (ha : 0 ≤ a) (hd : 0 < d)
    (hb : ∀ K : ℝ, ∃ L, K ≤ L ∧ ∃ B, Beam L B D ∧ Lower e (mEnergy B a))
    (hr : ∀ u v, Tail Γ r u v → MatrixHigh (4*d-e) (mCut D u v)) :
    ClosedStrip (Tail Γ (max r (a+1))) := by
  have hc : ∀ K : ℝ, ∃ S T : Set ℝ,
      volume S ≤ ENNReal.ofReal ((n:ℝ) / d) ∧ volume T ≤ ENNReal.ofReal ((n:ℝ) / d) ∧
      ∀ p ∈ Icc a K, ∀ q ∈ Icc a K, MatrixHigh (d+d-e) (mCut D p q) →
        p ∈ S ∨ q ∈ T := by
    intro K
    obtain ⟨L, hL, B, ho, he⟩ := hb (max a K)
    obtain ⟨ha', hk⟩ := max_le_iff.mp hL
    obtain ⟨S, T, hS, hT, hs⟩ := ho.matrix_projection hD ha ha' hd he
    exact ⟨S, T, hS, hT, fun p hp q hq =>
      hs p (Icc_subset_Icc_right hk hp) q (Icc_subset_Icc_right hk hq)⟩
  choose S T hS hT hs using hc
  have hbar : ∀ u v, Tail Γ (max r (a+1)) u v → ∀ᶠ K : ℝ in atTop,
      ∀ p ∈ band (mLeft D) d u, ∀ q ∈ band (mRight D) d v, p ∈ S K ∨ q ∈ T K := by
    rintro u v ⟨huv, hu, hv⟩
    obtain ⟨ru, au⟩ := max_le_iff.mp hu
    obtain ⟨rv, av⟩ := max_le_iff.mp hv
    have hh := hr u v ⟨huv, ru, rv⟩
    filter_upwards [eventually_ge_atTop (u+1), eventually_ge_atTop (v+1)] with K hku hkv
    intro p hp q hq
    obtain ⟨p1, p2⟩ := abs_lt.mp hp.1
    obtain ⟨q1, q2⟩ := abs_lt.mp hq.1
    exact hs K p ⟨by linarith, by linarith⟩ q ⟨by linarith, by linarith⟩
      (MatrixHigh.stable hD hh hp hq)
  obtain ⟨X, Y, hx, hy, hx', hy', he⟩ := glue_rectangles
    (band_neighborhoods (mLeft_cont hD) hd) (band_neighborhoods (mRight_cont hD) hd)
    (Eventually.of_forall hS) (Eventually.of_forall hT) hbar
  exact ⟨X, Y, hx, hy, (lt_of_le_of_lt hx' ENNReal.ofReal_lt_top).ne,
    (lt_of_le_of_lt hy' ENNReal.ofReal_lt_top).ne, he⟩

theorem spectral_positive_focus (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (hpos : SpectralPositive Γ D) :
    Target D := by
  obtain ⟨r, c, hc, hr⟩ := hpos
  apply target_of_not_long hD hs
  intro hl
  have hh : ∀ K : ℝ, ∃ L, K ≤ L ∧ ∃ B, Beam L B D ∧ Lower 0 (mEnergy B 0) := by
    intro K
    obtain ⟨L, hL, B, ho⟩ := hl K
    exact ⟨L, hL, B, ho, by simp [Lower, mEnergy]⟩
  apply hΓ (max r (0+1))
  refine finite_spectral_strip hD le_rfl (show 0 < c/4 by linarith) hh ?_
  rwa [show 4*(c/4)-0 = c by ring]

end Gravity.Parallel
