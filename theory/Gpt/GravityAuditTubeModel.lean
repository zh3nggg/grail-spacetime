import Gpt.GravityAuditTubePrices
import Gpt.GravityAuditTubePulse
import Gpt.GravityAuditConformalChart
import Gpt.GravityObservation

/-!
Inverse model for an arbitrary positive continuous aperture that is
not wide. It has compact phase support, arbitrarily small total
absolute null energy and a strictly negative full null integral.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis Gravity.Plane.Conformal
open QEI Real Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {W T b : ℝ → ℝ} {M α ε : ℝ}

theorem protect (hW : ∀ t, 0 < W t)
    (hm : 0 < M) (hM : ∀ t ∈ Icc (-2:ℝ) 2, W t ≤ M)
    (hb : ∀ t, |b t| ≤ 1/M) (hz : ∀ t, 2 ≤ |t| → b t = 0) :
    Protected W (prescribedShape (1 : Mat n) 0 b) := by
  intro p hp
  have hw := hW (p u)
  have hn := self_nonneg (trans p)
  unfold Inside at hp
  have hv : |p v| < W (p u) := by
    apply lt_of_pow_lt_pow_left₀ 2 hw.le
    rw [sq_abs]
    linarith
  have hx : |b (p u) * (trans p ⬝ᵥ trans p)| ≤ W (p u) := by
    rcases le_or_gt 2 |p u| with ht|ht
    · simp [hz _ ht,hw.le]
    rw [abs_mul,abs_of_nonneg hn]
    calc
      _ ≤ 1/M * W (p u)^2 :=
        mul_le_mul (hb _) (by linarith [sq_nonneg (p v)]) hn (by positivity)
      _ ≤ W (p u) := by
        rw [one_div,inv_mul_le_iff₀ hm]
        nlinarith [hM (p u) (abs_le.mp ht.le)]
  simp only [height,prescribedShape,zero_add,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,smul_eq_mul]
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hv).1,(abs_le.mp hx).2],
    by linarith [(abs_lt.mp hv).2,(abs_le.mp hx).1]⟩

structure Example (W : ℝ → ℝ) (α ε : ℝ) (D : ℝ → Mat n) (T : ℝ → ℝ) : Prop where
  observed : Observed D
  trace : ric D = fun t => α*T t
  source : ContDiff ℝ ∞ T
  support : ∀ t, 2 < |t| → D t = 0 ∧ T t = 0
  absolute : (∫ t, |T t|) < ε
  negative : (∫ t, T t) < 0
  null : NullLaw W D (radiation T)
  energy : EnergyLaw W D (radiation T)

theorem example_of_narrow (hn : 0 < n) (hα : 0 < α) (he : 0 < ε)
    (hw : Continuous W) (hW : ∀ t, 0 < W t) (h : ¬ Wide W) :
    ∃ (D : ℝ → Mat n) (T : ℝ → ℝ), Example W α ε D T := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hw.continuousOn (s := Icc (-2:ℝ) 2))).bddAbove
  let m := max M 1
  have hm : 0 < m := zero_lt_one.trans_le (le_max_right _ _)
  have h₁ (t : ℝ) (ht : t ∈ Icc (-2:ℝ) 2) : W t ≤ m :=
    (hM (mem_image_of_mem W ht)).trans (le_max_left _ _)
  obtain ⟨δ,hδ,hl⟩ := graph_small hw h allowance_pos
  let c : ℝ := n/α
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨b,hb,hz,hb',ho,hi,ht⟩ := pulse_price (show 0 < min δ (ε/2)/c by positivity)
    (show 0 < 1 / m by positivity)
  let T (t : ℝ) := c * isoR 1 b t
  have hT : ContDiff ℝ ∞ T := contDiff_const.mul (isoR_smooth hb 1)
  have h₀ (t : ℝ) (ht : 2 < |t|) : T t = 0 := by simp [T,ho t ht]
  have hi' : (∫ t, |T t|) ≤ min δ (ε/2) := by
    simp only [T,abs_mul,abs_of_pos hc,integral_const_mul]
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp hi
  have hg := hl T hT.continuous h₀ (hi'.trans (min_le_left _ _))
  obtain ⟨hd,hs,hB⟩ := tide_regular n hb
  have hp := protect (n := n) hW hm h₁ hb' hz
  obtain ⟨hN,hE⟩ := hg.geodesics hp hB (hd.differentiable (by simp)) hs
  have ha := (whole_iff_disconjugate hd.continuous hs).mp ⟨_,hB⟩
  refine ⟨tide n b,T,(observed_iff _).mpr ⟨hd,hs,ha⟩,?_,hT,?_,
    (hi'.trans (min_le_right _ _)).trans_lt (by linarith),?_,hN,hE⟩
  · funext t
    simp [ric,tide,Matrix.trace_smul,T,c]
    field_simp
  · intro t h'
    exact ⟨by simp [tide,ho _ h'],h₀ _ h'⟩
  · unfold T
    rw [integral_const_mul]
    exact mul_neg_of_pos_of_neg hc ht

end Gravity.Tube
