import Gpt.GravitySampling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
A one-endpoint estimate. No boundary value at infinity or convergence of
the optical action is assumed. The estimate is in affine length, not in
the parameter of an observer's cutoff procedure.
-/

noncomputable section
namespace Gravity

open MeasureTheory Set Filter

variable {F Q : ℝ → ℝ} {a c m : ℝ}

/-- Expansion pointing toward the centre minus the optical action already spent. -/
def credit (a : ℝ) (F Q : ℝ → ℝ) (x : ℝ) : ℝ := F x - ∫ t in a..x, Q t

def high (a c : ℝ) (F Q : ℝ → ℝ) : Set ℝ :=
  Ici a ∩ {x | c ≤ credit a F Q x}

theorem primitive_hasDeriv (hQ : Continuous Q) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, Q t) (Q x) x :=
  intervalIntegral.integral_hasDerivAt_right (hQ.intervalIntegrable _ _)
    (hQ.stronglyMeasurableAtFilter _ _) hQ.continuousAt

theorem primitive_cont (hQ : Continuous Q) (a : ℝ) :
    Continuous (fun y => ∫ t in a..y, Q t) :=
  continuous_iff_continuousAt.mpr fun x => (primitive_hasDeriv hQ a x).continuousAt

theorem high_closed (hF : Continuous F) (hQ : Continuous Q) (a c : ℝ) :
    IsClosed (high a c F Q) :=
  isClosed_Ici.inter (isClosed_le continuous_const (hF.sub (primitive_cont hQ a)))

/-- Quantitative one-dimensional projection bound obtained by differentiating
`-m / (c + accumulated cost)`. -/
theorem high_volume (hF : Continuous F) (hQ : Continuous Q)
    (h0 : ∀ t, 0 ≤ Q t) (hFQ : ∀ t, F t ^ 2 ≤ m * Q t)
    (hm : 0 < m) (hc : 0 < c) (a : ℝ) :
    volume (high a c F Q) ≤ ENNReal.ofReal (m / c) := by
  let z (x : ℝ) := c + ∫ t in a..x, Q t
  let g (x : ℝ) := m * Q x / z x ^ 2
  have zh : ∀ x, HasDerivAt z (Q x) x := fun x => (primitive_hasDeriv hQ a x).const_add c
  have zc : Continuous z := continuous_iff_continuousAt.mpr fun x => (zh x).continuousAt
  have zp : ∀ x, a ≤ x → 0 < z x := fun x hx =>
    add_pos_of_pos_of_nonneg hc (intervalIntegral.integral_nonneg hx (fun t _ => h0 t))
  have gp : ∀ x, 0 ≤ g x := fun x =>
    div_nonneg (mul_nonneg hm.le (h0 x)) (sq_nonneg _)
  have gd : ∀ x, a ≤ x → HasDerivAt (fun y => -m / z y) (g x) x := by
    intro x hx
    have H := (hasDerivAt_const x (-m)).div (zh x) (zp x hx).ne'
    simpa [g, Pi.div_def] using H
  have dom : ∀ x ∈ high a c F Q, 1 ≤ g x := by
    intro x hx
    have hzx : z x ≤ F x := by
      have hh : c ≤ credit a F Q x := hx.2
      unfold credit at hh
      unfold z
      linarith
    have p := zp x hx.1
    exact (one_le_div (sq_pos_of_pos p)).mpr
      (le_trans (pow_le_pow_left₀ p.le hzx 2) (hFQ x))
  let S (b : ℝ) := high a c F Q ∩ Icc a b
  have seg : ∀ b : ℝ, volume (S b) ≤ ENNReal.ofReal (m / c) := by
    intro b
    by_cases hab : a ≤ b
    · have hgc : ContinuousOn g (Icc a b) :=
        (continuous_const.mul hQ).continuousOn.div (zc.pow 2).continuousOn
          (fun x hx => (sq_pos_of_pos (zp x hx.1)).ne')
      have hg : IntegrableOn g (Icc a b) volume := hgc.integrableOn_Icc
      have sub : S b ⊆ Icc a b := inter_subset_right
      have fin : volume (S b) ≠ ⊤ := (lt_of_le_of_lt (measure_mono sub) measure_Icc_lt_top).ne
      have mes : MeasurableSet (S b) := ((high_closed hF hQ a c).inter isClosed_Icc).measurableSet
      have base : (volume (S b)).toReal ≤ m / c := by
        calc
          _ = ∫ _ in S b, (1 : ℝ) := by simp [measureReal_def]
          _ ≤ ∫ x in S b, g x :=
            setIntegral_mono_on (integrableOn_const fin) (hg.mono_set sub) mes
              (fun x hx => dom x hx.1)
          _ ≤ ∫ x in Icc a b, g x :=
            setIntegral_mono_set hg (Eventually.of_forall gp) (Eventually.of_forall sub)
          _ = ∫ x in a..b, g x := by
            rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
          _ = -m / z b - -m / z a :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun x hx => gd x ((uIcc_of_le hab) ▸ hx : x ∈ Icc a b).1)
              (hgc.intervalIntegrable_of_Icc hab)
          _ ≤ m / c := by
            have hz : z a = c := by simp [z]
            rw [hz, neg_div, neg_div]
            linarith [div_nonneg hm.le (zp b hab).le]
      exact (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal base)
    · simp [S, Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  have mono : Monotone S := fun _ _ h => inter_subset_inter_right _ (Icc_subset_Icc_right h)
  have whole : (⋃ b : ℝ, S b) = high a c F Q := by
    exact Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
      (fun x hx => mem_iUnion.mpr ⟨x, hx, hx.1, le_rfl⟩)
  rw [← whole, mono.measure_iUnion]
  exact iSup_le seg

end Gravity
