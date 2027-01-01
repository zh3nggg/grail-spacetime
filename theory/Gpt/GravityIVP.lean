import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite-interval initial-value theorem without a smallness requirement
on length times Lipschitz constant. Conjugate the integral equation by
an exponential weight and apply the Banach fixed-point theorem.
-/
noncomputable section
namespace Gravity.IVP
open Set MeasureTheory Real
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b K : ℝ} {F : ℝ → E → E}

theorem weight_cont (K : ℝ) : Continuous (fun t => exp (K*t)) :=
  (continuous_const.mul continuous_id').rexp

theorem weight_integral (K a b : ℝ) :
    (∫ t in a..b, exp (K*t)*K) = exp (K*b) - exp (K*a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (((weight_cont K).mul continuous_const).intervalIntegrable _ _)
  intro x _
  simpa only [mul_one, Pi.mul_apply] using ((hasDerivAt_id' x).const_mul K).exp

def lift (h : a ≤ b) (K : ℝ) (g : C(Icc a b, E)) (s : ℝ) : E :=
  exp (K*s) • g (projIcc a b h s)

theorem lift_cont (h : a ≤ b) (K : ℝ) (g : C(Icc a b, E)) :
    Continuous (lift h K g) :=
  (weight_cont K).smul (g.continuous.comp continuous_projIcc)

theorem lift_dist (h : a ≤ b) (K : ℝ) (f g : C(Icc a b, E)) (s : ℝ) :
    ‖lift h K f s - lift h K g s‖ ≤ exp (K*s) * dist f g := by
  unfold lift
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (exp_pos _).le

def solution (h : a ≤ b) (K : ℝ) (F : ℝ → E → E) (x : E) (g : C(Icc a b, E)) (t : ℝ) : E :=
  x + ∫ s in a..t, F s (lift h K g s)

def Along (F : ℝ → E → E) : Prop :=
  ∀ y : ℝ → E, Continuous y → Continuous (fun s => F s (y s))

variable [CompleteSpace E]

theorem solution_deriv (h : a ≤ b) (K : ℝ) (hF : Along F) (x : E) (g : C(Icc a b, E)) (t : ℝ) :
    HasDerivAt (solution h K F x g) (F t (lift h K g t)) t := by
  have hc := hF _ (lift_cont h K g)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

def transform (h : a ≤ b) (K : ℝ) (hF : Along F) (x : E) (g : C(Icc a b, E)) :
    C(Icc a b, E) where
  toFun t := exp (-(K*t)) • solution h K F x g t
  continuous_toFun := by
    have hc : Continuous (solution h K F x g) :=
      continuous_iff_continuousAt.mpr fun t => (solution_deriv h K hF x g t).continuousAt
    exact (((continuous_const.mul continuous_subtypeVal).neg).rexp).smul
      (hc.comp continuous_subtypeVal)

theorem contraction (h : a ≤ b) (hK : 0 < K) (hF : Along F) (x : E)
    (hl : ∀ s ∈ Icc a b, ∀ u v, ‖F s u - F s v‖ ≤ (K/2) * ‖u-v‖) :
    ContractingWith (1/2 : ℝ≥0) (transform h K hF x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  let d := dist f g / 2
  have hd : 0 ≤ d := by unfold d; positivity
  have cv : Continuous (fun s => exp (K*s) * K * d) :=
    ((weight_cont K).mul continuous_const).mul continuous_const
  have hi : ‖solution h K F x f t - solution h K F x g t‖ ≤
      ∫ s in a..t.val, exp (K*s) * K * d := by
    unfold solution
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((hF _ (lift_cont h K f)).intervalIntegrable _ _)
      ((hF _ (lift_cont h K g)).intervalIntegrable _ _)]
    refine intervalIntegral.norm_integral_le_of_norm_le t.property.1
      (Filter.Eventually.of_forall fun s hs => ?_) (cv.intervalIntegrable _ _)
    refine (hl s ⟨hs.1.le, hs.2.trans t.property.2⟩ _ _).trans ?_
    have he := mul_le_mul_of_nonneg_left (lift_dist h K f g s) (by positivity : 0 ≤ K/2)
    exact he.trans_eq (by unfold d; ring)
  rw [intervalIntegral.integral_mul_const d, weight_integral] at hi
  change dist (exp (-(K*t.val)) • solution h K F x f t)
      (exp (-(K*t.val)) • solution h K F x g t) ≤ _
  rw [dist_smul₀, Real.norm_of_nonneg (exp_pos _).le, dist_eq_norm, exp_neg,
    inv_mul_le_iff₀ (exp_pos _)]
  have he : (↑(1/2 : ℝ≥0) : ℝ) * dist f g = d := by push_cast; unfold d; ring
  rw [he]
  exact hi.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (exp_pos _).le) hd)

/-- Every prescribed initial value has a solution on the whole
specified closed interval. No uniqueness claim is needed below. -/
theorem exists_solution (h : a ≤ b) (hK : 0 < K) (hF : Along F) (x : E)
    (hl : ∀ s ∈ Icc a b, ∀ u v, ‖F s u - F s v‖ ≤ (K/2) * ‖u-v‖) :
    ∃ y : ℝ → E, y a = x ∧ ∀ t ∈ Icc a b, HasDerivAt y (F t (y t)) t := by
  have hc := contraction h hK hF x hl
  let g := hc.fixedPoint (transform h K hF x)
  have he : transform h K hF x g = g := hc.fixedPoint_isFixedPt
  refine ⟨solution h K F x g, by simp [solution], ?_⟩
  intro t ht
  have eq : lift h K g t = solution h K F x g t := by
    have e : exp (-(K*t)) • solution h K F x g t = g ⟨t, ht⟩ :=
      congrArg (fun w : C(Icc a b, E) => w ⟨t, ht⟩) he
    rw [lift, projIcc_of_mem h ht, ← e, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  exact eq ▸ solution_deriv h K hF x g t

end Gravity.IVP
