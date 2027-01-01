import Gpt.GravityCausalCurve
import Gpt.GravityAffineScale

/-!
The residual calibration freedom is an actual isometry of the
Brinkmann charts and preserves reachability by absolutely continuous
causal paths, including vertical paths. Focusing is immaterial here.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {c d b : ℝ} {p q : Point n}

def clockLinear (n : ℕ) (c : ℝ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (c*p u) (c⁻¹*p v) (trans p)
    map_add' := by intro x y; funext i; cases i <;> simp [co,trans,mul_add]
    map_smul' := by intro a x; funext i; cases i <;> simp [co,trans,mul_left_comm] }

def clockEvent (c d b : ℝ) (p : Point n) : Point n :=
  co (c*p u+d) (c⁻¹*p v+b) (trans p)

theorem clockEvent_eq (c d b : ℝ) (p : Point n) :
    clockEvent c d b p = clockLinear n c p + co d b 0 := by
  funext i
  cases i with
  | u => rfl
  | v => rfl
  | w i => exact (add_zero _).symm

theorem clockEvent_smooth (n : ℕ) (c d b : ℝ) :
    ContDiff ℝ ∞ (clockEvent (n := n) c d b) := by
  rw [funext (clockEvent_eq (n := n) c d b)]
  exact (clockLinear n c).contDiff.add contDiff_const

theorem clockEvent_deriv (c d b : ℝ) (p : Point n) :
    HasFDerivAt (clockEvent c d b) (clockLinear n c) p := by
  rw [funext (clockEvent_eq (n := n) c d b)]
  exact (clockLinear n c).hasFDerivAt.add_const _

theorem clockEvent_left (hc : 0 < c) (d b : ℝ) (p : Point n) :
    clockEvent c⁻¹ (-(c⁻¹*d)) (-(c*b)) (clockEvent c d b p) = p := by
  funext i
  cases i <;> simp [clockEvent,co,trans,mul_add,inv_mul_cancel_left₀ hc.ne',
    mul_inv_cancel_left₀ hc.ne']

theorem clockEvent_right (hc : 0 < c) (d b : ℝ) (p : Point n) :
    clockEvent c d b (clockEvent c⁻¹ (-(c⁻¹*d)) (-(c*b)) p) = p := by
  funext i
  cases i <;> simp [clockEvent,co,trans,mul_add,inv_mul_cancel_left₀ hc.ne',
    mul_inv_cancel_left₀ hc.ne']

theorem clockEvent_bijective (n : ℕ) (hc : 0 < c) (d b : ℝ) :
    Function.Bijective (clockEvent (n := n) c d b) :=
  ⟨Function.LeftInverse.injective (clockEvent_left hc d b),
    Function.RightInverse.surjective (clockEvent_right hc d b)⟩

theorem clockEvent_pair (hc : 0 < c) (hz : D = changeClock c d E)
    (b : ℝ) (p x y : Point n) :
    pair (g E) (clockEvent c d b p) (clockLinear n c x) (clockLinear n c y) =
      pair (g D) p x y := by
  rw [hz,pair_formula,pair_formula]
  change profile E (clockEvent c d b p) * (c*x u) * (c*y u) -
    (c*x u)*(c⁻¹*y v) - (c⁻¹*x v)*(c*y u) + trans x ⬝ᵥ trans y = _
  simp only [clockEvent,profile,changeClock,co,trans_co,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul]
  field_simp

theorem Reach.reclock (h : Reach (g D) p q) (hc : 0 < c) (hz : D = changeClock c d E)
    (b : ℝ) : Reach (g E) (clockEvent c d b p) (clockEvent c d b q) := by
  obtain ⟨a,r,P,har,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    ((clockEvent_smooth n c d b).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
  refine ⟨a,r,clockEvent c d b ∘ P,har,rfl,rfl,
    hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  refine ⟨clockLinear n c k,(clockEvent_deriv c d b (P t)).comp_hasDerivAt t hk,?_,?_,?_⟩
  · exact mul_nonneg hc.le hv.1
  · rw [Function.comp_apply,clockEvent_pair hc hz]
    exact hv.2.1
  · intro he
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hv.2.2 ((mul_eq_zero.mp he).resolve_left hc.ne'))

theorem changeClock_inverse (hc : 0 < c) (hz : D = changeClock c d E) :
    E = changeClock c⁻¹ (-(c⁻¹*d)) D := by
  funext t
  rw [hz,changeClock,changeClock]
  have h : c * (c⁻¹*t + -(c⁻¹*d)) + d = t := by simp [mul_add,mul_inv_cancel_left₀ hc.ne']
  rw [h,smul_smul,← mul_pow,inv_mul_cancel₀ hc.ne',one_pow,one_smul]

theorem clockEvent_reach (hc : 0 < c) (hz : D = changeClock c d E)
    (b : ℝ) (p q : Point n) :
    Reach (g D) p q ↔ Reach (g E) (clockEvent c d b p) (clockEvent c d b q) := by
  refine ⟨fun h => h.reclock hc hz b,fun h => ?_⟩
  have hh := h.reclock (inv_pos.mpr hc) (changeClock_inverse hc hz) (-(c*b))
  rwa [clockEvent_left hc,clockEvent_left hc] at hh

end Gravity.Plane
