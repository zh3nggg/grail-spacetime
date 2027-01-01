import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
The sampling variable is affine null time u. In ds² = -2 du dv + dy² + dz²
an inertial line with zero transverse velocity has v=b+δu, proper
time √(2δ)u and fixed projection k=∂u. The massless timelike bound of
Fewster and Roman (III.10) gives K=1/(96π²) in this normalization.
Here we study the logical force of these scalar tests for any K>0.
No quantum state or semiclassical field equation is presumed.
-/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

abbrev Profile := ℝ → ℝ → ℝ

def penalty (g : ℝ → ℝ) := ∫ u, (deriv (deriv g) u)^2

def sample (T : Profile) (b δ : ℝ) (g : ℝ → ℝ) :=
  ∫ u, T u (b+δ*u) * (g u)^2

structure Test (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g

def Timelike (K : ℝ) (T : Profile) : Prop :=
  ∀ b δ : ℝ, 0 < δ → ∀ g, Test g → -(K/δ)*penalty g ≤ sample T b δ g

lemma penalty_pos (g : ℝ → ℝ) : 0 ≤ penalty g :=
  integral_nonneg (fun _ => sq_nonneg _)

namespace Test
variable (hg : Test g)

include hg

lemma continuous : Continuous g := hg.smooth.continuous

lemma next : Test (_root_.deriv g) :=
  ⟨(contDiff_infty_iff_deriv.mp hg.smooth).2,hg.compact.deriv⟩

lemma compact_square : HasCompactSupport (fun u => g u ^ 2) := by
  simp only [sq]
  exact hg.compact.mul_right (f' := g)

lemma square : Integrable (fun u => (g u)^2) :=
  (hg.continuous.pow 2).integrable_of_hasCompactSupport (hg.compact_square)

lemma weighted {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun u => f u * (g u)^2) :=
  (hf.mul (hg.continuous.pow 2)).integrable_of_hasCompactSupport
    (hg.compact_square.mul_left (f := f))

lemma mean (hab : a < b) :
    ∃ c ∈ Ioo a b, g b - g a = (b-a)*_root_.deriv g c := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope g hab hg.continuous.continuousOn
    (hg.smooth.differentiable (by simp)).differentiableOn
  exact ⟨c,hc,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']⟩

lemma mean_abs (a b : ℝ) :
    ∃ c, |c-a| ≤ |b-a| ∧ g b - g a = (b-a)*_root_.deriv g c := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨c,hc,he⟩ := hg.mean h
    exact ⟨c,by rw [abs_of_pos (sub_pos.mpr hc.1),abs_of_pos (sub_pos.mpr h)]
                linarith [hc.2],he⟩
  · exact ⟨a,by simp [h]⟩
  obtain ⟨c,hc,he⟩ := hg.mean h
  refine ⟨c,?_,?_⟩
  · rw [abs_of_neg (sub_neg.mpr hc.2),abs_of_neg (sub_neg.mpr h)]
    linarith [hc.1]
  · linarith

end Test

lemma diff_sq_aux (hf : Test g) (hab : a ≤ b) :
    (deriv g b - deriv g a)^2 ≤ (b-a)*penalty g := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  let f := deriv (deriv g)
  let c := (deriv g b - deriv g a)/(b-a)
  have hc : Continuous f := hf.next.next.continuous
  have hi : IntervalIntegrable f volume a b := hc.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun t => (f t)^2) volume a b :=
    (hc.pow 2).intervalIntegrable _ _
  have he : (∫ t in a..b, f t) = deriv g b - deriv g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf.next.smooth.differentiable (by simp) t).hasDerivAt) hi
  have hm : (∫ t in a..b, (f t)^2) ≤ penalty g := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hf.next.next.square (Eventually.of_forall (fun _ => sq_nonneg _))
  have hz : (0:ℝ) ≤ ∫ t in a..b, (f t)^2 - (2*c)*f t + c^2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => by nlinarith [sq_nonneg (f t-c)])
  rw [intervalIntegral.integral_add (hs.sub (hi.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hs (hi.const_mul _),intervalIntegral.integral_const_mul,he,
    intervalIntegral.integral_const,smul_eq_mul] at hz
  have hc' : (b-a)*c = deriv g b-deriv g a := mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  rw [← hc'] at hz ⊢
  linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (b-a)),
    mul_le_mul_of_nonneg_left hm (sq_nonneg (b-a))]

lemma diff_sq (hg : Test g) (a b : ℝ) :
    (deriv g b-deriv g a)^2 ≤ |b-a| * penalty g := by
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact diff_sq_aux hg h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,sub_sq_comm]
    exact diff_sq_aux hg h

lemma taylor (hg : Test g) (x y : ℝ) :
    (g y-g x-(y-x)*deriv g x)^2 ≤ |y-x|^3*penalty g := by
  obtain ⟨c,hc,he⟩ := hg.mean_abs x y
  rw [he,← mul_sub,mul_pow,← sq_abs (y-x),pow_succ (|y-x|) 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((diff_sq hg x c).trans
    (mul_le_mul_of_nonneg_right hc (penalty_pos g))) (sq_nonneg _)

#print axioms taylor

end Gravity.QEI

/-! Recovering the value at any point from two nearby measurement
intervals. The second derivative cost excludes affine functions only
after the two values have been taken into account. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

lemma pair_square (s t : ℝ) : (s-t)^2 ≤ 2*(s^2+t^2) := by
  nlinarith [sq_nonneg (s+t)]

lemma local_approx (hg : Test g) (hy : |y-x| ≤ 4*R) :
    (g x + (y-x)*deriv g x)^2 ≤ 2*((g y)^2 + (4*R)^3*penalty g) := by
  have he := (taylor hg x y).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 3) (penalty_pos g))
  calc
    _ = (g y-(g y-g x-(y-x)*deriv g x))^2 := by ring
    _ ≤ _ := (pair_square _ _).trans (by gcongr)

lemma interpolate (hg : Test g) (hR : 0 < R)
    (hy : |y-x| ≤ 4*R) (hz : |z-x| ≤ 4*R) (hd : R ≤ |z-y|) :
    (g x)^2 ≤ 64*((g y)^2 + (g z)^2) + 8192*R^3*penalty g := by
  have he (v w : ℝ) (hv : |v-x| ≤ 4*R) (hw : |w-x| ≤ 4*R) :
      ((v-x)*(g x + (w-x)*deriv g x))^2 ≤
        (4*R)^2 * (2*((g w)^2 + (4*R)^3*penalty g)) := by
    rw [mul_pow,← sq_abs (v-x)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv 2) (local_approx hg hw)
      (sq_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
  calc
    _ ≤ |z-y|^2 * (g x)^2 := by gcongr
    _ = ((z-x)*(g x+(y-x)*deriv g x) - (y-x)*(g x+(z-x)*deriv g x))^2 := by
      rw [sq_abs]
      ring
    _ ≤ _ := (pair_square _ _).trans (by linarith only [he y z hy hz,he z y hz hy])

lemma small_point {P : ℝ → ℝ} (hg : Test g) (hp : Continuous P) (hn : ∀ s, 0 ≤ P s)
    (hab : a ≤ b) (h : ∀ y ∈ Icc a b, t ≤ P y) :
    ∃ y ∈ Icc a b, (b-a)*t*(g y)^2 ≤ ∫ s, P s*(g s)^2 := by
  obtain ⟨y,hy,hy'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (hg.continuous.pow 2).continuousOn
  have hi := hg.weighted hp
  refine ⟨y,hy,?_⟩
  have hf : (∫ _ in Icc a b, t*(g y)^2) ≤ ∫ s in Icc a b, P s * (g s)^2 := by
    refine setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne)) hi.integrableOn
      measurableSet_Icc ?_
    intro z hz
    exact mul_le_mul (h z hz) (hy' hz) (sq_nonneg _) (hn _)
  rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul,← mul_assoc] at hf
  exact hf.trans (setIntegral_le_integral hi
    (Eventually.of_forall (fun s => mul_nonneg (hn s) (sq_nonneg _))))

#print axioms interpolate
#print axioms small_point

end Gravity.QEI
