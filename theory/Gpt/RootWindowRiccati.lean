import Gpt.RootWindowBeam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Prescribe the trace part of an optical tensor on a fixed segment. Cut off
the logarithmic derivative away from that segment before forming the
plane-wave coefficient. There is no assumption of a global positive mode.
-/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {a b x : ℝ} {y f : ℝ → ℝ}

def denom (x : ℝ) : ℝ :=
  (1-Real.smoothTransition (2*x)) + Real.smoothTransition (2*x)*x

theorem denom_pos (x : ℝ) : 0 < denom x := by
  unfold denom
  by_cases h : x ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2*x ≤ 0)]
    simp
  have hp := Real.smoothTransition.pos_of_pos (by linarith : 0 < 2*x)
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (mul_pos hp (lt_of_not_ge h))

theorem denom_eq (h : 1/2 ≤ x) : denom x = x := by
  unfold denom
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*x)]
  simp

theorem denom_regular : ContDiff ℝ 2 denom := by
  have h : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n:=2)
  have hc : ContDiff ℝ 2 (fun t : ℝ => Real.smoothTransition (2*t)) :=
    h.comp (contDiff_const.mul contDiff_id)
  exact (contDiff_const.sub hc).add (hc.mul contDiff_id)

theorem scalar_extension (hab : a ≤ b) (hf : ContDiff ℝ 1 f) (hp : ∀ t, 0 ≤ f t)
    (small : (b-a)*(∫ s in a..b,f s) ≤ 1/4) :
    ∃ r : ℝ → ℝ, ContDiff ℝ 2 r ∧ r a = 0 ∧
      ∀ x ∈ Icc a b, HasDerivAt r (-(r x ^ 2 + f x)) x := by
  obtain ⟨y,hy,h₀,h₁,hz,hl⟩ := positive_ivp hab hf.continuous hp small
  have dy : Differentiable ℝ y := hy.differentiable (by decide)
  have hd : ContDiff ℝ 2 (deriv y) := by
    have eq : deriv (deriv y) = fun t => -(f t*y t) := funext fun t => (hz t).deriv
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,eq]
    exact ⟨fun t => (hz t).differentiableAt,by simp,(hf.mul (hy.of_le (by decide))).neg⟩
  let r := fun t => deriv y t / denom (y t)
  refine ⟨r,hd.div (denom_regular.comp hy) (fun t => (denom_pos _).ne'),?_,?_⟩
  · simp [r,h₁]
  intro x hx
  have hn : y x ≠ 0 := by linarith [hl x hx]
  have he : r =ᶠ[𝓝 x] fun t => deriv y t / y t := by
    filter_upwards [hy.continuous.continuousAt.eventually (lt_mem_nhds (hl x hx))] with t ht
    show deriv y t / denom (y t) = _
    rw [denom_eq ht.le]
  have h := (hz x).div (dy x).hasDerivAt hn
  have eq : (-(f x * y x)*y x - deriv y x * deriv y x) / y x ^ 2 = -(r x^2 + f x) := by
    rw [he.eq_of_nhds]
    field_simp
    ring
  rw [eq] at h
  exact h.congr_of_eventuallyEq he

#print axioms scalar_extension
end Gravity.Windows
