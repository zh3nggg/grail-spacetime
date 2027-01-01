import Gpt.RootFlashSteps
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
For subluminal probes the two threshold times have fixed sum. In
particular the integral of the unregularized signal is independent of
the impact parameter. Both fronts are included even when they coincide.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory

def square (m β B t : ℝ) := B + 2*β*t + m*t^2

theorem two_thresholds {m β B w : ℝ} (hm : m < 1)
    (hq : 0 ≤ square m β B w) (hz : square m β B w = 0 → β = -m*w) :
    ∃ l h : ℝ, l+h = 2*(w+β)/(1-m) ∧
      ∀ t, count w t (square m β B t) = step l t + step h t := by
  let a := 1-m
  let c := (w+β)/a
  let d := Real.sqrt ((c-w)^2 + square m β B w/a)
  have ha : 0 < a := sub_pos.mpr hm
  have hc : a*c = w+β := mul_div_cancel₀ _ ha.ne'
  have hn := div_nonneg hq ha.le
  have hs : d^2 = (c-w)^2 + square m β B w/a := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hx : |c-w| ≤ d := by
    nlinarith [sq_abs (c-w)]
  have he : a*d^2 = a*(c-w)^2 + square m β B w := by
    rw [hs,mul_add,mul_div_cancel₀ _ ha.ne']
  refine ⟨c-d,c+d,?_,fun t => pair_count ha (by linarith [(abs_le.mp hx).2])
    (by linarith [(abs_le.mp hx).1]) ?_ ?_⟩
  · unfold c a
    ring
  · intro h
    have hc' : c-w = d := by linarith
    have hl : square m β B w = 0 := by rw [hc'] at he;linarith
    have hc₀ : c = w := by
      have hw : 1-m ≠ 0 := ha.ne'
      unfold c a
      rw [hz hl,div_eq_iff hw]
      ring
    linarith
  have eq : a*(t-(c-d))*(t-(c+d)) = a*(t-w)^2 + 2*(t-w)*(a*w-a*c) +
      (a*(c-w)^2 - a*d^2) := by ring
  rw [eq,he,hc]
  unfold square a
  ring

theorem time_integral {m β B : ℝ} (hm : m < 1)
    (hq : ∀ t, 0 ≤ square m β B t) (hz : ∀ t, square m β B t = 0 → β = -m*t) :
    Integrable (fun t => signal t (square m β B t)) ∧
      (∫ t, signal t (square m β B t)) = -4/(1-m) := by
  obtain ⟨l,h,eq,a⟩ := two_thresholds hm (hq (-1)) (hz _)
  obtain ⟨u,v,eq',b⟩ := two_thresholds hm (hq 1) (hz _)
  obtain ⟨g,g'⟩ := step_difference l u
  obtain ⟨k,k'⟩ := step_difference h v
  have e : (fun t => signal t (square m β B t)) =
      fun t => (step l t-step u t)+(step h t-step v t) := by
    ext t
    unfold signal
    rw [a,b]
    ring
  rw [e,integral_add g k,g',k']
  refine ⟨g.add k,?_⟩
  calc
    _ = (l+h)-(u+v) := by ring
    _ = _ := by rw [eq,eq',← sub_div];congr 1;ring

#print axioms time_integral
end Gravity.Flash
