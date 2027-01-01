import Gpt.GravityOptical
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
A smooth unit pulse for prescribing the finite part of a limiting
quadratic form. The support and exact mass are proved directly.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory
open scoped ContDiff

theorem unit_pulse :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 2 ≤ |t| → f t = 0) ∧
      ∀ a ≥ 2, cost (fun t => f t ^ 2) a = 1 := by
  let g : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let q (t : ℝ) := g t ^ 2
  have cq : Continuous q := (show ContDiff ℝ ∞ g from g.contDiff).continuous.pow 2
  have hz : ∀ t, 2 ≤ |t| → g t = 0 := by
    intro t ht
    apply g.zero_of_le_dist
    rwa [Real.dist_eq,sub_zero]
  have ho : g 0 = 1 := by
    apply g.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_self]
    exact zero_le_one
  have hp : 0 < cost q 2 := by
    refine intervalIntegral.integral_pos (by norm_num : -(2:ℝ) < 2)
      cq.continuousOn (fun t _ => sq_nonneg _) ?_
    exact ⟨0, by norm_num, by simp [ho]⟩
  let m := Real.sqrt (cost q 2)
  have hm : 0 < m := Real.sqrt_pos.mpr hp
  have hsq : m^2 = cost q 2 := Real.sq_sqrt hp.le
  refine ⟨fun t => g t / m,(show ContDiff ℝ ∞ g from g.contDiff).div_const _,
    fun t ht => by simp [hz t ht],?_⟩
  intro a ha
  have hw (s t : ℝ) (hst : s ≤ t) (h : ∀ x ∈ Icc s t, 2 ≤ |x|) :
      (∫ x in s..t, q x) = 0 := by
    have hc : (∫ x in s..t, q x) = ∫ _x in s..t, (0:ℝ) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hst]
      exact fun x hx => by simp [q,hz x (h x hx)]
    simp [hc]
  have he : cost q a = cost q 2 := by
    have i₁ := intervalIntegral.integral_add_adjacent_intervals
      (cq.intervalIntegrable (-a) (-2) (μ := volume)) (cq.intervalIntegrable (-2) 2)
    have i₂ := intervalIntegral.integral_add_adjacent_intervals
      (cq.intervalIntegrable (-a) 2 (μ := volume)) (cq.intervalIntegrable 2 a)
    rw [hw (-a) (-2) (by linarith) (fun x hx => by linarith [hx.2,neg_le_abs x]),zero_add] at i₁
    rw [hw 2 a ha (fun x hx => hx.1.trans (le_abs_self x)),add_zero] at i₂
    exact (i₁.trans i₂).symm
  simp only [div_pow]
  unfold cost cut
  rw [intervalIntegral.integral_div,hsq]
  change cost q a / cost q 2 = 1
  rw [he, div_self hp.ne']

end Gravity
