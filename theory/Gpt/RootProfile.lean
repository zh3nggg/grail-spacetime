import Gpt.RootTrains

/-! A single smooth expansion profile with bounded total squared mass,
bounded local variation and positive two-end contrast on the sampled tail. -/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ContDiff

structure Contrast (Γ : ℝ → ℝ → Prop) (f : ℝ → ℝ) (B D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  Bnn : 0 ≤ B
  Dnn : 0 ≤ D
  mass : ∀ a b, a ≤ b → (∫ t in a..b, f t ^ 2) ≤ B
  motion : UnitBudget (fun t => |deriv f t|) D
  gap : ∀ u v, Tail Γ 4 u v → 1 ≤ f (-u) - f v

namespace Grid
variable {K J : ℕ} (g : Grid K) (h : Grid J)

def signal (t : ℝ) := g.train (-t) - h.train t

theorem signal_smooth : ContDiff ℝ ∞ (g.signal h) :=
  (g.train_smooth.comp contDiff_id.neg).sub h.train_smooth

theorem signal_deriv (x : ℝ) :
    deriv (g.signal h) x = -deriv g.train (-x) - deriv h.train x := by
  have hh := ((((g.train_smooth.differentiable (by simp)) (-x)).hasDerivAt.comp x
    (hasDerivAt_id' x).neg).sub ((h.train_smooth.differentiable (by simp)) x).hasDerivAt).deriv
  change deriv ((fun t => g.train (-t))-h.train) x = _
  simpa [Function.comp_def] using hh

theorem signal_mass {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, g.signal h t ^ 2) ≤ (K*13+J*13)*(g.price+h.price) := by
  have cl : Continuous (fun t => g.train (-t)) := g.train_smooth.continuous.comp continuous_neg
  have cr := h.train_smooth.continuous
  let C : ℝ := K*13+J*13
  have hc : 0 ≤ C := by unfold C; positivity
  have he : (∫ t in a..b, g.signal h t ^ 2) ≤
      ∫ t in a..b, C * (g.train (-t) + h.train t) := by
    refine intervalIntegral.integral_mono_on hab
      (((g.signal_smooth h).continuous.pow 2).intervalIntegrable a b)
      (((cl.add cr).const_mul C).intervalIntegrable a b) ?_
    intro x _
    obtain ⟨hl,hu⟩ := g.train_range (-x)
    obtain ⟨hr,hv⟩ := h.train_range x
    have hh : g.train (-x)+h.train x ≤ C := add_le_add hu hv
    unfold signal
    nlinarith only [mul_nonneg hl hr, mul_le_mul_of_nonneg_right hh (add_nonneg hl hr)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (cl.intervalIntegrable a b) (cr.intervalIntegrable a b),
    intervalIntegral.integral_comp_neg] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (g.train_mass (neg_le_neg hab)) (h.train_mass hab)) hc)

theorem signal_variation :
    UnitBudget (fun t => |deriv (g.signal h) t|) (K*(13*variation)+J*(13*variation)) := by
  intro a b hab hw
  have cl : Continuous (fun t => |deriv g.train (-t)|) := (g.train_smooth.continuous_deriv (by simp)).abs.comp continuous_neg
  have cr := (h.train_smooth.continuous_deriv (by simp)).abs
  have he : (∫ t in a..b, |deriv (g.signal h) t|) ≤
      ∫ t in a..b, |deriv g.train (-t)| + |deriv h.train t| := by
    apply intervalIntegral.integral_mono_on hab
      (((g.signal_smooth h).continuous_deriv (by simp)).abs.intervalIntegrable a b)
      ((cl.add cr).intervalIntegrable a b)
    intro x _
    rw [g.signal_deriv h]
    simpa using abs_sub (-deriv g.train (-x)) (deriv h.train x)
  rw [intervalIntegral.integral_add (cl.intervalIntegrable a b)
    (cr.intervalIntegrable a b)] at he
  have hh := intervalIntegral.integral_comp_neg (fun t => |deriv g.train t|) (a:=a) (b:=b)
  rw [hh] at he
  exact he.trans (add_le_add (g.train_variation (-b) (-a) (neg_le_neg hab) (by linarith))
    (h.train_variation a b hab hw))

end Grid

theorem ThinStrip.contrast {Γ : ℝ → ℝ → Prop} (ht : ThinStrip Γ) :
    ∃ f B D, Contrast Γ f B D := by
  obtain ⟨K,J,g,h,hg⟩ := ht
  have := Grid.variation_nonneg
  exact ⟨g.signal h,(K*13+J*13)*(g.price+h.price),K*(13*Grid.variation)+J*(13*Grid.variation),
    g.signal_smooth h,mul_nonneg (by positivity) (add_nonneg g.price_nn h.price_nn),
    by positivity,fun _ _ hab => g.signal_mass h hab,g.signal_variation h,by
      rintro u v ⟨huv,hu,hv⟩
      unfold Grid.signal
      rw [neg_neg,h.train_zero (by linarith : -u ≤ -4),g.train_zero (by linarith : -v ≤ -4)]
      rcases hg u v huv with e|e
      · linarith [g.train_covers e,(h.train_range v).1]
      · linarith [h.train_covers e,(g.train_range u).1]⟩

#print axioms ThinStrip.contrast
end Gravity
