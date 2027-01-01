import Gpt.RootWindowPaths
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
One-sided smoothing preserves every translated increment bound. We use a
backward box so the extremal value is the left limit at the test length.
-/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set intervalIntegral

variable {F : ℝ → ℝ} {d : ℝ} {T : Tests}

def back (d : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := (∫ y in (x-d)..x, F y) / d

theorem back_translation (d x : ℝ) (F : ℝ → ℝ) :
    back d F x = (∫ y in (-d)..0, F (y+x)) / d := by
  rw [integral_comp_add_right,zero_add,add_comm (-d),← sub_eq_add_neg]
  rfl

theorem translated (h : Monotone F) (x : ℝ) : Monotone (fun y => F (y+x)) :=
  fun _ _ hab => h (add_le_add_left hab x)

theorem back_mono (hd : 0 < d) (h : Monotone F) : Monotone (back d F) := by
  intro x y he
  rw [back_translation,back_translation]
  apply div_le_div_of_nonneg_right _ hd.le
  exact integral_mono_on (neg_nonpos.mpr hd.le) (translated h x).intervalIntegrable
    (translated h y).intervalIntegrable fun _ _ => h (add_le_add_right he _)

theorem Fits.back (p : Fits T F) (hd : 0 < d) : Fits T (back d F) := by
  refine ⟨back_mono hd p.1,?_⟩
  intro h c g x
  rw [back_translation,back_translation]
  have hi : (∫ y in (-d)..0, F (y+(x+h))) ≤ (∫ y in (-d)..0, F (y+x)+c) := by
    refine integral_mono_on (neg_nonpos.mpr hd.le) (translated p.1 _).intervalIntegrable
      ((translated p.1 _).intervalIntegrable.add intervalIntegrable_const) ?_
    intro y _
    simpa only [add_assoc] using p.2 g (y+x)
  rw [integral_add (translated p.1 _).intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,zero_sub,neg_neg] at hi
  refine (div_le_div_of_nonneg_right hi hd.le).trans ?_
  rw [add_div,mul_comm d,mul_div_cancel_right₀ _ hd.ne']

theorem back_bounds (hd : 0 < d) (h : Monotone F) (x : ℝ) :
    F (x-d) ≤ back d F x ∧ back d F x ≤ F x := by
  have he : x-d ≤ x := sub_le_self _ hd.le
  have h₁ := integral_mono_on (μ:=volume) (f:=fun _ => F (x-d)) he
    intervalIntegrable_const (g:=F) h.intervalIntegrable (fun _ hx => h hx.1)
  have h₂ := integral_mono_on (μ:=volume) (g:=fun _ => F x) he
    (f:=F) h.intervalIntegrable intervalIntegrable_const (fun _ hx => h hx.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel,mul_comm] at h₁ h₂
  exact ⟨(le_div_iff₀ hd).mpr h₁,(div_le_iff₀ hd).mpr h₂⟩

theorem back_primitive (d : ℝ) (h : Monotone F) :
    back d F = fun x => ((∫ y in (0:ℝ)..x,F y) - ∫ y in (0:ℝ)..(x-d),F y)/d := by
  funext x
  have h₁ : IntervalIntegrable F volume 0 (x-d) := h.intervalIntegrable
  have h₂ : IntervalIntegrable F volume (x-d) x := h.intervalIntegrable
  rw [← integral_add_adjacent_intervals h₁ h₂,add_sub_cancel_left]
  rfl

theorem back_continuous (d : ℝ) (h : Monotone F) : Continuous (back d F) := by
  have h₁ : Continuous (fun x => ∫ y in (0:ℝ)..x, F y) :=
    continuous_primitive (fun _ _ => h.intervalIntegrable) 0
  rw [back_primitive d h]
  exact (h₁.sub (h₁.comp (continuous_id.sub continuous_const))).div_const d

theorem back_derivative (d : ℝ) (h : Monotone F) (hc : Continuous F) (x : ℝ) :
    HasDerivAt (back d F) ((F x - F (x-d))/d) x := by
  have he (y : ℝ) : HasDerivAt (fun z => ∫ u in (0:ℝ)..z,F u) (F y) y :=
    integral_hasDerivAt_right h.intervalIntegrable hc.stronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
  have h₂ : HasDerivAt (fun z => z-d) 1 x := (hasDerivAt_id' x).sub_const d
  rw [back_primitive d h]
  simpa only [mul_one, Function.comp_def,Pi.sub_apply] using
    ((he x).sub ((he (x-d)).comp x h₂)).div_const d

#print axioms Fits.back
#print axioms back_derivative
end Gravity.Windows
