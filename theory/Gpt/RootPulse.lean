import Gpt.RootGrid
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
One fixed smooth cutoff, rescaled so that its mass costs the width
but its total variation costs a constant.
-/
noncomputable section
namespace Gravity.Grid
open MeasureTheory Set
open scoped ContDiff

def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def pulse (l d x : ℝ) := bump ((x-l)/d)
def variation : ℝ := ∫ t : ℝ, |deriv bump t|
def area : ℝ := ∫ t : ℝ, bump t

theorem variation_nonneg : 0 ≤ variation := integral_nonneg (fun _ => abs_nonneg _)
theorem area_nonneg : 0 ≤ area := integral_nonneg (fun _ => bump.nonneg)
theorem pulse_nonneg (l d x : ℝ) : 0 ≤ pulse l d x := bump.nonneg
theorem pulse_le (l d x : ℝ) : pulse l d x ≤ 1 := bump.le_one

theorem pulse_smooth (l d : ℝ) : ContDiff ℝ ∞ (pulse l d) :=
  bump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem pulse_one {l d x : ℝ} (hd : 0 < d) (hx : x ∈ Icc l (l+d)) :
    pulse l d x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos hd,
    abs_of_nonneg (sub_nonneg.mpr hx.1)]
  change (x-l)/d ≤ 1
  exact (div_le_iff₀ hd).mpr (by linarith [hx.2])

theorem pulse_where {l d x : ℝ} (hd : 0 < d) (hx : pulse l d x ≠ 0) :
    l-2*d < x ∧ x < l+2*d := by
  have ha : dist ((x-l)/d) 0 < bump.rOut :=
    lt_of_not_ge (fun h => hx (bump.zero_of_le_dist h))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hd,div_lt_iff₀ hd] at ha
  change |x-l| < 2*d at ha
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  constructor <;> linarith

theorem shifted_integral (g : ℝ → ℝ) (l a b : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ t in a..b, g ((t-l)/d)) = d * ∫ t in ((a-l)/d)..((b-l)/d), g t := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => g (x/d)) l,
    intervalIntegral.integral_comp_div g hd.ne',smul_eq_mul]

theorem pulse_mass {d : ℝ} (hd : 0 < d) (l : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, pulse l d t) ≤ d * area := by
  unfold pulse
  rw [shifted_integral bump l a b hd]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right
    (by linarith : a-l ≤ b-l) hd.le)]
  exact setIntegral_le_integral
    ((show ContDiff ℝ ∞ bump from bump.contDiff).continuous.integrable_of_hasCompactSupport bump.hasCompactSupport)
    (Filter.Eventually.of_forall (fun t => bump.nonneg))

theorem pulse_deriv (l d x : ℝ) :
    deriv (pulse l d) x = deriv bump ((x-l)/d) * (1/d) := by
  have h : HasDerivAt (fun t => (t-l)/d) (1/d) x :=
    ((hasDerivAt_id' x).sub_const l).div_const d
  have hh : ContDiff ℝ ∞ bump := bump.contDiff
  exact (((hh.differentiable (by simp)) _).hasDerivAt.comp x h).deriv

theorem pulse_variation {d : ℝ} (hd : 0 < d) (l : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, |deriv (pulse l d) t|) ≤ variation := by
  simp_rw [pulse_deriv,abs_mul,abs_of_pos (one_div_pos.mpr hd)]
  rw [intervalIntegral.integral_mul_const,shifted_integral (fun t => |deriv bump t|) l a b hd,
    mul_right_comm, mul_one_div, div_self hd.ne', one_mul]
  have hh : ContDiff ℝ ∞ bump := bump.contDiff
  rw [intervalIntegral.integral_of_le
    (div_le_div_of_nonneg_right (by linarith : a-l ≤ b-l) hd.le)]
  have hi : Integrable (deriv bump) :=
    (hh.continuous_deriv (by simp)).integrable_of_hasCompactSupport bump.hasCompactSupport.deriv
  exact setIntegral_le_integral hi.abs (Filter.Eventually.of_forall (fun t => abs_nonneg _))

#print axioms pulse_variation
end Gravity.Grid
