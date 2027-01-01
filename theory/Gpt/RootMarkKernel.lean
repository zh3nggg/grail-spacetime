import Gpt.RootWindowSmooth
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
One-sided smoothing that commutes with every translated comparison.
If two germs differ by exactly a constant just to the left of their
marked points, the two smoothed values differ by that same constant.
-/
noncomputable section
namespace Gravity.Windows.Marks
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution

variable {d : ℝ} {F G : ℝ → ℝ} {x y c : ℝ}

structure Kernel (d : ℝ) where
  k : ℝ → ℝ
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  domain : ∀ t, k t ≠ 0 → t ∈ Icc 0 d
  nonneg : ∀ t, 0 ≤ k t
  unit : (∫ t, k t) = 1

theorem kernel_exists (hd : 0 < d) : Nonempty (Kernel d) := by
  let φ : ContDiffBump (d/2) := ⟨d/4,d/2,by linarith,by linarith⟩
  refine ⟨⟨φ.normed volume,φ.contDiff_normed,φ.hasCompactSupport_normed,?_,
    φ.nonneg_normed,φ.integral_normed⟩⟩
  intro t ht
  have hm : t ∈ Function.support (φ.normed volume) := ht
  rw [φ.support_normed_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at hm
  change -(d/2) < t-d/2 ∧ t-d/2 < d/2 at hm
  constructor <;> linarith

namespace Kernel
variable (K : Kernel d)

def avg (F : ℝ → ℝ) (x : ℝ) := ∫ t : ℝ, K.k t * F (x-t)

theorem integrable (h : Monotone F) (x : ℝ) :
    Integrable (fun t => K.k t * F (x-t)) := by
  exact K.compact.convolutionExists_left (lsmul ℝ ℝ) K.smooth.continuous (show LocallyIntegrable F volume from h.locallyIntegrable) x

theorem regular (h : Monotone F) : ContDiff ℝ ∞ (K.avg F) := by
  exact K.compact.contDiff_convolution_left (lsmul ℝ ℝ) K.smooth (show LocallyIntegrable F volume from h.locallyIntegrable)

theorem compare (hf : Monotone F) (hg : Monotone G)
    (h : ∀ t ∈ Icc 0 d, F (x-t) ≤ G (y-t) + c) :
    K.avg F x ≤ K.avg G y + c := by
  have hk : Integrable K.k := K.smooth.continuous.integrable_of_hasCompactSupport K.compact
  have he : K.avg G y + c = ∫ t, K.k t*G (y-t)+K.k t*c := by
    rw [integral_add (K.integrable hg y) (hk.mul_const c),integral_mul_const,K.unit,one_mul]
    rfl
  rw [he]
  apply integral_mono (K.integrable hf x) ((K.integrable hg y).add (hk.mul_const c))
  intro t
  change K.k t*F (x-t) ≤ K.k t*G (y-t) + K.k t*c
  by_cases hn : K.k t = 0
  · simp [hn]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h t (K.domain t hn)) (K.nonneg t)

theorem offset (hf : Monotone F) (hg : Monotone G)
    (h : ∀ t ∈ Icc 0 d, F (x-t) = G (y-t) + c) :
    K.avg F x = K.avg G y + c := by
  refine le_antisymm (K.compare hf hg (fun t ht => (h t ht).le)) ?_
  have hh := K.compare (x:=y) (y:=x) (c:=-c) hg hf
    (fun t ht => by linarith [h t ht])
  linarith

#print axioms regular
#print axioms compare
#print axioms offset
end Kernel
end Gravity.Windows.Marks
