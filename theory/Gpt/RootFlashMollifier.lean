import Gpt.RootFlashTails
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
Product smoothing in time and all three spatial directions. The input
pulse need only be measurable and bounded. Since every convolution
uses the same unit-mass kernel, adding a constant before or after
smoothing is equivalent.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory ContinuousLinearMap Filter
open scoped ContDiff Convolution

local instance : Measure.IsAddHaarMeasure (volume : Measure Event) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Space))
  infer_instance

structure Mollifier where
  k : Event → ℝ
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  domain : ∀ p, k p ≠ 0 → |p.1|+‖p.2‖ ≤ 1/2
  nonneg : ∀ p, 0 ≤ k p
  unit : (∫ p, k p) = 1

theorem mollifier_exists : Nonempty Mollifier := by
  let a : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let b : ContDiffBump (0:Space) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let k := fun p : Event => a.normed volume p.1 * b.normed volume p.2
  have hd (p : Event) (h : k p ≠ 0) : |p.1|+‖p.2‖ ≤ 1/2 := by
    have ha : p.1 ∈ Function.support (a.normed volume) := left_ne_zero_of_mul h
    have hb : p.2 ∈ Function.support (b.normed volume) := right_ne_zero_of_mul h
    rw [a.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at ha
    rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right] at hb
    change |p.1| < 1/4 at ha
    change ‖p.2‖ < 1/4 at hb
    linarith
  refine ⟨⟨k,?_,?_,hd,fun p => mul_nonneg (a.nonneg_normed p.1)
    (b.nonneg_normed p.2),?_⟩⟩
  · exact (a.contDiff_normed.comp contDiff_fst).mul (b.contDiff_normed.comp contDiff_snd)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Event) 1)
    intro p hp
    have h := hd p hp
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (by linarith [norm_nonneg p.2]) (by linarith [abs_nonneg p.1])
  · change (∫ p, a.normed volume p.1*b.normed volume p.2 ∂volume.prod volume) = 1
    rw [integral_prod_mul,a.integral_normed,b.integral_normed,one_mul]

structure BoundedInput (f : Event → ℝ) : Prop where
  measurable : Measurable f
  small : ∀ p, ‖f p‖ ≤ 3

theorem raw_input : BoundedInput raw :=
  ⟨raw_measurable,fun p => (raw_bound p).trans (by norm_num)⟩

theorem shifted_input : BoundedInput shifted := by
  refine ⟨raw_measurable.add measurable_const,fun p => ?_⟩
  exact (norm_add_le (raw p) 1).trans (by rw [norm_one];linarith [raw_bound p])

theorem BoundedInput.local_int {f : Event → ℝ} (h : BoundedInput f) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  exact fun _ hk => IntegrableOn.of_bound hk.measure_lt_top h.measurable.aestronglyMeasurable
    3 (Eventually.of_forall h.small)

namespace Mollifier
variable (K : Mollifier) {f : Event → ℝ}

def avg (f : Event → ℝ) (p : Event) := ∫ q, K.k q * f (p-q)

theorem integrable : Integrable K.k :=
  K.smooth.continuous.integrable_of_hasCompactSupport K.compact

theorem integrable_avg (h : BoundedInput f) (p : Event) :
    Integrable (fun q => K.k q * f (p-q)) :=
  K.compact.convolutionExists_left (lsmul ℝ ℝ) K.smooth.continuous h.local_int p

theorem regular (h : BoundedInput f) : ContDiff ℝ ∞ (K.avg f) :=
  K.compact.contDiff_convolution_left (lsmul ℝ ℝ) K.smooth h.local_int

theorem shifted_avg : K.avg shifted = fun p => K.avg raw p + 1 := by
  funext p
  simp only [avg,shifted,mul_add,mul_one]
  rw [integral_add (K.integrable_avg raw_input p) K.integrable,K.unit]

#print axioms mollifier_exists
#print axioms regular
#print axioms shifted_avg
end Mollifier
end Gravity.Flash
