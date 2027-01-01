import Gpt.RootFlashPatch

/-!
Interchanging smoothing and time integration. Even the unsmoothed
integrand is absolutely integrable on the product, since its support
is contained in a compact product and it has a continuous majorant.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
variable {b v : Space} {R : ℝ} {f : Event → ℝ}

def scan (f : Event → ℝ) (v b : Space) := ∫ t, f (line v b t)

namespace Mollifier
variable (K : Mollifier)

def pair (f : Event → ℝ) (v b : Space) (t : ℝ) (q : Event) :=
  K.k q * f (line v b t - q)

theorem product (h : BoundedInput f) (s : Cutoff f v b R) :
    Integrable (Function.uncurry (K.pair f v b)) (volume.prod volume) := by
  let A := Icc (-R) R ×ˢ tsupport K.k
  have ha : IsCompact A := isCompact_Icc.prod K.compact
  have hs : Function.support (Function.uncurry (K.pair f v b)) ⊆ A := by
    rintro ⟨t,q⟩ hq
    change K.k q * f (line v b t - q) ≠ 0 at hq
    have hk := left_ne_zero_of_mul hq
    refine ⟨abs_le.mp (le_of_not_gt fun ht => ?_),subset_tsupport K.k hk⟩
    exact right_ne_zero_of_mul hq (s t q ht (K.domain q hk))
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  have hc : Continuous (fun p : ℝ × Event => ‖K.k p.2‖*3) :=
    (K.smooth.continuous.comp continuous_snd).norm.mul continuous_const
  have hm : Measurable (Function.uncurry (K.pair f v b)) :=
    (K.smooth.continuous.measurable.comp measurable_snd).mul (h.measurable.comp
      (((continuous_line v b).comp continuous_fst).sub continuous_snd).measurable)
  apply (hc.continuousOn.integrableOn_compact ha).mono' hm.aestronglyMeasurable
  filter_upwards with p
  simp only [Function.uncurry,pair,norm_mul]
  exact mul_le_mul_of_nonneg_left (h.small _) (norm_nonneg _)

theorem inner (f : Event → ℝ) (v b : Space) (q : Event) :
    (∫ t, K.pair f v b t q) = K.k q * scan f v (impact v b q) := by
  simp only [pair,shift_line,integral_const_mul,scan]
  rw [integral_sub_right_eq_self (fun t => f (line v (impact v b q) t)) q.1]

theorem transfer (h : BoundedInput f) (s : Stable f v b) :
    Integrable (fun t => K.avg f (line v b t)) ∧
    Integrable (fun q => K.k q * scan f v (impact v b q)) ∧
    scan (K.avg f) v b = ∫ q, K.k q * scan f v (impact v b q) := by
  obtain ⟨R,_,hs⟩ := s
  have hp := K.product h hs.self_of_nhds
  refine ⟨hp.integral_prod_left,?_,?_⟩
  · simp_rw [← K.inner]
    exact hp.integral_prod_right
  · simp_rw [← K.inner]
    exact integral_integral_swap hp

theorem time (hv : ‖v‖ < 1) (b : Space) :
    scan (K.avg raw) v b = -4/(1-‖v‖^2) := by
  rw [(K.transfer raw_input (stable_time hv b)).2.2]
  have e (q : Event) : scan raw v (impact v b q) = -4/(1-‖v‖^2) :=
    (raw_time hv _).2
  simp_rw [e,integral_mul_const,K.unit,one_mul]

#print axioms transfer
#print axioms time
end Mollifier
end Gravity.Flash
