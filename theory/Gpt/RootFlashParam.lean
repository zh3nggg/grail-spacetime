import Gpt.RootFlashDirectional

/-!
Leibniz' rule on a fixed compact time interval for a continuously
varying integrand and its continuous parameter derivative.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

theorem finite_deriv {F G : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (d : ∀ s t, HasDerivAt (fun r => F r t) (G s t) s)
    (s R : ℝ) :
    HasDerivAt (fun r => ∫ t in Icc (-R) R, F r t)
      (∫ t in Icc (-R) R, G s t) s := by
  let A := Metric.closedBall s 1
  let B := Icc (-R) R
  let μ : Measure ℝ := volume.restrict B
  have : IsFiniteMeasure μ := by
    exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have ha : IsCompact A := isCompact_closedBall _ _
  have hb : IsCompact B := isCompact_Icc
  have hF (x : ℝ) : Continuous (F x) := hf.comp (continuous_const.prodMk continuous_id)
  have hG (x : ℝ) : Continuous (G x) := hg.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := (ha.prod hb).exists_bound_of_continuousOn hg.continuousOn
  have h₀ : A ∈ 𝓝 s := Metric.closedBall_mem_nhds _ zero_lt_one
  have h₁ : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) μ :=
    Eventually.of_forall (fun x => (hF x).aestronglyMeasurable)
  have h₂ : Integrable (F s) μ := (hF s).continuousOn.integrableOn_compact hb
  have h₃ : ∀ᵐ t ∂μ, ∀ x ∈ A, ‖G x t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=B) measurableSet_Icc] with t ht
    exact fun x hx => hC (x,t) ⟨hx,ht⟩
  have h₄ : ∀ᵐ t ∂μ, ∀ x ∈ A, HasDerivAt (fun r => F r t) (G x t) x :=
    Eventually.of_forall (fun t x _ => d x t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) h₀
    h₁ h₂ (hG s).aestronglyMeasurable h₃ (integrable_const C) h₄).2

def window (P : Event → ℝ) (v b a : Space) (R s : ℝ) :=
  ∫ t in Icc (-R) R, P (line v (b+s • a) t)

theorem window_derivative {P : Event → ℝ} (h : ContDiff ℝ ∞ P) (v b a : Space) (R s : ℝ) :
    HasDerivAt (window P v b a R) (window (grad a P) v b a R s) s := by
  let L := fun p : ℝ × ℝ => line v (b+p.1 • a) p.2
  have hc : Continuous L := by unfold L line; fun_prop
  exact finite_deriv (F:=fun r t => P (line v (b+r • a) t))
    (G:=fun r t => grad a P (line v (b+r • a) t))
    (h.continuous.comp hc) ((grad_smooth h a).continuous.comp hc)
    (line_derivative h v b a) s R

#print axioms window_derivative
end Gravity.Flash
