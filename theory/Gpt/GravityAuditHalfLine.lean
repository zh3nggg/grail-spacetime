import Gpt.GravityBridge

/-!
Sharp path tests for functions assumed C¹ only on the closed half-line.
The extensions are obtained by integrating the right derivative, held
constant to the left of zero. No value of either input at negative time,
or of its unconstrained two-sided derivative at zero, is used.
-/

noncomputable section
namespace Gravity
open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {U V : ℝ → ℝ} {m : ℝ}

def halfWeight (U V : ℝ → ℝ) (s : ℝ) : ℝ :=
  let a := derivWithin U (Ici 0) s
  let b := derivWithin V (Ici 0) s
  a*b/(a+b)

def halfSlowLength (U V : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal
    (min (derivWithin U (Ici 0) s) (derivWithin V (Ici 0) s))

theorem cutoff_extension (h : ContDiffOn ℝ 1 U (Ici 0))
    (hm : MonotoneOn U (Ici 0)) (he : Tendsto U atTop atTop) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ MonotoneOn F (Ici 0) ∧ Tendsto F atTop atTop ∧
      EqOn F U (Ici 0) ∧ EqOn (deriv F) (derivWithin U (Ici 0)) (Ici 0) := by
  let d : ℝ → ℝ := fun t => derivWithin U (Ici 0) (max t 0)
  have cd : Continuous d :=
    (h.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp_continuous
      (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  let F : ℝ → ℝ := fun x => U 0 + ∫ t in 0..x, d t
  have hd : ∀ x, HasDerivAt F (d x) x := fun x =>
    (primitive_hasDeriv cd 0 x).const_add (U 0)
  have df : deriv F = d := funext fun x => (hd x).deriv
  have hf : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, df.symm ▸ cd⟩
  have eq : EqOn F U (Ici 0) := by
    intro x hx
    have hu : ∀ t ∈ Ioo 0 x, HasDerivAt U (d t) t := by
      intro t ht
      have hn := Ici_mem_nhds ht.1
      unfold d
      rw [max_eq_left ht.1.le, derivWithin_of_mem_nhds hn]
      exact h.differentiableOn_one.hasDerivAt hn
    unfold F
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (h.continuousOn.mono Icc_subset_Ici_self) hu (cd.intervalIntegrable 0 x)]
    ring
  refine ⟨F, hf, ?_, he.congr' ?_, eq, ?_⟩
  · intro x hx y hy hxy
    rw [eq hx, eq hy]
    exact hm hx hy hxy
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using (eq hx).symm
  · intro x hx
    rw [df]
    exact congrArg (derivWithin U (Ici 0)) (max_eq_left hx)

theorem half_path_formulas
    (hU : ContDiffOn ℝ 1 U (Ici 0)) (hV : ContDiffOn ℝ 1 V (Ici 0))
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    closedCoverPrice (pathTrace U V) = halfSlowLength U V ∧
    (ClosedStrip (pathTrace U V) ↔ IntegrableOn (halfWeight U V) (Ici (0 : ℝ))) := by
  obtain ⟨F, f, mf, ef, uf, df⟩ := cutoff_extension hU mU eU
  obtain ⟨G, g, mg, eg, vg, dg⟩ := cutoff_extension hV mV eV
  have tr : pathTrace U V = pathTrace F G := by
    funext u v
    apply propext
    constructor
    · rintro ⟨s, hs, rfl, rfl⟩
      exact ⟨s, hs, (uf hs).symm, (vg hs).symm⟩
    · rintro ⟨s, hs, rfl, rfl⟩
      exact ⟨s, hs, uf hs, vg hs⟩
  rw [tr, pathTrace_closedPrice_eq_slowLength f g mf mg ef eg,
    pathTrace_closedStrip_iff_integrableOn_weight f g mf mg ef eg]
  constructor
  · unfold slowLength halfSlowLength
    refine setLIntegral_congr_fun measurableSet_Ici ?_
    intro x hx
    simp only [df hx, dg hx]
  · refine integrableOn_congr_fun ?_ measurableSet_Ici
    intro x hx
    simp only [cutoffWeight, halfWeight, df hx, dg hx]

/-- Initial cutoff values may even be negative. Monotonicity bounds the discarded
parameter part in the two finite windows [U 0,r] and [V 0,r]. -/
theorem half_path_detects_iff (hm : 0 < m)
    (hU : ContDiffOn ℝ 1 U (Ici 0)) (hV : ContDiffOn ℝ 1 V (Ici 0))
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    Detects m (pathTrace U V) ↔ ¬ IntegrableOn (halfWeight U V) (Ici (0 : ℝ)) := by
  rw [detects_iff hm, ← (half_path_formulas hU hV mU mV eU eV).2]
  constructor
  · rintro h ⟨A, B, hA, hB, a, b, cov⟩
    exact h 0 ⟨A, B, hA, hB, a, b, fun u v huv => cov u v huv.1⟩
  · rintro h r ⟨A, B, hA, hB, a, b, cov⟩
    refine h ⟨A ∪ Icc (U 0) r, B ∪ Icc (V 0) r, hA.union isClosed_Icc,
      hB.union isClosed_Icc, measure_union_ne_top a measure_Icc_lt_top.ne,
      measure_union_ne_top b measure_Icc_lt_top.ne, ?_⟩
    rintro u v ⟨s, hs, rfl, rfl⟩
    rcases le_total r (U s) with hu|hu
    · rcases le_total r (V s) with hv|hv
      · exact (cov _ _ ⟨⟨s, hs, rfl, rfl⟩, hu, hv⟩).imp Or.inl Or.inl
      · exact Or.inr (Or.inr ⟨mV self_mem_Ici hs hs, hv⟩)
    · exact Or.inl (Or.inr ⟨mU self_mem_Ici hs hs, hu⟩)

theorem half_monotone (h : ContDiffOn ℝ 1 U (Ici 0))
    (p : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin U (Ici 0) s) :
    MonotoneOn U (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.continuousOn
    (h.differentiableOn_one.mono interior_subset) ?_
  intro s hs
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)]
  exact p s (interior_subset hs)

/-- Literal divergence test of Zhang–Zhou, arXiv:2608.29556v4, (54).
The extended nonnegative integral distinguishes a divergent weight
from a vanishing one. The initial values need not be strictly positive. -/
theorem half_path_detects_iff_lintegral (hm : 0 < m)
    (hU : ContDiffOn ℝ 1 U (Ici 0)) (hV : ContDiffOn ℝ 1 V (Ici 0))
    (pU : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin U (Ici 0) s)
    (pV : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin V (Ici 0) s)
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    Detects m (pathTrace U V) ↔
      (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (halfWeight U V s)) = ⊤ := by
  rw [half_path_detects_iff hm hU hV (half_monotone hU pU) (half_monotone hV pV) eU eV]
  have mu : AEMeasurable (derivWithin U (Ici 0)) (volume.restrict (Ici (0 : ℝ))) :=
    (hU.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).aemeasurable measurableSet_Ici
  have mv : AEMeasurable (derivWithin V (Ici 0)) (volume.restrict (Ici (0 : ℝ))) :=
    (hV.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).aemeasurable measurableSet_Ici
  have mw : AEMeasurable (halfWeight U V) (volume.restrict (Ici (0 : ℝ))) :=
    (mu.mul mv).div (mu.add mv)
  have nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] halfWeight U V := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
    exact div_nonneg (mul_nonneg (pU x hx) (pV x hx)) (add_nonneg (pU x hx) (pV x hx))
  have hi : IntegrableOn (halfWeight U V) (Ici (0 : ℝ)) ↔
      (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (halfWeight U V s)) ≠ ⊤ :=
    ⟨fun h => ((hasFiniteIntegral_iff_ofReal nn).mp h.2).ne,
      fun h => ⟨mw.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal nn).mpr h.lt_top⟩⟩
  rw [hi, not_not]

theorem half_path_flat_rigidity_iff (hm : 0 < m)
    (hU : ContDiffOn ℝ 1 U (Ici 0)) (hV : ContDiffOn ℝ 1 V (Ici 0))
    (pU : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin U (Ici 0) s)
    (pV : ∀ s ∈ Ici (0 : ℝ), 0 ≤ derivWithin V (Ici 0) s)
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    (∀ a H ρ p, Flat m a H ρ p →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, -ε ≤ cut (nullSource a ρ p) (U s) (V s)) →
        ∀ t, ρ t = 0) ↔
      (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (halfWeight U V s)) = ⊤ := by
  simp_rw [← path_sampled_iff (half_monotone hU pU) eU eV]
  exact (flat_rigidity_iff hm (pathTrace_cofinal eU eV)).trans
    (half_path_detects_iff_lintegral hm hU hV pU pV eU eV)

end Gravity

