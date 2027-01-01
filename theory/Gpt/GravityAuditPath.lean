import Gpt.GravitySampling
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Regular

/-!
For a pair of nondecreasing C¹ cutoffs escaping to infinity, the cost of the
cheapest measurable coordinate-strip cover is the integral of the slower
speed. Closed finite covers exist exactly when this cost is finite.
The derivatives may vanish on arbitrary closed sets.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Gravity

/-- The full trace of a cutoff path, including every time on the closed half-line. -/
def pathTrace (U V : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ s ∈ Ici (0 : ℝ), u = U s ∧ v = V s

/-- The integral may be infinite. -/
noncomputable def slowLength (U V : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (min (deriv U s) (deriv V s))

variable {U V : ℝ → ℝ}

theorem pathTrace_cofinal (hU : Tendsto U atTop atTop) (hV : Tendsto V atTop atTop) :
    Cofinal (pathTrace U V) := by
  intro r
  obtain ⟨s, hs, hu, hv⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      ((hU.eventually (eventually_ge_atTop r)).and (hV.eventually (eventually_ge_atTop r)))).exists
  exact ⟨U s, V s, ⟨s, hs, rfl, rfl⟩, hu, hv⟩

private theorem closed_image_on_ray {S : Set ℝ} (hS : IsClosed S) (hS₀ : S ⊆ Ici (0 : ℝ))
    (hU : Continuous U) (hu : Tendsto U atTop atTop) : IsClosed (U '' S) := by
  refine isClosed_iff_frequently.mpr fun y hy => ?_
  obtain ⟨z, hz⟩ := exists_gt y
  obtain ⟨t, ht⟩ := eventually_atTop.mp (hu.eventually (eventually_ge_atTop z))
  have hc : IsClosed (U '' (Icc 0 t ∩ S)) :=
    ((isCompact_Icc.inter_right hS).image hU).isClosed
  have H : y ∈ U '' (Icc 0 t ∩ S) := by
    apply isClosed_iff_frequently.mp hc
    refine (hy.and_eventually (gt_mem_nhds hz)).mono ?_
    rintro _ ⟨⟨s, hs, rfl⟩, hs'⟩
    exact ⟨s, ⟨⟨hS₀ hs, le_of_not_ge (fun h => hs'.not_ge (ht s h))⟩, hs⟩, rfl⟩
  exact image_mono inter_subset_right H

private theorem volume_of_speeds {S : Set ℝ}
    (hU : ContDiff ℝ 1 U) (mU : MonotoneOn U (Ici 0))
    (hS : MeasurableSet S) (hs : S ⊆ Ici (0 : ℝ)) :
    (∫⁻ s in S, ENNReal.ofReal (deriv U s)) = volume (U '' S) := by
  apply lintegral_deriv_eq_volume_image_of_monotoneOn hS _ (mU.mono hs)
  intro x _
  exact ((hU.differentiable one_ne_zero) x).hasDerivAt.hasDerivWithinAt

/-- All Borel covers pay at least the integral of the slower speed. -/
theorem slowLength_le_cover
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hcov : ∀ u v, pathTrace U V u v → u ∈ A ∨ v ∈ B) :
    slowLength U V ≤ volume A + volume B := by
  let S := Ici (0 : ℝ) ∩ U ⁻¹' A
  let T := Ici (0 : ℝ) ∩ V ⁻¹' B
  have hS : MeasurableSet S := measurableSet_Ici.inter (hA.preimage hU.continuous.measurable)
  have hT : MeasurableSet T := measurableSet_Ici.inter (hB.preimage hV.continuous.measurable)
  have sub : Ici (0 : ℝ) ⊆ S ∪ T := by
    intro s hs
    rcases hcov _ _ ⟨s, hs, rfl, rfl⟩ with hu | hv
    · exact Or.inl ⟨hs, hu⟩
    · exact Or.inr ⟨hs, hv⟩
  unfold slowLength
  refine (lintegral_mono_set sub).trans ((lintegral_union_le _ S T).trans (add_le_add ?_ ?_))
  · refine (setLIntegral_mono' hS (fun x _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))).trans ?_
    rw [volume_of_speeds hU mU hS inter_subset_left]
    exact measure_mono (image_subset_iff.mpr inter_subset_right)
  · refine (setLIntegral_mono' hT (fun x _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))).trans ?_
    rw [volume_of_speeds hV mV hT inter_subset_left]
    exact measure_mono (image_subset_iff.mpr inter_subset_right)

private theorem slower_image {S : Set ℝ}
    (hU : ContDiff ℝ 1 U) (mU : MonotoneOn U (Ici 0))
    (hS : MeasurableSet S) (hs : S ⊆ Ici (0 : ℝ))
    (heq : ∀ s ∈ S, deriv U s ≤ deriv V s) :
    (∫⁻ s in S, ENNReal.ofReal (min (deriv U s) (deriv V s))) = volume (U '' S) := by
  rw [← volume_of_speeds hU mU hS hs]
  apply setLIntegral_congr_fun hS
  intro s h
  simp only [min_eq_left (heq s h)]

/-- Breaking ties in favor of the first endpoint gives an exact Borel optimizer. -/
theorem slowLength_attained
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0)) :
    ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
      (∀ u v, pathTrace U V u v → u ∈ A ∨ v ∈ B) ∧
      slowLength U V = volume A + volume B := by
  let S := Ici (0 : ℝ) ∩ {s | deriv U s ≤ deriv V s}
  let T := Ici (0 : ℝ) ∩ {s | deriv V s < deriv U s}
  have dU := (hU.continuous_deriv le_rfl).measurable
  have dV := (hV.continuous_deriv le_rfl).measurable
  have hS : MeasurableSet S := measurableSet_Ici.inter (measurableSet_le dU dV)
  have hT : MeasurableSet T := measurableSet_Ici.inter (measurableSet_lt dV dU)
  refine ⟨U '' S, V '' T, hS.image_of_monotoneOn (mU.mono inter_subset_left),
    hT.image_of_monotoneOn (mV.mono inter_subset_left), ?_, ?_⟩
  · rintro _ _ ⟨s, hs, rfl, rfl⟩
    rcases le_or_gt (deriv U s) (deriv V s) with h | h
    · exact Or.inl ⟨s, ⟨hs, h⟩, rfl⟩
    · exact Or.inr ⟨s, ⟨hs, h⟩, rfl⟩
  · have disj : Disjoint S T := by
      refine disjoint_left.mpr fun s hs ht => ?_
      exact (not_lt.mpr (show deriv U s ≤ deriv V s from hs.2)) ht.2
    have hu : Ici (0 : ℝ) = S ∪ T := by
      ext s
      simp only [S, T, mem_union, mem_inter_iff, mem_ofPred_eq, ← and_or_left]
      exact (and_iff_left (le_or_gt (deriv U s) (deriv V s))).symm
    unfold slowLength
    rw [hu, lintegral_union hT disj, slower_image (V := V) hU mU hS inter_subset_left
      (fun _ hs => hs.2)]
    congr 1
    rw [← volume_of_speeds hV mV hT inter_subset_left]
    apply setLIntegral_congr_fun hT
    intro s hs
    simp only [min_eq_right (le_of_lt (show deriv V s < deriv U s from hs.2))]

private theorem slow_closed_strip
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (eU : Tendsto U atTop atTop) :
    IsClosed (U '' (Ici (0 : ℝ) ∩ {s | deriv U s ≤ deriv V s})) ∧
    volume (U '' (Ici (0 : ℝ) ∩ {s | deriv U s ≤ deriv V s})) ≤ slowLength U V := by
  let S := Ici (0 : ℝ) ∩ {s | deriv U s ≤ deriv V s}
  have hS : IsClosed S := isClosed_Ici.inter
    (isClosed_le (hU.continuous_deriv le_rfl) (hV.continuous_deriv le_rfl))
  refine ⟨closed_image_on_ray hS inter_subset_left hU.continuous eU, ?_⟩
  rw [← slower_image (V := V) hU mU hS.measurableSet inter_subset_left (fun _ hs => hs.2)]
  exact lintegral_mono_set inter_subset_left

/-- Here ties may be charged twice, ensuring both sets are closed. -/
theorem pathTrace_closedStrip_iff_slowLength
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    ClosedStrip (pathTrace U V) ↔ slowLength U V < ∞ := by
  constructor
  · rintro ⟨A, B, hA, hB, a, b, cov⟩
    exact lt_of_le_of_lt (slowLength_le_cover hU hV mU mV hA.measurableSet hB.measurableSet cov)
      (ENNReal.add_lt_top.mpr ⟨a.lt_top, b.lt_top⟩)
  · intro h
    obtain ⟨hA, a⟩ := slow_closed_strip hU hV mU eU
    obtain ⟨hB, b⟩ := slow_closed_strip hV hU mV eV
    have swap : slowLength V U = slowLength U V := by
      unfold slowLength
      exact lintegral_congr_ae (Eventually.of_forall fun s => congrArg ENNReal.ofReal (min_comm _ _))
    rw [swap] at b
    refine ⟨_, _, hA, hB, (lt_of_le_of_lt a h).ne, (lt_of_le_of_lt b h).ne, ?_⟩
    rintro _ _ ⟨s, hs, rfl, rfl⟩
    rcases le_total (deriv U s) (deriv V s) with h | h
    · exact Or.inl ⟨s, ⟨hs, h⟩, rfl⟩
    · exact Or.inr ⟨s, ⟨hs, h⟩, rfl⟩

private theorem speed_nonneg (hU : ContDiff ℝ 1 U) (mU : MonotoneOn U (Ici 0))
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) : 0 ≤ deriv U s := by
  have hd : HasDerivWithinAt U (deriv U s) (Ici (0 : ℝ)) s :=
    ((hU.differentiable one_ne_zero) s).hasDerivAt.hasDerivWithinAt
  rw [← hd.derivWithin (uniqueDiffOn_Ici _ _ hs)]
  exact mU.derivWithin_nonneg

theorem pathTrace_closedStrip_iff_integrableOn_min
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    ClosedStrip (pathTrace U V) ↔
      IntegrableOn (fun s => min (deriv U s) (deriv V s)) (Ici (0 : ℝ)) := by
  rw [pathTrace_closedStrip_iff_slowLength hU hV mU mV eU eV]
  have hnn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] (fun s => min (deriv U s) (deriv V s)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
    exact le_min (speed_nonneg hU mU hs) (speed_nonneg hV mV hs)
  have hm := (hU.continuous_deriv le_rfl).min (hV.continuous_deriv le_rfl)
  exact ⟨fun h => ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr h⟩,
    fun h => (hasFiniteIntegral_iff_ofReal hnn).mp h.2⟩

/-- Equation (54) of Zhang–Zhou, arXiv:2608.29556v4.
Lean's division by zero implements the prescribed stopped-path convention. -/
noncomputable def cutoffWeight (U V : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv U s * deriv V s / (deriv U s + deriv V s)

theorem weight_min_comparison {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b / (a + b) ≤ min a b ∧ min a b ≤ 2 * (a * b / (a + b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simp [a0, b0]
  · constructor
    · exact le_min ((div_le_iff₀ h).mpr (by nlinarith [sq_nonneg a]))
        ((div_le_iff₀ h).mpr (by nlinarith [sq_nonneg b]))
    · rw [← mul_div_assoc, le_div_iff₀ h]
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab]
        nlinarith [mul_le_mul_of_nonneg_left hab ha]
      · rw [min_eq_right hba]
        nlinarith [mul_le_mul_of_nonneg_right hba hb]

theorem pathTrace_closedStrip_iff_integrableOn_weight
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    ClosedStrip (pathTrace U V) ↔ IntegrableOn (cutoffWeight U V) (Ici (0 : ℝ)) := by
  rw [pathTrace_closedStrip_iff_integrableOn_min hU hV mU mV eU eV]
  have dU := (hU.continuous_deriv le_rfl).measurable
  have dV := (hV.continuous_deriv le_rfl).measurable
  have hw : Measurable (cutoffWeight U V) := (dU.mul dV).div (dU.add dV)
  have hm := (hU.continuous_deriv le_rfl).min (hV.continuous_deriv le_rfl)
  constructor
  · intro h
    refine h.integrable.mono_nonneg hw.aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
      have hu := speed_nonneg hU mU hs
      have hv := speed_nonneg hV mV hs
      exact div_nonneg (mul_nonneg hu hv) (add_nonneg hu hv)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
      exact (weight_min_comparison (speed_nonneg hU mU hs) (speed_nonneg hV mV hs)).1
  · intro h
    refine (h.integrable.const_mul 2).mono_nonneg hm.aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
      exact le_min (speed_nonneg hU mU hs) (speed_nonneg hV mV hs)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
      exact (weight_min_comparison (speed_nonneg hU mU hs) (speed_nonneg hV mV hs)).2

/-- Infimum of the full cost over closed coordinate strips.
The sets are allowed infinite measure here. -/
noncomputable def closedCoverPrice (Γ : ℝ → ℝ → Prop) : ℝ≥0∞ :=
  ⨅ (A : Set ℝ) (B : Set ℝ) (_ : IsClosed A) (_ : IsClosed B)
      (_ : ∀ u v, Γ u v → u ∈ A ∨ v ∈ B), volume A + volume B

/-- Every open cover by coordinate strips of a continuous escaping path
admits a closed refinement inside those same open strips. -/
theorem pathTrace_refine_open
    (hU : Continuous U) (hV : Continuous V)
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop)
    {A B : Set ℝ} (oa : IsOpen A) (ob : IsOpen B)
    (cov : ∀ u v, pathTrace U V u v → u ∈ A ∨ v ∈ B) :
    ∃ C D : Set ℝ, IsClosed C ∧ IsClosed D ∧ C ⊆ A ∧ D ⊆ B ∧
      ∀ u v, pathTrace U V u v → u ∈ C ∨ v ∈ D := by
  let S := Ici (0 : ℝ) ∩ (V ⁻¹' B)ᶜ
  have hc : IsClosed S := isClosed_Ici.inter (ob.preimage hV).isClosed_compl
  have hsub : S ⊆ U ⁻¹' A :=
    fun s hs => (cov _ _ ⟨s, hs.1, rfl, rfl⟩).resolve_right hs.2
  obtain ⟨W, hw, hsw, hwa⟩ := normal_exists_closure_subset hc (oa.preimage hU) hsub
  refine ⟨U '' (Ici 0 ∩ closure W), V '' (Ici 0 ∩ Wᶜ),
    closed_image_on_ray (isClosed_Ici.inter isClosed_closure) inter_subset_left hU eU,
    closed_image_on_ray (isClosed_Ici.inter hw.isClosed_compl) inter_subset_left hV eV,
    image_subset_iff.mpr (inter_subset_right.trans hwa), ?_, ?_⟩
  · apply image_subset_iff.mpr
    intro s hs
    by_contra hn
    exact hs.2 (hsw ⟨hs.1, hn⟩)
  · rintro _ _ ⟨s, hs, rfl, rfl⟩
    by_cases h : s ∈ W
    · exact Or.inl ⟨s, ⟨hs, subset_closure h⟩, rfl⟩
    · exact Or.inr ⟨s, ⟨hs, h⟩, rfl⟩

/-- On such a path the closed infimum is a lower bound even for
arbitrary covers measured by outer volume. -/
theorem pathTrace_closedPrice_le
    (hU : Continuous U) (hV : Continuous V)
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop)
    {A B : Set ℝ} (cov : ∀ u v, pathTrace U V u v → u ∈ A ∨ v ∈ B) :
    closedCoverPrice (pathTrace U V) ≤ volume A + volume B := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hp : (ε : ℝ≥0∞) / 2 ≠ 0 := (ENNReal.half_pos (by exact_mod_cast hε.ne')).ne'
  obtain ⟨X, ax, ox, px⟩ := A.exists_isOpen_le_add volume hp
  obtain ⟨Y, by', oy, py⟩ := B.exists_isOpen_le_add volume hp
  obtain ⟨C, D, hc, hd, cx, dy, cd⟩ :=
    pathTrace_refine_open hU hV eU eV ox oy (fun u v h => (cov u v h).imp (fun hu => ax hu) (fun hv => by' hv))
  calc
    closedCoverPrice (pathTrace U V) ≤ volume C + volume D :=
      iInf_le_of_le C (iInf_le_of_le D (iInf_le_of_le hc (iInf_le_of_le hd (iInf_le _ cd))))
    _ ≤ (volume A + (ε : ℝ≥0∞)/2) + (volume B + (ε : ℝ≥0∞)/2) :=
      add_le_add ((measure_mono cx).trans px) ((measure_mono dy).trans py)
    _ = _ := by rw [add_add_add_comm, ENNReal.add_halves]

/-- The integral is also the exact infimum over closed covers. -/
theorem pathTrace_closedPrice_eq_slowLength
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    closedCoverPrice (pathTrace U V) = slowLength U V := by
  apply le_antisymm
  · obtain ⟨A, B, _, _, cov, eq⟩ := slowLength_attained hU hV mU mV
    exact (pathTrace_closedPrice_le hU.continuous hV.continuous eU eV cov).trans eq.ge
  · unfold closedCoverPrice
    exact le_iInf fun _ => le_iInf fun _ => le_iInf fun hc => le_iInf fun hd =>
      le_iInf fun cov => slowLength_le_cover hU hV mU mV hc.measurableSet hd.measurableSet cov

end Gravity


