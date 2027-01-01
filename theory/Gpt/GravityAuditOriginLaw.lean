import Gpt.GravityAuditOrigins
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular

/-!
For finite Borel measures on the line, singularity is equivalent
to concentration on countably many closed Lebesgue-null sets.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ : Measure ℝ} {S : Set ℝ}

theorem SmallOrigins.singular_of_ae (h : SmallOrigins S) (ha : ∀ᵐ t ∂μ, t ∈ S) :
    μ ⟂ₘ volume := by
  obtain ⟨K,hc,hz,hs⟩ := h
  have he : ∀ᵐ t ∂μ, t ∈ ⋃ i, K i := ha.mono fun _ ht => hs ht
  exact Measure.MutuallySingular.symm
    ⟨_,MeasurableSet.iUnion (fun i => (hc i).measurableSet),measure_iUnion_null hz,
      ae_iff.mp he⟩

theorem singular_iff_ae_small (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ ⟂ₘ volume ↔ ∃ S : Set ℝ, SmallOrigins S ∧ ∀ᵐ t ∂μ, t ∈ S := by
  constructor
  · intro h
    obtain ⟨E,he,hv,hm⟩ := h.symm
    obtain ⟨u,_,hpos,hu⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
    choose K hs hc hl using fun i => he.exists_isClosed_sdiff_lt
      (measure_ne_top μ E) (hpos i).1.ne'
    have hz (i : ℕ) : volume (K i) = 0 := measure_mono_null (hs i) hv
    have hg : μ (E \ ⋃ i, K i) = 0 := by
      by_contra hn
      obtain ⟨i,hi⟩ := (hu.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hn))).exists
      exact hi.not_ge ((measure_mono (sdiff_subset_sdiff_right (subset_iUnion K i))).trans
        (hl i).le)
    refine ⟨_,⟨K,hc,hz,Subset.rfl⟩,ae_iff.mpr ?_⟩
    refine measure_mono_null ?_ (measure_union_null hm hg)
    intro x hx
    by_cases h : x ∈ E
    · exact Or.inr ⟨h,hx⟩
    · exact Or.inl h
  · rintro ⟨S,hs,h⟩
    exact hs.singular_of_ae h

end Gravity
