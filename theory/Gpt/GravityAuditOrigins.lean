import Gpt.GravityAuditBoxes
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
Affine-origin changes for arbitrary paired cutoffs. The interval
[-u,v] becomes [h-u,h+v], so the new endpoint pair is (u-h,v+h).
A separate tail threshold is allowed for each translated origin.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ENNReal Topology

def translated (Γ : ℝ → ℝ → Prop) (h u v : ℝ) : Prop := Γ (u+h) (v-h)

def SmallOrigins (S : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ j, IsClosed (K j)) ∧ (∀ j, volume (K j) = 0) ∧ S ⊆ ⋃ j, K j

def Captured (Γ : ℝ → ℝ → Prop) (A B : Set ℝ) : Set ℝ :=
  {h | ∃ r : ℝ, ∀ u v, Tail Γ r u v → u-h ∈ A ∨ v+h ∈ B}

variable {Γ : ℝ → ℝ → Prop} {S A B : Set ℝ}

theorem translated_tail {P : ℝ → ℝ → Prop} (h : ℝ) :
    (∃ r, ∀ u v, Tail (translated Γ h) r u v → P u v) ↔
      ∃ r, ∀ u v, Tail Γ r u v → P (u-h) (v+h) := by
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r + |h|,?_⟩
    rintro u v ⟨huv,hu,hv⟩
    exact hr _ _ ⟨by simpa [translated] using huv,by linarith [le_abs_self h],
      by linarith [neg_le_abs h]⟩
  · rintro ⟨r,hr⟩
    refine ⟨r + |h|,?_⟩
    rintro u v ⟨huv,hu,hv⟩
    simpa using hr (u+h) (v-h) ⟨huv,by linarith [neg_le_abs h],by linarith [le_abs_self h]⟩

theorem Cofinal.translated (hc : Cofinal Γ) (h : ℝ) : Cofinal (Gravity.translated Γ h) := by
  intro r
  obtain ⟨u,v,hh,hu,hv⟩ := hc (r + |h|)
  exact ⟨u-h,v+h,by simpa [Gravity.translated] using hh,
    by linarith [le_abs_self h],by linarith [neg_le_abs h]⟩

theorem SmallOrigins.mono {T : Set ℝ} (h : SmallOrigins S) (ht : T ⊆ S) :
    SmallOrigins T := by
  obtain ⟨K,hk,hz,hc⟩ := h
  exact ⟨K,hk,hz,ht.trans hc⟩

theorem SmallOrigins.null (h : SmallOrigins S) : volume S = 0 := by
  obtain ⟨K,_,hz,hc⟩ := h
  exact measure_mono_null hc (measure_iUnion_null hz)

namespace Origin

def slab (Γ : ℝ → ℝ → Prop) (A B : Set ℝ) (j : ℕ) : Set ℝ :=
  Icc (-(j:ℝ)) j ∩
    ⋂ u : ℝ, ⋂ v : ℝ, ⋂ _ : Tail Γ j u v,
      (((fun h => u-h) ⁻¹' A) ∪ ((fun h => v+h) ⁻¹' B))

theorem slab_closed (ha : IsClosed A) (hb : IsClosed B) (j : ℕ) :
    IsClosed (slab Γ A B j) :=
  isClosed_Icc.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (ha.preimage (continuous_const.sub continuous_id')).union
      (hb.preimage (continuous_const.add continuous_id')))

theorem tail_volume (ha : IsClosed A) (hm : volume A ≠ ⊤) :
    Tendsto (fun r : ℝ => volume (A ∩ Ici r)) atTop (𝓝 0) := by
  let S (r : ℝ) := A ∩ Ici r
  have sm : ∀ r, NullMeasurableSet (S r) volume :=
    fun r => (ha.measurableSet.inter measurableSet_Ici).nullMeasurableSet
  have sa : Antitone S := fun _ _ h => inter_subset_inter_right _ (Ici_subset_Ici.mpr h)
  have ss : (⋂ r, S r) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨r, hr⟩ := exists_gt x
    exact hr.not_ge (mem_iInter.mp hx r).2
  have h := tendsto_measure_iInter_atTop sm sa
    ⟨0, (lt_of_le_of_lt (measure_mono inter_subset_left) hm.lt_top).ne⟩
  rw [ss,measure_empty] at h
  exact h

theorem reflected_volume (u : ℝ) (S : Set ℝ) :
    volume ((fun h => u - h) ⁻¹' S) = volume S := by
  rw [show (fun h => u - h) ⁻¹' S = Neg.neg ⁻¹' ((fun h => u + h) ⁻¹' S) by
        ext x; simp [sub_eq_add_neg],
    Measure.measure_preimage_neg,measure_preimage_add]

theorem slab_null (hc : Cofinal Γ) (ha : IsClosed A) (hb : IsClosed B)
    (ma : volume A ≠ ⊤) (mb : volume B ≠ ⊤) (j : ℕ) :
    volume (slab Γ A B j) = 0 := by
  have h := (tail_volume ha ma).add (tail_volume hb mb)
  rw [add_zero] at h
  by_contra hn
  obtain ⟨r,hr⟩ := (h.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hn))).exists
  obtain ⟨u,v,huv,hu,hv⟩ := hc (max j (r+j))
  have sub : slab Γ A B j ⊆
      ((fun h => u - h) ⁻¹' (A ∩ Ici r)) ∪ ((fun h => v + h) ⁻¹' (B ∩ Ici r)) := by
    rintro x ⟨⟨hx,hx'⟩,hh⟩
    obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
    obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
    have hh' := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hh u) v) ⟨huv,hu,hv⟩
    rcases hh' with e|e
    · exact Or.inl ⟨e,by change r ≤ u - x; linarith⟩
    · exact Or.inr ⟨e,by change r ≤ v + x; linarith⟩
  have hm := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
  rw [reflected_volume,measure_preimage_add] at hm
  exact hr.not_ge hm

end Origin

theorem captured_small (hc : Cofinal Γ) (ha : IsClosed A) (hb : IsClosed B)
    (ma : volume A ≠ ⊤) (mb : volume B ≠ ⊤) : SmallOrigins (Captured Γ A B) := by
  refine ⟨Origin.slab Γ A B,Origin.slab_closed ha hb,Origin.slab_null hc ha hb ma mb,?_⟩
  rintro h ⟨r,hr⟩
  obtain ⟨j,hj⟩ := exists_nat_ge (max r |h|)
  obtain ⟨hr',hh⟩ := max_le_iff.mp hj
  refine mem_iUnion.mpr ⟨j,abs_le.mp hh,?_⟩
  simp only [mem_iInter]
  exact fun u v hv => hr u v ⟨hv.1,hr'.trans hv.2.1,hr'.trans hv.2.2⟩

end Gravity
