import Gpt.GravityGlobalBeam
import Gpt.GravityLimit

/-!
The endpoint exceptions may be chosen so that one matrix inequality
holds simultaneously on the entire sphere. The core energy is retained
as a matrix, without replacing it by its smallest eigenvalue.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a d : ℝ} {D B F : ℝ → Mat n}

theorem credit_exceptional (hc : Continuous F) (hs : ∀ s, (F s).IsSymm) (hd : 0 < d) :
    ∃ S : Set ℝ, IsClosed S ∧ volume S ≤ ENNReal.ofReal ((n:ℝ)/d) ∧
      ∀ t, 0 ≤ t → MatrixHigh d (mCredit F t) → t ∈ S := by
  let A := {s : ℝ | 0 ≤ s ∧ MatrixHigh d (mCredit F s)}
  refine ⟨closure A,isClosed_closure,?_,fun t ht hh => subset_closure (show t ∈ A from ⟨ht,hh⟩)⟩
  let P (L : ℝ) := closure A ∩ Iic L
  have hP : Monotone P := fun _ _ h => inter_subset_inter_right _ (Iic_subset_Iic.mpr h)
  have he : (⋃ L, P L) = closure A := by
    exact Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
      (fun t ht => mem_iUnion.mpr ⟨t,ht,show t ≤ t from le_rfl⟩)
  rw [← he,hP.measure_iUnion]
  refine iSup_le fun L => ?_
  let K := max L 0 + 1
  have hk : 0 ≤ K := by unfold K; linarith [le_max_right L 0]
  have hl : L < K := by unfold K; linarith [le_max_left L 0]
  obtain ⟨S,hS,_,hm,h⟩ := matrix_high_cover hk hd hc.continuousOn (fun s _ => hs s)
  apply le_trans _ hm
  apply measure_mono
  intro t ht
  by_contra hn
  have ho : IsOpen (Iio K ∩ Sᶜ) := isOpen_Iio.inter hS.isOpen_compl
  obtain ⟨s,hs',ha⟩ := mem_closure_iff.mp ht.1 _ ho
    (show t ∈ Iio K ∩ Sᶜ from ⟨ht.2.trans_lt hl,hn⟩)
  exact hs'.2 (h s ⟨ha.1,(show s < K from hs'.1).le⟩ ha.2)

theorem credit_eventual (hc : Continuous F) (hs : ∀ s, (F s).IsSymm) (hd : 0 < d) (a : ℝ) :
    ∀ᶠ u in affineEnd, a ≤ u ∧ ¬ MatrixHigh d (mCredit F (u-a)) := by
  obtain ⟨S,hS,hm,h⟩ := credit_exceptional hc hs hd
  refine eventually_affineEnd.mpr
    ⟨a,(fun s : ℝ => s + -a) ⁻¹' S,hS.preimage (continuous_id'.add continuous_const),?_,?_⟩
  · rw [measure_preimage_add_right]
    exact (lt_of_le_of_lt hm ENNReal.ofReal_lt_top).ne
  · intro t ht hn
    exact ⟨ht,fun he => hn (h _ (sub_nonneg.mpr ht) he)⟩

theorem WholeBeam.uniform_upper (h : WholeBeam B D) (hD : Continuous D)
    (ha : 0 ≤ a) (hd : 0 < d) :
    ∀ᶠ p : ℝ × ℝ in affineEnd ×ˢ affineEnd, ∀ x : Fin n → ℝ,
      x ⬝ᵥ (mCut D p.1 p.2 *ᵥ x) ≤
        x ⬝ᵥ ((-mEnergy B a) *ᵥ x) + (d+d) * (x ⬝ᵥ x) := by
  let F (s : ℝ) := B (-a-s)
  let G (s : ℝ) := -B (a+s)
  have hf : Continuous F := h.cont.comp (continuous_const.sub continuous_id')
  have hg : Continuous G := (h.cont.comp (continuous_const.add continuous_id')).neg
  have ef := credit_eventual hf (fun s => (h _).1) hd a
  have eg := credit_eventual hg (fun s => (h _).1.neg) hd a
  refine eventually_prod_iff.mpr ⟨_,ef,_,eg,?_⟩
  intro u hu v hv x
  have he := (h.beam (max u v)).mBudget hD ha (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hv.1)
    (by linarith [le_max_left u v]) (by linarith [le_max_right u v])
  rw [add_sub_cancel, add_sub_cancel] at he
  by_cases hx : x = 0
  · simp [hx]
  rw [Matrix.neg_mulVec, dotProduct_neg]
  by_contra! hne
  have hh : MatrixHigh (d+d) (mCut D u v + mEnergy B a) := by
    refine ⟨x,hx,?_⟩
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith
  rw [← he] at hh
  exact hh.split.elim hu.2 hv.2

end Gravity.Parallel
