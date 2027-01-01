import Gpt.GravityAuditPath
import Gpt.GravityWitness

/-!
The role of closedness for irregular measurement schedules. A countable
dense diagonal determines the same universal sign conclusion as the
whole diagonal. An escaping sequence of endpoint pairs never does.
-/

noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal

namespace Gravity

def diagonalTrace (S : Set ℝ) (u v : ℝ) : Prop := u ∈ S ∧ v = u

/-- On a diagonal set of samples the exact closed price sees the closure. -/
theorem diagonalTrace_closedPrice (S : Set ℝ) :
    closedCoverPrice (diagonalTrace S) = volume (closure S) := by
  apply le_antisymm
  · have hcov : ∀ u v, diagonalTrace S u v → u ∈ closure S ∨ v ∈ (∅ : Set ℝ) :=
      fun _ _ h => Or.inl (subset_closure h.1)
    unfold closedCoverPrice
    refine iInf_le_of_le (closure S) (iInf_le_of_le ∅
      (iInf_le_of_le isClosed_closure (iInf_le_of_le isClosed_empty (iInf_le_of_le hcov ?_))))
    simp
  · unfold closedCoverPrice
    refine le_iInf fun A => le_iInf fun B => le_iInf fun ha => le_iInf fun hb =>
      le_iInf fun hcov => ?_
    have sub : S ⊆ A ∪ B := fun x hx => hcov x x ⟨hx, rfl⟩
    exact (measure_mono (closure_minimal sub (ha.union hb))).trans (measure_union_le A B)

theorem diagonalTrace_closedStrip_iff (S : Set ℝ) :
    ClosedStrip (diagonalTrace S) ↔ volume (closure S) ≠ ⊤ := by
  constructor
  · rintro ⟨A, B, hA, hB, a, b, cov⟩
    have sub : S ⊆ A ∪ B := fun x hx => cov x x ⟨hx, rfl⟩
    exact (lt_of_le_of_lt (measure_mono (closure_minimal sub (hA.union hB)))
      (measure_union_ne_top a b).lt_top).ne
  · exact fun h => ⟨closure S, ∅, isClosed_closure, isClosed_empty, h,
      by simp, fun _ _ he => Or.inl (subset_closure he.1)⟩

/-- A countable set of nonnegative observation times has outer volume
zero and can still have infinite closed price. Its enumeration need
not escape to infinity in the ordinary sequential sense. -/
theorem exists_countable_detecting_diagonal :
    ∃ S : Set ℝ, S.Countable ∧ S ⊆ Ici 0 ∧ volume S = 0 ∧ Cofinal (diagonalTrace S) ∧
      closedCoverPrice (diagonalTrace S) = ⊤ ∧ ∀ m : ℝ, 0 < m → Detects m (diagonalTrace S) := by
  obtain ⟨S, hc, hsub, hcl⟩ := TopologicalSpace.exists_countable_dense_subset (Ici (0 : ℝ))
  have inf : volume (closure S) = ⊤ :=
    top_unique ((Real.volume_Ici (a := 0)).ge.trans (measure_mono hcl))
  have hco : Cofinal (diagonalTrace S) := by
    intro r
    have hne : ¬ S ⊆ Iic r := by
      intro h
      obtain ⟨x, hx⟩ := exists_gt (max 0 r)
      have hh := hcl (show x ∈ Ici (0 : ℝ) from (max_lt_iff.mp hx).1.le)
      exact (max_lt_iff.mp hx).2.not_ge (closure_minimal h isClosed_Iic hh)
    obtain ⟨x, hs, hr⟩ := not_subset.mp hne
    have hxr : r < x := lt_of_not_ge hr
    exact ⟨x, x, ⟨hs, rfl⟩, hxr.le, hxr.le⟩
  refine ⟨S, hc, hsub, hc.measure_zero _, hco, (diagonalTrace_closedPrice S).trans inf, ?_⟩
  intro m hm
  have pos : ∀ u v, diagonalTrace S u v → 0 ≤ u ∧ 0 ≤ v := by
    rintro u _ ⟨hu, rfl⟩
    exact ⟨hsub hu, hsub hu⟩
  rw [detects_iff_no_strip hm pos, diagonalTrace_closedStrip_iff]
  exact not_not.mpr inf

def sequenceTrace (U V : ℕ → ℝ) (u v : ℝ) : Prop :=
  ∃ n, u = U n ∧ v = V n

variable {U V : ℕ → ℝ}

/-- It is enough for just the first coordinate of the sequence to escape. -/
theorem sequenceTrace_closedStrip (eU : Tendsto U atTop atTop) :
    ClosedStrip (sequenceTrace U V) := by
  have hloc : LocallyFinite (fun n => ({U n} : Set ℝ)) := by
    intro x
    obtain ⟨y, hy⟩ := exists_gt x
    obtain ⟨n, hn⟩ := eventually_atTop.mp (eU.eventually (eventually_ge_atTop y))
    refine ⟨Iio y, Iio_mem_nhds hy, (finite_Iio n).subset ?_⟩
    rintro k ⟨z, hz, hz'⟩
    obtain rfl : z = U k := hz
    exact lt_of_not_ge (fun hk => (show U k < y from hz').not_ge (hn k hk))
  have hr : IsClosed (range U) := by
    have main : (⋃ n, ({U n} : Set ℝ)) = range U := by
      ext x
      simp only [mem_iUnion, mem_singleton_iff, mem_range, eq_comm]
    rw [← main]
    exact hloc.isClosed_iUnion (fun _ => isClosed_singleton)
  have hz : volume (range U) = 0 := (countable_range U).measure_zero _
  refine ⟨range U, ∅, hr, isClosed_empty, by simp [hz], by simp, ?_⟩
  rintro _ _ ⟨n, rfl, _⟩
  exact Or.inl (mem_range_self n)

theorem sequenceTrace_not_detects {m : ℝ} (hm : 0 < m) (eU : Tendsto U atTop atTop) :
    ¬ Detects m (sequenceTrace U V) := by
  intro h
  obtain ⟨A, B, hA, hB, a, b, cov⟩ := sequenceTrace_closedStrip (V := V) eU
  exact (detects_iff hm).mp h 0 ⟨A, B, hA, hB, a, b, fun u v huv => cov u v huv.1⟩

end Gravity

