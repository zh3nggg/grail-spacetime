import Gpt.GravitySampling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.NormNum

/-!
For disjoint families of endpoint boxes, the price of a coordinate-strip
cover is the sum of the shorter projections. Boundary points may be shared.
No interval geometry or positive-measure assumption is needed for the
general comparison. The explicit dyadic example has arbitrarily late
nonempty rectangles with positive, but nonuniform, side lengths.
-/

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal Function

namespace Gravity

def boxTrace (S T : ℕ → Set ℝ) (u v : ℝ) : Prop :=
  ∃ n, u ∈ S n ∧ v ∈ T n

def boxLength (S T : ℕ → Set ℝ) : ℝ≥0∞ :=
  ∑' n, min (volume (S n)) (volume (T n))

variable {S T : ℕ → Set ℝ} {A B : Set ℝ}

private theorem restricted_sum_le (mS : ∀ n, MeasurableSet (S n))
    (dS : Pairwise (AEDisjoint volume on S)) (mA : MeasurableSet A) :
    (∑' n, volume (S n ∩ A)) ≤ volume A := by
  have hd : Pairwise (AEDisjoint volume on fun n => S n ∩ A) :=
    fun _ _ h => (dS h).mono inter_subset_left inter_subset_left
  rw [← measure_iUnion₀ hd (fun i => ((mS i).inter mA).nullMeasurableSet)]
  exact measure_mono (iUnion_subset (fun _ => inter_subset_right))

/-- Covering each full product needs at least one of its entire projections. -/
theorem boxLength_le_cover
    (mS : ∀ n, MeasurableSet (S n)) (mT : ∀ n, MeasurableSet (T n))
    (dS : Pairwise (AEDisjoint volume on S)) (dT : Pairwise (AEDisjoint volume on T))
    (mA : MeasurableSet A) (mB : MeasurableSet B)
    (cov : ∀ u v, boxTrace S T u v → u ∈ A ∨ v ∈ B) :
    boxLength S T ≤ volume A + volume B := by
  refine le_trans ?_ (add_le_add (restricted_sum_le mS dS mA) (restricted_sum_le mT dT mB))
  rw [← tsum_add]
  apply tsum_le_tsum
  intro n
  change min (volume (S n)) (volume (T n)) ≤ volume (S n ∩ A) + volume (T n ∩ B)
  by_cases h : S n ⊆ A
  · rw [inter_eq_self_of_subset_left h]
    exact (min_le_left _ _).trans le_self_add
  · obtain ⟨u, hu, hm⟩ := not_subset.mp h
    have hh : T n ⊆ B := fun v hv => (cov u v ⟨n, hu, hv⟩).resolve_left hm
    rw [inter_eq_self_of_subset_left hh]
    exact (min_le_right _ _).trans le_add_self

/-- The selected short sides give a closed cover even if different boxes overlap. -/
theorem boxTrace_closed_cover
    (cS : ∀ n, IsClosed (S n)) (cT : ∀ n, IsClosed (T n))
    (lS : LocallyFinite S) (lT : LocallyFinite T) :
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧
      (∀ u v, boxTrace S T u v → u ∈ A ∨ v ∈ B) ∧ volume A + volume B ≤ boxLength S T := by
  classical
  let L (n : ℕ) := if volume (S n) ≤ volume (T n) then S n else ∅
  let R (n : ℕ) := if volume (S n) ≤ volume (T n) then ∅ else T n
  have lL : LocallyFinite L := lS.subset (fun n => by unfold L; split <;> simp)
  have lR : LocallyFinite R := lT.subset (fun n => by unfold R; split <;> simp)
  have cL : ∀ n, IsClosed (L n) := fun n => by unfold L; split <;> simp [cS]
  have cR : ∀ n, IsClosed (R n) := fun n => by unfold R; split <;> simp [cT]
  refine ⟨⋃ n, L n, ⋃ n, R n, lL.isClosed_iUnion cL, lR.isClosed_iUnion cR, ?_, ?_⟩
  · rintro u v ⟨n, hu, hv⟩
    by_cases h : volume (S n) ≤ volume (T n)
    · exact Or.inl (mem_iUnion.mpr ⟨n, by simpa [L, h] using hu⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨n, by simpa [R, h] using hv⟩)
  · refine (add_le_add (measure_iUnion_le L) (measure_iUnion_le R)).trans ?_
    rw [← tsum_add]
    apply tsum_le_tsum
    intro n
    by_cases h : volume (S n) ≤ volume (T n)
    · simp [L, R, h]
    · simp [L, R, h, min_eq_right (le_of_not_ge h)]

theorem boxTrace_closedStrip_iff
    (cS : ∀ n, IsClosed (S n)) (cT : ∀ n, IsClosed (T n))
    (lS : LocallyFinite S) (lT : LocallyFinite T)
    (dS : Pairwise (AEDisjoint volume on S)) (dT : Pairwise (AEDisjoint volume on T)) :
    ClosedStrip (boxTrace S T) ↔ boxLength S T < ∞ := by
  constructor
  · rintro ⟨A, B, hA, hB, a, b, cov⟩
    exact lt_of_le_of_lt (boxLength_le_cover (fun n => (cS n).measurableSet)
        (fun n => (cT n).measurableSet) dS dT hA.measurableSet hB.measurableSet cov)
      (ENNReal.add_lt_top.mpr ⟨a.lt_top, b.lt_top⟩)
  · intro h
    obtain ⟨A, B, hA, hB, cov, price⟩ := boxTrace_closed_cover cS cT lS lT
    obtain ⟨a, b⟩ := ENNReal.add_lt_top.mp (lt_of_le_of_lt price h)
    exact ⟨A, B, hA, hB, a.ne, b.ne, cov⟩

/-- Both sides of the nth rectangle run from n to n + 2⁻ⁿ. -/
def dyadicInterval (n : ℕ) := Icc (n : ℝ) ((n : ℝ) + (2⁻¹ : ℝ) ^ n)
def dyadicBoxes := boxTrace dyadicInterval dyadicInterval

theorem dyadicBoxes_nonneg (u v : ℝ) (h : dyadicBoxes u v) : 0 ≤ u ∧ 0 ≤ v := by
  obtain ⟨n, hu, hv⟩ := h
  exact ⟨(Nat.cast_nonneg n).trans hu.1, (Nat.cast_nonneg n).trans hv.1⟩

theorem dyadicBoxes_cofinal : Cofinal dyadicBoxes := by
  intro r
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have h : (n : ℝ) ∈ dyadicInterval n := ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  exact ⟨n, n, ⟨n, h, h⟩, hn.le, hn.le⟩

theorem dyadicInterval_locallyFinite : LocallyFinite dyadicInterval := by
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨Iio (n : ℝ), Iio_mem_nhds hn, (finite_Iio n).subset ?_⟩
  rintro k ⟨y, hy, hy'⟩
  exact Nat.cast_lt.mp (lt_of_le_of_lt hy.1 hy')

theorem dyadicBoxes_length : boxLength dyadicInterval dyadicInterval = 2 := by
  unfold boxLength dyadicInterval
  simp only [min_self, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  exact ENNReal.tsum_geometric_two

theorem dyadicBoxes_closedStrip : ClosedStrip dyadicBoxes := by
  have h : ∀ n, IsClosed (dyadicInterval n) := fun _ => isClosed_Icc
  obtain ⟨A, B, hA, hB, cov, price⟩ :=
    boxTrace_closed_cover h h dyadicInterval_locallyFinite dyadicInterval_locallyFinite
  rw [dyadicBoxes_length] at price
  obtain ⟨a, b⟩ := ENNReal.add_lt_top.mp (lt_of_le_of_lt price (by simp))
  exact ⟨A, B, hA, hB, a.ne, b.ne, cov⟩

end Gravity

