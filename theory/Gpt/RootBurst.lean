import Gpt.RootDichotomy
import Gpt.GravityAuditDense

/-!
A locally finite counterexample to identifying thin covers with
closed covers. In cell n, sample all interior uniform grids of sizes
1 through n+1. The pairs are diagonal.
-/
noncomputable section
namespace Gravity.Burst
open MeasureTheory Set Topology Filter

def mark (n k : ℕ) (j : Fin (k+1)) : ℝ :=
  (n:ℝ) + ((j.val:ℝ)+1)/((k:ℝ)+2)

lemma inside (n k : ℕ) (j : Fin (k+1)) :
    mark n k j ∈ Ioo (n:ℝ) (n+1) := by
  have hh : (j.val:ℝ) < k+1 := by exact_mod_cast j.isLt
  unfold mark
  exact ⟨lt_add_of_pos_right _ (by positivity),
    add_lt_add_right ((div_lt_one (by positivity : 0 < (k:ℝ)+2)).mpr (by linarith)) _⟩

lemma spaced (n k : ℕ) (i j : Fin (k+1)) (h : i < j) :
    1/((k:ℝ)+2) ≤ mark n k j - mark n k i := by
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold mark
  rw [add_sub_add_left_eq_sub,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def block (n : ℕ) : Set ℝ :=
  ⋃ k : Fin (n+1), range (mark n k.val)

def times : Set ℝ := ⋃ n : ℕ, block n
def schedule := diagonalTrace times

theorem member {n k : ℕ} (h : k ≤ n) (j : Fin (k+1)) : mark n k j ∈ times :=
  mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_iff.mpr h⟩,j,rfl⟩⟩

theorem cofinal : Cofinal schedule := by
  intro r
  obtain ⟨n,hn⟩ := exists_nat_gt r
  let j : Fin (0+1) := 0
  have he := (hn.trans (inside n 0 j).1).le
  exact ⟨_,_,⟨member (Nat.zero_le n) j,rfl⟩,he,he⟩

theorem finite_block (n : ℕ) : (block n).Finite :=
  finite_iUnion fun _ => finite_range _

theorem closed_times : IsClosed times := by
  have hloc : LocallyFinite block := by
    intro x
    obtain ⟨y,hy⟩ := exists_gt x
    obtain ⟨n,hn⟩ := exists_nat_gt y
    refine ⟨Iio y,Iio_mem_nhds hy,(finite_Iio n).subset ?_⟩
    rintro k ⟨z,hz,hz'⟩
    obtain ⟨j,f,rfl⟩ := mem_iUnion.mp hz
    have hh := ((inside k j.val f).1.trans (show mark k j.val f < y from hz')).trans hn
    exact_mod_cast hh
  exact hloc.isClosed_iUnion (fun n => (finite_block n).isClosed)

theorem covered : ClosedStrip schedule := by
  have hc : times.Countable := countable_iUnion (fun n => (finite_block n).countable)
  have he : volume times = 0 := hc.measure_zero _
  exact ⟨times,∅,closed_times,isClosed_empty,by simp [he],by simp,fun _ _ h => Or.inl h.1⟩

theorem fails {m : ℝ} (hm : 0 < m) : ¬ Detects m schedule := by
  intro h
  obtain ⟨A,B,hA,hB,ma,mb,cov⟩ := covered
  exact (detects_iff hm).mp h 0 ⟨A,B,hA,hB,ma,mb,fun u v huv => cov u v huv.1⟩

#print axioms fails
end Gravity.Burst
