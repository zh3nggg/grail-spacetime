import Gpt.RootMarkCriterion

/-!
Every two of three marks are individually attainable on the given
slab with all windows, but all three cannot coexist. The first
short interval needs the high slope at the common endpoint while
the second needs the low slope there.
-/
noncomputable section
namespace Gravity.Windows.Widths.Triple
open Parallel Matrix Set Plane MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

def observation : Widths where
  S := Ici 1
  L := 1
  pos := zero_lt_one
  first := mem_Ici.mpr le_rfl
  least := fun h => mem_Ici.mp h
  e := 1/10
  lo := by norm_num
  hi := by norm_num

def X (i : Fin 3) : ℝ := if i=0 then 0 else if i=1 then 2/5 else 4/5
def Y (i : Fin 3) : ℝ := if i=0 then 0 else if i=1 then 16/25 else 4/5

theorem single (i j : Fin 3) (h : i < j) :
    observation.allLong.Realizable (1/4) 2 (X i) (X j-X i) (Y j-Y i) := by
  have ht : 0 < X j-X i := by
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [X]
  have hl : X j-X i < 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [X]
  have side : -(2:ℝ) ≤ X i-1 := by fin_cases i <;> norm_num [X]
  have hy : X i+(X j-X i) ≤ 2 := by
    have hu : X j ≤ 2 := by fin_cases j <;> norm_num [X]
    linarith
  apply (sandwich_iff (by norm_num) (by norm_num [allLong,observation]) ht hl
    (mem_Ici.mpr (by change 1 ≤ 1+(X j-X i);linarith))
    (by linarith) hy (Or.inl side)).mpr
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    norm_num [allLong,observation,Allowed,X,Y]

theorem conflict : ¬ observation.allLong.Records (1/4) 2 X Y := by
  intro h
  obtain ⟨_,p⟩ := h.paint (by norm_num) (by norm_num [observation])
    (fun i => by fin_cases i <;> norm_num [X])
  have hi := ((p.contact 1 0 (by norm_num [X])).shortHi
    (by norm_num [X,observation]) (by norm_num [X,Y,observation])).1
  have lo := ((p.contact 2 1 (by norm_num [X])).shortLo
    (by norm_num [X,observation]) (by norm_num [X,Y,observation])).2
  have he := hi.symm.trans lo
  norm_num [observation] at he

theorem pairwise_incomplete :
    (∀ i j : Fin 3, i < j →
      ∃ B D, Sandwich 2 B D ∧ observation.allLong.Admits 2 (measured (1/4) B) ∧
        (∫ y in X i..X j, measured (1/4) B y) = Y j-Y i) ∧
    ¬ observation.allLong.Records (1/4) 2 X Y := by
  refine ⟨fun i j h => ?_,conflict⟩
  simpa only [Realizable,add_sub_cancel] using single i j h

#print axioms pairwise_incomplete
end Gravity.Windows.Widths.Triple
