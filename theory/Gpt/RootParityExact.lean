import Gpt.RootParityEnds
import Gpt.RootParityUpper
import Gpt.RootParityLower

/-!
Sharp finite consistency for shear records. Rounding is applied to
the ratio of the full observation span to the shortest window length.
The construction uses interior marks and does not impose a separation
scale on the positions.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set

variable {W : Widths} {R α : ℝ}

/-- The exact size of a worst minimal conflict. The interior value is
the largest odd integer at most the rounded span plus two. -/
def witnessNumber (W : Widths) (R : ℝ) : ℕ :=
  if W.e = 0 ∨ W.e = 1 then 2
  else if ⌈2*R/W.L⌉₊ % 2 = 0 then ⌈2*R/W.L⌉₊ + 1
  else ⌈2*R/W.L⌉₊ + 2

/-- Valid at integer relative spans as well, starting at three.
The reference intensity is fixed across all lists and sublists. -/
theorem exact_witness_size (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2)
    (room : 3 ≤ 2*R/W.L) :
    IsLeast {j | W.WitnessSize α R j} (W.witnessNumber R) := by
  unfold witnessNumber
  split
  · exact endpoint_witness_size (by assumption) ha ((le_div_iff₀ W.pos).mp room) hs
  · rename_i h
    have lo := lt_of_le_of_ne W.lo (Ne.symm (not_or.mp h).1)
    have hi := lt_of_le_of_ne W.hi (not_or.mp h).2
    have hd : 2 < ⌈2*R/W.L⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
    have hform : (if ⌈2*R/W.L⌉₊ % 2 = 0 then ⌈2*R/W.L⌉₊ + 1
        else ⌈2*R/W.L⌉₊ + 2) = 2*((⌈2*R/W.L⌉₊-1)/2)+3 := by
      split <;> omega
    rw [hform]
    exact ⟨parity_witness_size lo hi ha hs room,
      fun _ p => ParityLower.lower lo hi ha hs room p⟩

/-- A test budget works for every finite table exactly at and above
the threshold. -/
theorem witness_size_iff (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2)
    (room : 3 ≤ 2*R/W.L) (j : ℕ) :
    W.WitnessSize α R j ↔ W.witnessNumber R ≤ j := by
  have minSize := exact_witness_size ha hs room
  refine ⟨fun h => minSize.2 h, ?_⟩
  intro hj n hn X Y hx bad
  have ok : W.WitnessSize α R (W.witnessNumber R) := minSize.1
  obtain ⟨s, ne, hc, h⟩ := ok n hn X Y hx bad
  exact ⟨s, ne, hc.trans hj, h⟩

#print axioms exact_witness_size
#print axioms witness_size_iff
end Gravity.Windows.Widths

