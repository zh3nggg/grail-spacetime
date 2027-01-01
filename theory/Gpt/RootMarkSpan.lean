import Gpt.RootMarkBound
import Gpt.RootMarkScaled

/-!
The uniform test size for finite lists of interior observations.
The constant is uniform in the reference intensity and in the tolerance
throughout the open interval (0,1).
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set

variable {W : Widths} {R α : ℝ}

/-- Every inconsistent nonempty finite list has an inconsistent nonempty
sublist with at most k entries. Repeated positions are allowed. -/
def WitnessSize (W : Widths) (α R : ℝ) (k : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ X Y : Fin n → ℝ, (∀ i, X i ∈ Ioo (-R) R) →
    ¬ W.allLong.Records α R X Y →
      ∃ s : Finset (Fin n), s.Nonempty ∧ s.card ≤ k ∧
        ¬ W.allLong.Records α R (fun i : ↥s => X i) (fun i : ↥s => Y i)

/-- The least uniform witness size differs from the rounded span by
at most three below and two above. -/
theorem least_witness_size (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2) (room : 4 < 2*R/W.L) :
    ∃ k : ℕ, IsLeast {j | W.WitnessSize α R j} k ∧
      ⌈2*R/W.L⌉₊ ≤ k+3 ∧ k ≤ ⌈2*R/W.L⌉₊ + 2 := by
  classical
  have hR : 3*W.L ≤ 2*R := by
    linarith [(lt_div_iff₀ W.pos).mp room, W.pos]
  have hu : W.WitnessSize α R (⌈2*R/W.L⌉₊ + 2) := by
    intro n hn X Y hx bad
    let inst : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact obstruction_bound ha hR hs hx bad
  have ex : ∃ k, W.WitnessSize α R k := ⟨_, hu⟩
  have hmin : IsLeast {j | W.WitnessSize α R j} (Nat.find ex) :=
    ⟨Nat.find_spec ex, fun _ hj => Nat.find_min' ex hj⟩
  refine ⟨Nat.find ex, hmin, ?_, Nat.find_min' ex hu⟩
  obtain ⟨n, hn, X, Y, _, hx, bad, proper⟩ := Chain.Scaled.lower lo hi ha hs room
  have hd : 4 < ⌈2*R/W.L⌉₊ := Nat.lt_ceil.mpr (by simpa using room)
  obtain ⟨s, _, hcard, impossible⟩ := Nat.find_spec ex n (by omega) X Y hx bad
  have hfull : n ≤ s.card := le_of_not_gt fun h => impossible (proper s h)
  omega

#print axioms least_witness_size
end Gravity.Windows.Widths

