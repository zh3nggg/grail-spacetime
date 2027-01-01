import Gpt.RootWindowOptimal

/-!
The worst relative deviation for every 0 < t < L. One expression
combines the two saturation mechanisms and the two-window estimate.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Parallel Matrix Set Plane MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

def ErrorCap (W : Widths) (α R x t c : ℝ) :=
  ∀ B D, VacuumSlab R B D → W.Admits R (measured α B) →
    |(∫ y in x..x+t, measured α B y)/t-1| ≤ c

def amplification (W : Widths) (t : ℝ) :=
  min (W.e*(t+2*W.L)) (max t ((1+W.e)*W.L-t)) / t

variable {W : Widths} {α R t a b x c : ℝ}

theorem cap_transfer (hα : 0 < α) (scale : 16*α*R^2 ≤ 1) (ht : 0 < t)
    (hs : t < W.L) (hm : W.L+t ∈ W.S) (hr : 2*W.L+t ≤ 2*R)
    (ha : -R ≤ x) (hb : x+t ≤ R) :
    W.ErrorCap α R x t c ↔ W.DeviatesAtMost t c := by
  have eq (z : ℝ) : |z/t-1| ≤ c ↔ (1-c)*t ≤ z ∧ z ≤ (1+c)*t := by
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ ht,div_le_iff₀ ht]
    rw [add_comm c,add_comm (-c),← sub_eq_add_neg]
  unfold ErrorCap DeviatesAtMost
  simp only [eq]
  rw [vacuum_sharp hα scale ht hs hm hr x ha hb,two_windows ht hs hm]

theorem amplification_iff (ht : 0 < t) (hs : t < W.L) (hm : W.L+t ∈ W.S) :
    W.DeviatesAtMost t c ↔ W.amplification t ≤ c := by
  have eq (z : ℝ) : |z/t-1| ≤ c ↔ (1-c)*t ≤ z ∧ z ≤ (1+c)*t := by
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ ht,div_le_iff₀ ht]
    rw [add_comm c,add_comm (-c),← sub_eq_add_neg]
  unfold DeviatesAtMost
  simp only [eq]
  rw [two_windows ht hs hm,amplification,div_le_iff₀ ht,min_le_iff,min_le_iff,
    max_le_iff,le_max_iff]
  constructor
  · rintro ⟨hl,hu⟩
    rcases hl with h|h
    · rcases hu with u|u
      · right; constructor <;> linarith
      · left; linarith
    · left; linarith
  · rintro (h|⟨h,u⟩)
    · exact ⟨Or.inr (by linarith),Or.inr (by linarith)⟩
    · exact ⟨Or.inl (by linarith),Or.inl (by linarith)⟩

theorem vacuum_amplification (hα : 0 < α) (scale : 16*α*R^2 ≤ 1) (ht : 0 < t)
    (hs : t < W.L) (hm : W.L+t ∈ W.S) (hr : 2*W.L+t ≤ 2*R)
    (ha : -R ≤ x) (hb : x+t ≤ R) :
    W.ErrorCap α R x t c ↔ W.amplification t ≤ c := by
  rw [cap_transfer hα scale ht hs hm hr ha hb,amplification_iff ht hs hm]

theorem vacuum_rate (hα : 0 < α) (scale : 16*α*R^2 ≤ 1) (ht : 0 < t)
    (hs : 2*t ≤ W.L) (he : 3*W.e ≤ 1) (hm : W.L+t ∈ W.S)
    (hr : 2*W.L+t ≤ 2*R) (ha : -R ≤ x) (hb : x+t ≤ R) :
    W.ErrorCap α R x t c ↔ W.e*(1+2*W.L/t) ≤ c := by
  rw [cap_transfer hα scale ht (by linarith) hm hr ha hb,error_iff ht hs he hm]

#print axioms cap_transfer
#print axioms amplification_iff
#print axioms vacuum_amplification
#print axioms vacuum_rate
end Gravity.Windows.Widths
