import Gpt.RootWindowSharp

/-!
Sharp amplification of a relative error, including the small-window regime.
-/
noncomputable section
namespace Gravity.Windows.Widths
open MeasureTheory Set

variable {W : Widths} {t c : ℝ} {f : ℝ → ℝ}

def DeviatesAtMost (W : Widths) (t c : ℝ) :=
  ∀ f, W.Reads f → ∀ x, |(∫ y in x..x+t,f y)/t-1| ≤ c

theorem upper_price (hs : 2*t ≤ W.L) (he : 3*W.e ≤ 1) :
    W.leftPrice t = (1+W.e)*t+2*W.e*W.L := by
  apply min_eq_right
  have hc : 0 ≤ 1+W.e := by linarith [W.lo]
  linarith [mul_le_mul_of_nonneg_left hs hc,mul_le_mul_of_nonneg_right he W.pos.le]

theorem error_iff (ht : 0 < t) (hs : 2*t ≤ W.L) (he : 3*W.e ≤ 1) (hm : W.L+t ∈ W.S) :
    W.DeviatesAtMost t c ↔ W.e*(1+2*W.L/t) ≤ c := by
  have ht' : t < W.L := by linarith
  have eq : W.e*(1+2*W.L/t) = (W.e*(t+2*W.L))/t := by
    field_simp
  have h : W.DeviatesAtMost t c ↔ ∀ f, W.Reads f → ∀ x,
      (1-c)*t ≤ (∫ y in x..x+t,f y) ∧ (∫ y in x..x+t,f y) ≤ (1+c)*t := by
    refine forall_congr' fun f => forall_congr' fun _ => forall_congr' fun x => ?_
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ ht,div_le_iff₀ ht]
    rw [add_comm c,add_comm (-c),← sub_eq_add_neg]
  rw [h,two_windows ht ht' hm,eq,div_le_iff₀ ht]
  change (_ ∧ W.leftPrice t ≤ _) ↔ _
  rw [upper_price hs he]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    exact ⟨le_max_of_le_right (by linarith),by linarith⟩

theorem strict_counter (ht : 0 < t) (hs : 2*t ≤ W.L) (he : 3*W.e ≤ 1)
    (hm : W.L+t ∈ W.S) (hc : c < W.e*(1+2*W.L/t)) :
    ∃ f, W.Reads f ∧ ∃ x, (1+c)*t < ∫ y in x..x+t,f y := by
  have h₁ : (1+c)*t < W.leftPrice t := by
    rw [upper_price hs he]
    have eq : W.e*(1+2*W.L/t) = (W.e*(t+2*W.L))/t := by field_simp
    rw [eq,lt_div_iff₀ ht] at hc
    linarith
  have h₂ := (forward_iff ht (show t ≤ W.L by linarith) hm).not.mpr h₁.not_ge
  unfold Controls at h₂
  push Not at h₂
  obtain ⟨f,hf,x,hx⟩ := h₂
  exact ⟨f,reads_iff.mpr hf,x,hx⟩

#print axioms error_iff
#print axioms strict_counter
end Gravity.Windows.Widths
