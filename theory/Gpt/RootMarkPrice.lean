import Gpt.RootMarkClosed
import Gpt.RootWindowRange

/-!
Directed bounds for the complete collection of long windows.
The sign of the displacement handles both the upper and lower bounds.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory intervalIntegral

variable {W : Widths} {t a c : ℝ}

def fare (W : Widths) (x : ℝ) :=
  if W.L ≤ x then (1+W.e)*x else if x ≤ -W.L then (1-W.e)*x else
  if 0 < x then W.leftPrice x else W.reversePrice x

@[simp] theorem fare_zero (W : Widths) : W.fare 0 = 0 := by
  have hn : ¬ (0:ℝ) ≤ -W.L := by linarith [W.pos]
  simp [fare, not_le.mpr W.pos, hn, reversePrice,
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) W.lo) W.pos.le]

theorem constant_reads (h : |a-1| ≤ W.e) : W.Reads (fun _ => a) := by
  refine ⟨continuous_const,fun _ => by linarith [(abs_le.mp h).1,W.hi],?_⟩
  intro l hl x
  have hp := W.pos.trans_le (W.least hl)
  rw [intervalIntegral.integral_const,smul_eq_mul,show (x+l-x)*a-l = (a-1)*l by ring,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right h hp.le

theorem control_ge (h : Controls W.tests t c) (ha : |a-1| ≤ W.e) : a*t ≤ c := by
  have h₁ := h _ (reads_iff.mp (constant_reads ha)) 0
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
  linarith

theorem fare_iff (W : Widths) (t c : ℝ) :
    Controls W.allLong.tests t c ↔ W.fare t ≤ c := by
  unfold fare
  split_ifs with h k p
  · refine ⟨fun g => control_ge g (by change |1+W.e-1| ≤ W.e; simp [abs_of_nonneg W.lo]),?_⟩
    intro b f hf x
    exact (hf.2.2 (plus (W:=W.allLong) (mem_Ici.mpr h)) x).trans b
  · refine ⟨fun g => control_ge g ?_,?_⟩
    · change |1-W.e-1| ≤ W.e
      rw [show 1-W.e-1 = -W.e by ring, abs_neg,abs_of_nonneg W.lo]
    intro b f hf x
    have hu := minus (W:=W.allLong) (h:=-t) (mem_Ici.mpr (by linarith))
    rw [neg_neg] at hu
    exact (hf.2.2 hu x).trans b
  · exact forward_iff (W:=W.allLong) p (le_of_not_ge h)
      (mem_Ici.mpr (le_add_of_nonneg_right p.le : W.L ≤ W.L+t))
  · have hr := reverse_iff (W:=W.allLong) (t:=-t) (c:=c)
      (show -t < W.L by linarith) (mem_Ici.mpr (by change W.L ≤ W.L + -t; linarith))
    rw [neg_neg] at hr
    exact hr

#print axioms fare_iff
end Gravity.Windows.Widths
