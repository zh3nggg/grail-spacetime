import Gpt.RootMarkToll

/-!
Directed cost in terms of the two slopes and the contact constraint at
the observed length. A single affine slope between them works on every
increment, positive or negative.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Marks

variable {W : Widths} {v r t z : ℝ}

def Safe (W : Widths) (r t z : ℝ) :=
  z ≤ W.toll r t ∧ -z ≤ W.toll r (-t)

theorem Safe.negate (h : W.Safe r t z) : W.Safe r (-t) (-z) :=
  ⟨h.2,by simpa only [neg_neg] using h.1⟩

theorem safe_short (ht : 0 < t) (hl : t < W.L)
    (floor : r*t ≤ z) (cap : z ≤ (1+W.e)*W.L-r*(W.L-t))
    (lower : W.baseRate r*t-(1+W.e-W.baseRate r)*W.L ≤ z)
    (upper : z ≤ (1+W.e)*t+(1+W.e-W.baseRate r)*W.L) :
    W.Safe r t z := by
  have hn : ¬ t ≤ -W.L := by linarith
  have hu : ¬ W.L ≤ -t := by linarith
  have hb : ¬ -t ≤ -W.L := by linarith
  simp only [Safe,toll,ite_eq_right (not_le.mpr hl),ite_eq_right hn,ite_eq_left ht,
    ite_eq_right hu,ite_eq_right hb,ite_eq_right (show ¬ 0 < -t by linarith),le_min_iff]
  exact ⟨⟨cap,upper⟩,⟨by linarith,by linarith⟩⟩

theorem safe_long (hl : W.L ≤ t)
    (lower : W.baseRate r*t ≤ z) (upper : z ≤ (1+W.e)*t) :
    W.Safe r t z := by
  have hu : ¬ W.L ≤ -t := by linarith [W.pos]
  simp only [Safe,toll,ite_eq_left hl,ite_eq_right hu,ite_eq_left (neg_le_neg hl)]
  exact ⟨upper,by linarith⟩

theorem safe_slope (hv : W.baseRate r ≤ v) (hp : v ≤ 1+W.e) (t : ℝ) :
    W.Safe r t (v*t) := by
  have h₀ : W.Safe r 0 0 := by
    have hh := mul_nonneg (sub_nonneg.mpr (hv.trans hp)) W.pos.le
    have hn : ¬ (0:ℝ) ≤ -W.L := by linarith [W.pos]
    simp [Safe,toll,not_le.mpr W.pos,hn,hh]
  have pos (s : ℝ) (hs : 0 < s) : W.Safe r s (v*s) := by
    have hl := mul_le_mul_of_nonneg_right hv hs.le
    have hu := mul_le_mul_of_nonneg_right hp hs.le
    by_cases h : W.L ≤ s
    · exact safe_long h hl hu
    have hx : r ≤ W.baseRate r := le_max_left _ _
    have hb := mul_nonneg (sub_nonneg.mpr (hv.trans hp)) W.pos.le
    refine safe_short hs (lt_of_not_ge h)
      (mul_le_mul_of_nonneg_right (hx.trans hv) hs.le) ?_ (by linarith) (by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr ((hx.trans hv).trans hp))
      (sub_nonneg.mpr (le_of_not_ge h))]
  rcases lt_trichotomy 0 t with h|h|h
  · exact pos _ h
  · simpa only [← h,mul_zero] using h₀
  simpa only [neg_neg,mul_neg] using (pos (-t) (neg_pos.mpr h)).negate

#print axioms safe_slope
end Gravity.Windows.Widths
