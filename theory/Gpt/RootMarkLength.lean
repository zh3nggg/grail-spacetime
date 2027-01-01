import Gpt.RootMarkJet

/-!
At a saturated gap of length exactly L, translating both endpoints is
reversible. Changing the length is a one-sided test. Equal endpoint
slopes in the allowed range suffice on this face.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Filter Topology
variable {W : Widths} {v u t z r : ℝ}

theorem safe_band (ht : 0 < t) (h : W.baseRate r*t ≤ z) (k : z ≤ (1+W.e)*t) :
    W.Safe r t z := by
  by_cases hl : W.L ≤ t
  · exact safe_long hl h k
  have hp := le_of_mul_le_mul_right (h.trans k) ht
  have hr : r ≤ W.baseRate r := le_max_left _ _
  have hx := mul_nonneg (sub_nonneg.mpr hp) W.pos.le
  refine safe_short ht (lt_of_not_ge hl)
    ((mul_le_mul_of_nonneg_right hr ht.le).trans h) ?_ (by linarith) (by linarith)
  linarith [mul_nonneg (sub_nonneg.mpr (hr.trans hp)) (sub_nonneg.mpr (le_of_not_ge hl))]

theorem safe_bend (ht : 0 < t) (h : W.baseRate r*W.L ≤ z) (k : z ≤ (1+W.e)*W.L)
    (hu : W.baseRate r ≤ u) (hv : u ≤ 1+W.e)
    (floor : r*t ≤ z + u*(t-W.L)) : W.Safe r t (z + u*(t-W.L)) := by
  by_cases hl : W.L ≤ t
  · apply safe_long hl
    · linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hl)]
    linarith [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hl)]
  have he := sub_nonneg.mpr (le_of_not_ge hl)
  have hr : r ≤ W.baseRate r := le_max_left _ _
  have ha := mul_nonneg (sub_nonneg.mpr (hu.trans hv)) ht.le
  refine safe_short ht (lt_of_not_ge hl) floor ?_ ?_ ?_
  · linarith [mul_le_mul_of_nonneg_right (hr.trans hu) he]
  · linarith [mul_le_mul_of_nonneg_right hv he]
  linarith [mul_le_mul_of_nonneg_right hu he]

theorem float_at_length (h : W.Slopes u) (hz : 0 < z)
    (lo : (1-W.e)*W.L ≤ z) (hi : z ≤ (1+W.e)*W.L) :
    W.FloatData W.L z u u := by
  have a := around (f:=fun q => q.1*W.L) (g:=fun _ => z)
    (by fun_prop) continuous_const (by simpa using hz)
  have b := around (f:=fun q => q.1*move W.L q) (g:=vary z u u)
    (by fun_prop) (by fun_prop) (by simpa using hz)
  have p := around (f:=fun _ => 0) (g:=move W.L) continuous_const
    (by fun_prop) (by simpa using W.pos)
  filter_upwards [h.holds,a,b,p] with q hu ha hb hp
  rw [slope_move q u W.L z] at hb ⊢
  apply safe_bend hp _ hi hu h.2.2 hb.le
  unfold baseRate
  rcases le_total q.1 (1-W.e) with he|he
  · rwa [max_eq_right he]
  rw [max_eq_left he]
  exact ha.le

#print axioms float_at_length
end Gravity.Windows.Widths
