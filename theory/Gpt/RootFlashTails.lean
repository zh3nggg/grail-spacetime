import Gpt.RootFlashRaw

/-!
The support on a fixed time slice is a shell of bounded thickness.
The constant-shifted transform on a null line has an explicit cutoff
uniform on bounded sets of intercepts separated from the fronts.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {b v : Space} {t w r κ β B : ℝ}

theorem count_far (hw : |w| ≤ 1) (_hr : 0 ≤ r) (ht : |t|+1 < r) :
    count w t (r^2) = 1 := by
  have ha : |w-t| < r := by
    linarith [abs_sub w t]
  have hs : (w-t)^2 - r^2 < 0 := by
    rw [← sq_abs]
    exact sub_neg.mpr (pow_lt_pow_left₀ ha (abs_nonneg _) (by norm_num))
  unfold count
  by_cases h : t<w <;> simp [h,hs,not_lt.mpr hs.le]

theorem count_near (hw : |w| ≤ 1) (hr : 0 ≤ r) (ht : r+1 < |t|) :
    count w t (r^2) = if t < 0 then 2 else 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hw
  unfold count
  rcases lt_or_ge t 0 with h|h
  · rw [abs_of_neg h] at ht
    have hs : 0 < (w-t)^2-r^2 :=
      sub_pos.mpr (pow_lt_pow_left₀ (by linarith : r < w-t) hr (by norm_num))
    rw [ite_eq_left (by linarith : t<w),ite_eq_left hs,ite_eq_left h]
    norm_num
  rw [abs_of_nonneg h] at ht
  have hs : 0 < (w-t)^2-r^2 := by
    rw [← neg_sq (w-t)]
    exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith : r < -(w-t)) hr (by norm_num))
  rw [ite_eq_right (by linarith : ¬ t<w),ite_eq_right (not_lt.mpr hs.le),ite_eq_right (not_lt.mpr h)]

theorem raw_void (p : Event) (h : ‖p.2‖+1 < |p.1| ∨ |p.1|+1 < ‖p.2‖) :
    raw p = 0 := by
  unfold raw signal
  rcases h with h|h
  · rw [count_near (by norm_num) (norm_nonneg _) h,
      count_near (by norm_num) (norm_nonneg _) h,sub_self]
  rw [count_far (by norm_num) (norm_nonneg _) h,
    count_far (by norm_num) (norm_nonneg _) h,sub_self]

theorem threshold_bound (hw : |w| = 1) (hβ : |β| ≤ κ) (hk : κ < 1) (hB : 0 ≤ B)
    (ht : 1+B < 2*(1-κ)*|t|) : |crossing w β B| < |t| := by
  have hs : 1-κ ≤ |w+β| := by
    linarith [abs_sub (w+β) β,show |w+β-β| = 1 by rw [add_sub_cancel_right,hw]]
  have ha : w^2 = 1 := by rw [← sq_abs,hw,one_pow]
  unfold crossing
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),ha]
  apply (div_lt_iff₀ (by linarith : 0 < 2*|w+β|)).mpr
  have h : |1-B| ≤ 1+B := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg t)]

theorem shifted_void (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| ≤ κ) (hk : κ < 1)
    (ht : 1+‖b‖^2 < 2*(1-κ)*|t|) : shifted (line v b t) = 0 := by
  have hp : ⟪b,v⟫^2 ≤ ‖b‖^2 := by
    rw [← sq_abs]
    have g : |⟪b,v⟫| ≤ ‖b‖ := by simpa only [hv,mul_one] using abs_real_inner_le_norm b v
    exact pow_le_pow_left₀ (abs_nonneg ⟪b,v⟫) g 2
  simp only [shifted,raw,line,square_line,hv,one_pow,null_difference (hb.trans_lt hk) hp]
  have h (w : ℝ) (hw : |w|=1) :
      step (crossing w ⟪b,v⟫ (‖b‖^2)) t = step 0 t := by
    have h₀ := threshold_bound hw hb hk (sq_nonneg _) ht
    unfold step
    rcases lt_or_ge t 0 with h|h
    · rw [abs_of_neg h] at h₀
      rw [ite_eq_left (by linarith [(abs_lt.mp h₀).1] : t < crossing w ⟪b,v⟫ (‖b‖^2)),ite_eq_left h]
    rw [abs_of_nonneg h] at h₀
    rw [ite_eq_right (not_lt.mpr (abs_lt.mp h₀).2.le),ite_eq_right (not_lt.mpr h)]
  rw [h _ (by norm_num),h _ (by norm_num),sub_self]

#print axioms raw_void
#print axioms shifted_void
end Gravity.Flash
