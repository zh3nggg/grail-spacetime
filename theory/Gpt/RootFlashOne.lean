import Gpt.RootFlashTwo

/-!
For a null probe, the quadratic term disappears. With longitudinal
offset β in (-1,1) we see exactly one front at each threshold. The
constant background is subtracted before integration.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory

def crossing (w β B : ℝ) := (w^2-B)/(2*(w+β))

theorem discriminant {w β B : ℝ} (h : w+β ≠ 0) (t : ℝ) :
    (w-t)^2 - square 1 β B t = 2*(w+β)*(crossing w β B-t) := by
  unfold square crossing
  field_simp
  ring

theorem upper_threshold {w β B : ℝ} (h : 0 < w+β) (hp : β^2 ≤ B) (t : ℝ) :
    count w t (square 1 β B t) = 1 + step (crossing w β B) t := by
  have hw : crossing w β B < w := by
    unfold crossing
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sq_pos_of_pos h])
  unfold count step
  rw [discriminant h.ne']
  have ha : 0 < 2*(w+β) := by positivity
  by_cases ht : t<w
  · rw [ite_eq_left ht]
    have e : 0 < 2*(w+β)*(crossing w β B-t) ↔ t < crossing w β B := by
      constructor
      · intro he
        by_contra! h₀
        exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr h₀))) he
      intro he
      exact mul_pos ha (sub_pos.mpr he)
    simp only [e]
  have hc := hw.trans_le (le_of_not_gt ht)
  simp [ht,not_lt.mpr hc.le,mul_neg_of_pos_of_neg ha (sub_neg.mpr hc)]

theorem lower_threshold {w β B : ℝ} (h : w+β < 0) (hp : β^2 ≤ B) (t : ℝ) :
    count w t (square 1 β B t) = step (crossing w β B) t := by
  have hw : w < crossing w β B := by
    unfold crossing
    have hu : 2*(w+β) < 0 := by linarith
    exact (lt_div_iff_of_neg hu).mpr (by nlinarith [sq_pos_of_ne_zero h.ne])
  unfold count step
  rw [discriminant h.ne]
  have ha : 2*(w+β) < 0 := by linarith
  by_cases ht : t<w
  · have hc := ht.trans hw
    simp [ht,hc,not_lt.mpr (mul_neg_of_neg_of_pos ha (sub_pos.mpr hc)).le]
  rw [ite_eq_right ht]
  by_cases hc : t < crossing w β B
  · simp [hc,mul_neg_of_neg_of_pos ha (sub_pos.mpr hc)]
  have he := mul_nonneg_of_nonpos_of_nonpos ha.le (sub_nonpos.mpr (le_of_not_gt hc))
  simp [hc,not_lt.mpr he]

def exposure (β B : ℝ) := -1+(B-β^2)/(1-β^2)

theorem null_difference {β B : ℝ} (hb : |β| < 1) (hp : β^2 ≤ B) (t : ℝ) :
    signal t (square 1 β B t)+1 =
      step (crossing (-1) β B) t - step (crossing 1 β B) t := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hb
  unfold signal
  rw [upper_threshold (by linarith : 0 < 1+β) hp,
    lower_threshold (by linarith : -1+β < 0) hp]
  ring

theorem null_integral {β B : ℝ} (hb : |β| < 1) (hp : β^2 ≤ B) :
    Integrable (fun t => signal t (square 1 β B t)+1) ∧
      (∫ t, signal t (square 1 β B t)+1) = exposure β B := by
  simp_rw [null_difference hb hp]
  obtain ⟨g,f⟩ := step_difference (crossing (-1) β B) (crossing 1 β B)
  refine ⟨g,?_⟩
  rw [f]
  obtain ⟨hl,hu⟩ := abs_lt.mp hb
  have a : -1+β ≠ 0 := by linarith
  have b : 1+β ≠ 0 := by linarith
  have c : 1-β^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]
  unfold crossing exposure
  field_simp
  ring

#print axioms null_integral
end Gravity.Flash
