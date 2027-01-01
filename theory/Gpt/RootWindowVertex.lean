import Gpt.RootWindowRamp

/-!
Extending the Jacobi scale into the past. The ramp is followed backwards
by a flat piece where a positive entering slope forces a common vertex.
-/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set intervalIntegral Filter Topology
open scoped ContDiff

variable {b c t : ℝ} {y w : ℝ → ℝ}

theorem entering_slope (h : c < b) (hw : Continuous w)
    (hp : ∀ t, c < t → 0 < w t)
    (hy : ContDiff ℝ 2 y) (ha : y c = 1) (hb : y b = 1)
    (hz : ∀ t, HasDerivAt (deriv y) (-(w t ^ 2 * y t)) t)
    (hl : ∀ t ∈ Icc c b, 1 ≤ y t) :
    0 < deriv y c := by
  obtain ⟨s,hs,eq⟩ := exists_deriv_eq_slope y h hy.continuous.continuousOn
    (hy.differentiable (by decide)).differentiableOn
  rw [ha,hb,sub_self,zero_div] at eq
  have hc : Continuous (fun t => w t ^ 2 * y t) := (hw.pow 2).mul hy.continuous
  have hn (t : ℝ) (ht : t ∈ Ioc c s) : 0 < w t ^ 2 * y t :=
    mul_pos (pow_pos (hp t ht.1) _) (zero_lt_one.trans_le (hl t ⟨ht.1.le,ht.2.trans hs.2.le⟩))
  have hi := integral_pos hs.1 hc.continuousOn (fun t ht => (hn t ht).le)
    ⟨s,⟨hs.1.le,le_rfl⟩,hn s ⟨hs.1,le_rfl⟩⟩
  have he := integral_eq_sub_of_hasDerivAt (fun t _ => hz t) (hc.neg.intervalIntegrable c s)
  rw [intervalIntegral.integral_neg,eq] at he
  linarith

theorem before_flat (hw : Continuous w) (hf : ∀ x, x ≤ c → w x = 0)
    (hy : ContDiff ℝ 2 y) (ha : y c = 1)
    (hz : ∀ x, HasDerivAt (deriv y) (-(w x ^ 2 * y x)) x)
    (ht : t ≤ c) :
    deriv y t = deriv y c ∧ y t = 1 + (t-c)*deriv y c := by
  have hc : Continuous (fun t => -(w t ^ 2 * y t)) := ((hw.pow 2).mul hy.continuous).neg
  have hd (x : ℝ) (hx : x ≤ c) : deriv y x = deriv y c := by
    have hu := integral_eq_sub_of_hasDerivAt (fun t _ => hz t) (hc.intervalIntegrable x c)
    have he : EqOn (fun t => -(w t ^ 2 * y t)) (fun _ => 0) (uIcc x c) := by
      rw [uIcc_of_le hx]
      intro t ht
      simp [hf t ht.2]
    rw [intervalIntegral.integral_congr he] at hu
    simpa [sub_eq_zero,eq_comm] using hu
  have cy : Continuous (deriv y) :=
    continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have he := integral_eq_sub_of_hasDerivAt
    (fun s _ => (hy.differentiable (by decide) s).hasDerivAt) (cy.intervalIntegrable t c)
  have he' : EqOn (deriv y) (fun _ => deriv y c) (uIcc t c) := by
    rw [uIcc_of_le ht]
    exact fun s hs => hd s hs.2
  rw [intervalIntegral.integral_congr he',intervalIntegral.integral_const,smul_eq_mul,ha] at he
  exact ⟨hd t ht,by linarith⟩

theorem vertex (h : c < b) (hw : Continuous w)
    (hp : ∀ t, c < t → 0 < w t) (hf : ∀ x, x ≤ c → w x = 0)
    (hy : ContDiff ℝ 2 y) (ha : y c = 1) (hb : y b = 1)
    (hz : ∀ t, HasDerivAt (deriv y) (-(w t ^ 2 * y t)) t)
    (hl : ∀ t ∈ Icc c b, 1 ≤ y t) :
    ∃ o < c, y o = 0 ∧ 0 < deriv y o ∧ ∀ t ∈ Ioc o b, 0 < y t := by
  have hs := entering_slope h hw hp hy ha hb hz hl
  let o := c - 1 / deriv y c
  have ho : o < c := sub_lt_self _ (by positivity)
  obtain ⟨hd,he⟩ := before_flat hw hf hy ha hz ho.le
  have hv : y o = 0 := by
    rw [he]
    unfold o
    field_simp
    ring
  refine ⟨o,ho,hv,hd.symm ▸ hs,?_⟩
  intro t ht
  rcases le_total c t with hu|hu
  · exact zero_lt_one.trans_le (hl t ⟨hu,ht.2⟩)
  rw [(before_flat hw hf hy ha hz hu).2]
  linarith [mul_lt_mul_of_pos_right ht.1 hs]

#print axioms entering_slope
#print axioms before_flat
#print axioms vertex
end Gravity.Windows
