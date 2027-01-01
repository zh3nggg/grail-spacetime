import Gpt.RootMarkCost

/-!
Contacts are detected by the two endpoint slopes. Away from the minimum
observed length, a saturated inequality forces both slopes to take its
coefficient. At the minimum length only their equality will be required.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Filter Topology

abbrev Shift := ℝ × ℝ × ℝ

def move (t : ℝ) (q : Shift) := t+(q.2.1-q.2.2)
def vary (z u v : ℝ) (q : Shift) := z+(u*q.2.1-v*q.2.2)

variable {W : Widths} {v u t z : ℝ}

@[simp] theorem move_zero (t : ℝ) : move t 0 = t := by simp [move]
@[simp] theorem vary_zero (z u v : ℝ) : vary z u v 0 = z := by simp [vary]

@[fun_prop] theorem continuous_move (t : ℝ) : Continuous (move t) := by unfold move; fun_prop
@[fun_prop] theorem continuous_vary (z u v : ℝ) : Continuous (vary z u v) := by unfold vary; fun_prop
@[fun_prop] theorem continuous_baseRate (W : Widths) : Continuous (W.baseRate) := by unfold baseRate; fun_prop

theorem one_sub_error_nonneg (W : Widths) : 0 ≤ 1-W.e := sub_nonneg.mpr W.hi
@[simp] theorem base_zero (W : Widths) : W.baseRate 0 = 1-W.e := max_eq_right (one_sub_error_nonneg W)

theorem around {f g : Shift → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
    ∀ᶠ q in 𝓝 (0:Shift), f q < g q :=
  hf.continuousAt.eventually_lt hg.continuousAt h

def FloatData (W : Widths) (t z u v : ℝ) :=
  ∀ᶠ q in 𝓝 (0:Shift), W.Safe q.1 (move t q) (vary z u v q)

def Slopes (W : Widths) (u : ℝ) := 0 < u ∧ 1-W.e ≤ u ∧ u ≤ 1+W.e

theorem Slopes.holds (h : W.Slopes u) :
    ∀ᶠ q in 𝓝 (0:Shift), W.baseRate q.1 ≤ u := by
  filter_upwards [around (f:=fun q => q.1) (g:=fun _ => u)
    continuous_fst continuous_const h.1] with q hq
  exact max_le hq.le h.2.1

theorem positive_rate (h : 0 < 1-W.e) :
    ∀ᶠ q in 𝓝 (0:Shift), W.baseRate q.1 = 1-W.e := by
  filter_upwards [around (f:=fun q => q.1) (g:=fun _ => 1-W.e)
    continuous_fst continuous_const h] with q hq
  exact max_eq_right hq.le

theorem FloatData.same (h : W.Slopes u) : W.FloatData 0 0 u u := by
  filter_upwards [h.holds] with q hq
  have he : vary 0 u u q = u * move 0 q := by unfold vary move; ring
  rw [he]
  exact safe_slope hq h.2.2 _

theorem FloatData.flip (h : W.FloatData t z u v) : W.FloatData (-t) (-z) v u := by
  let flip : Shift → Shift := fun q => (q.1,q.2.2,q.2.1)
  have hc : Continuous flip := by unfold flip;fun_prop
  have ht : Tendsto flip (𝓝 0) (𝓝 0) := by
    have he : flip 0 = 0 := rfl
    simpa only [he] using (hc.tendsto 0)
  filter_upwards [ht.eventually h] with q hq
  rw [show move (-t) q = -move t (flip q) by unfold move flip;ring,
    show vary (-z) v u q = -vary z u v (flip q) by unfold vary flip;ring]
  exact hq.negate

theorem slope_move (q : Shift) (u t z : ℝ) :
    vary z u u q = z + u*(move t q - t) := by unfold vary move;ring

#print axioms FloatData.same
#print axioms FloatData.flip
end Gravity.Windows.Widths
