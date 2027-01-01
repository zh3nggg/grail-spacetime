import Gpt.RootMarkCharge

/-!
Directed cost with a prescribed positive lower slope. The short
saturation faces move inwards. For r ≤ 1 - e, long faces stay fixed.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Marks

variable {W : Widths} {a b t r : ℝ}

theorem adjusted (W : Widths) (hr : 0 < r) (hu : r < 1) : Nonempty (Adjust W r) := by
  let m := max r (1-W.e)
  let a := (1+W.e+m)/2-r
  let b := (1+W.e-m)/2
  have hm : r ≤ m := le_max_left _ _
  have hx : m ≤ 1+W.e := max_le (by linarith [W.lo]) (by linarith [W.lo])
  have ha : 0 < a := by unfold a; linarith [W.lo]
  have hb : 0 ≤ b := by unfold b; linarith
  have he : b ≤ a := by unfold b a; linarith
  let U := { W with e := b/a, lo := div_nonneg hb ha.le, hi := (div_le_one ha).mpr he }
  refine ⟨⟨hr,a,ha,U,rfl,?_,?_⟩⟩
  · change a*(1+b/a)+r = 1+W.e
    rw [mul_add,mul_div_cancel₀ _ ha.ne']
    unfold a b
    ring
  change a*(1-b/a)+r = m
  rw [mul_sub,mul_div_cancel₀ _ ha.ne']
  unfold a b
  ring

def baseRate (W : Widths) (r : ℝ) := max r (1-W.e)

def toll (W : Widths) (r t : ℝ) :=
  if W.L ≤ t then (1+W.e)*t else if t ≤ -W.L then W.baseRate r*t else
  if 0 < t then min ((1+W.e)*W.L-r*(W.L-t))
    ((1+W.e)*t+(1+W.e-W.baseRate r)*W.L)
  else min (r*t) (W.baseRate r*t+(1+W.e-W.baseRate r)*W.L)

theorem Adjust.cost_eq (A : Adjust W r) : A.cost = W.toll r := by
  funext t
  have hi := A.hi
  have lo : A.den*(1-A.inner.e)+r = W.baseRate r := A.lo
  have eL := congrArg (fun z : ℝ => z*W.L) hi
  have fL := congrArg (fun z : ℝ => z*W.L) lo
  have et := congrArg (fun z : ℝ => z*t) hi
  have ft := congrArg (fun z : ℝ => z*t) lo
  unfold cost toll fare
  rw [A.same]
  split_ifs
  · linarith only [et]
  · linarith only [ft]
  · unfold leftPrice
    rw [A.same,mul_min_of_nonneg _ _ A.mul.le,← min_add_add_right]
    congr 1 <;> linarith only [et,eL,fL]
  unfold reversePrice
  rw [A.same,mul_min_of_nonneg _ _ A.mul.le,← min_add_add_right]
  congr 1 <;> linarith only [ft,eL,fL]

theorem toll_charge (W : Widths) (hr : 0 < r) (hu : r < 1) :
    Charge W.allLong.tests (W.toll r) r := by
  obtain ⟨A⟩ := W.adjusted hr hu
  rw [← A.cost_eq]
  exact A.charge

#print axioms toll_charge
end Gravity.Windows.Widths
