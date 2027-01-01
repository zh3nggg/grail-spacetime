import Gpt.RootMarkAffine
import Gpt.RootMarkPrice

/-!
The directed price is an admissible (possibly discontinuous) primitive.
First remove a small positive slope r, raising the admissible minimum
long-window density when the tolerance is one. Rescaling after this
operation preserves the maximal long-window density.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Marks

variable {W : Widths} {a b t r : ℝ}

theorem fare_fits (W : Widths) : Fits W.allLong.tests W.fare := by
  have bound (x : ℝ) : Controls W.allLong.tests x (W.fare x) :=
    (fare_iff W _ _).mpr le_rfl
  constructor
  · intro a b hab
    rw [← fare_iff]
    intro f g x
    have hu := bound b f g x
    rw [← primitive_diff g.1] at hu ⊢
    linarith [g.fits.1 (show x+a ≤ x+b by linarith)]
  intro h c w t
  rw [← fare_iff]
  intro f g x
  have hu := bound t f g x
  rw [← primitive_diff g.1] at hu ⊢
  rw [← add_assoc]
  linarith [g.fits.2 w (x+t)]

structure Adjust (W : Widths) (r : ℝ) where
  pos : 0 < r
  den : ℝ
  mul : 0 < den
  inner : Widths
  same : inner.L = W.L
  hi : den*(1+inner.e)+r = 1+W.e
  lo : den*(1-inner.e)+r = max r (1-W.e)

namespace Adjust
variable (A : Adjust W r)
def cost (t : ℝ) := A.den*A.inner.fare t + r*t

theorem charge : Charge W.allLong.tests A.cost r := by
  have hg := fare_fits A.inner
  have rise : Rising r A.cost := by
    intro a b hab
    unfold cost
    linarith [mul_le_mul_of_nonneg_left (hg.1 hab) A.mul.le]
  refine ⟨A.pos,⟨rise.mono A.pos.le,?_⟩,rise,by simp [cost]⟩
  rintro h c (⟨hs,rfl⟩|⟨hs,rfl⟩) x
  · have hb := hg.2 (plus (W:=A.inner.allLong) (h:=h)
      (mem_Ici.mpr (by rw [A.same]; exact hs))) x
    change A.inner.fare (x+h) ≤ A.inner.fare x + (1+A.inner.e)*h at hb
    change _ ≤ _ + (1+W.e)*h
    unfold cost
    linarith [mul_le_mul_of_nonneg_left hb A.mul.le,congrArg (fun y : ℝ => y*h) A.hi]
  have hb := hg.2 (minus (W:=A.inner.allLong) (h:=-h)
    (mem_Ici.mpr (by rw [A.same]; exact hs))) x
  rw [neg_neg] at hb
  change A.inner.fare (x+h) ≤ A.inner.fare x + (1-A.inner.e)*h at hb
  change _ ≤ _ + (1-W.e)*h
  have hh : W.L ≤ -h := hs
  have hm := mul_le_mul_of_nonpos_right
    ((le_max_right r (1-W.e)).trans_eq A.lo.symm) (show h ≤ 0 by linarith [W.pos])
  unfold cost
  linarith [mul_le_mul_of_nonneg_left hb A.mul.le]

#print axioms charge
end Adjust
end Gravity.Windows.Widths
