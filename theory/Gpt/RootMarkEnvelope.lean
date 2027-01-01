import Gpt.RootMarkSmooth

/-!
A translated lower envelope of offers. Strict slack on ordered pairs
creates identical left germs at the marks. The infinite version uses
a uniform margin and does not assume a finite or countable index set.
-/
noncomputable section
namespace Gravity.Windows.Marks
open Set MeasureTheory

def price (T : Tests) (r t : ℝ) := (1-r)*envelope T t + r*t

variable {ι : Type*} {T : Tests} {r d : ℝ} {X Y : ι → ℝ}

@[simp] theorem price_zero (T : Tests) (r : ℝ) : price T r 0 = 0 := by simp [price]

theorem price_rising (T : Tests) (hu : r ≤ 1) : Rising r (price T r) := by
  intro a b h
  unfold price
  linarith [mul_le_mul_of_nonneg_left ((envelope_fits T).1 h) (sub_nonneg.mpr hu)]

theorem price_fits (T : Tests) (hr : 0 ≤ r) (hu : r ≤ 1) : Fits T (price T r) := by
  refine ⟨(price_rising T hu).mono hr,?_⟩
  intro h c w x
  unfold price
  linarith [mul_le_mul_of_nonneg_left ((envelope_fits T).2 w x) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (T.baseline w) hr]

structure Margin (T : Tests) (X Y : ι → ℝ) (r d : ℝ) : Prop where
  slope : 0 < r
  cap : r ≤ 1
  width : 0 < d
  slack : ∀ i j, i ≠ j → Y i-Y j ≤ price T r (X i-X j-d)

def lower (T : Tests) (X Y : ι → ℝ) (r x : ℝ) := ⨅ i, Y i + price T r (x-X i)

namespace Margin
variable (h : Margin T X Y r d)
include h

theorem germ_lower (i j : ι) {t : ℝ} (ht : t ∈ Icc 0 d) :
    Y i + price T r (-t) ≤ Y j + price T r (X i-t-X j) := by
  by_cases hij : i = j
  · subst j
    rw [show X i-t-X i = -t by ring]
  have hm := (price_fits T h.slope.le h.cap).1
  have he := hm (show -t ≤ 0 by linarith [ht.1])
  rw [price_zero] at he
  linarith [h.slack i j hij,hm (show X i-X j-d ≤ X i-t-X j by linarith [ht.2])]

variable [Nonempty ι]

theorem bdd (x : ℝ) : BddBelow (Set.range fun i => Y i + price T r (x-X i)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨Y i-envelope T (X i-x),?_⟩
  rintro _ ⟨j,rfl⟩
  have he := h.germ_lower i j (show (0:ℝ) ∈ Icc 0 d from ⟨le_rfl,h.width.le⟩)
  simp only [neg_zero,price_zero,add_zero,sub_zero] at he
  have hu := (price_fits T h.slope.le h.cap).bound (x-X j) (X i-x)
  rw [show x-X j+(X i-x) = X i-X j by ring] at hu
  linarith

theorem offer (x : ℝ) (i : ι) : lower T X Y r x ≤ Y i + price T r (x-X i) :=
  ciInf_le (h.bdd x) i

theorem rising : Rising r (lower T X Y r) := by
  intro a b hab
  rw [le_sub_iff_add_le]
  apply le_ciInf
  intro i
  linarith [h.offer a i,price_rising T h.cap (a-X i) (b-X i) (sub_le_sub_right hab _)]

theorem fits : Fits T (lower T X Y r) := by
  refine ⟨h.rising.mono h.slope.le,?_⟩
  intro l c w x
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro i
  have hz := (price_fits T h.slope.le h.cap).2 w (x-X i)
  rw [show x-X i+l = x+l-X i by ring] at hz
  linarith [h.offer (x+l) i]

theorem left (i : ι) (t : ℝ) (ht : t ∈ Icc 0 d) :
    lower T X Y r (X i-t) = Y i + price T r (-t) := by
  apply le_antisymm
  · simpa only [show X i-t-X i = -t by ring] using h.offer (X i-t) i
  exact le_ciInf (fun j => h.germ_lower i j ht)

theorem realize : Realizes T X Y := by
  apply Kernel.interpolate h.width h.slope h.fits h.rising
  intro i j t ht
  rw [h.left i t ht,h.left j t ht]
  ring

#print axioms fits
#print axioms realize
end Margin
end Gravity.Windows.Marks
