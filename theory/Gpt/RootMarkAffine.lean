import Gpt.RootMarkCenter

/-!
Directed extension with an increasing lower slope and flat derivatives
prescribed on intervals. All comparisons are against the same tests.
-/
noncomputable section
namespace Gravity.Windows.Marks
open Set MeasureTheory

variable {ι : Type*} {T : Tests} {D : ℝ → ℝ} {r d : ℝ}

structure Charge (T : Tests) (D : ℝ → ℝ) (r : ℝ) : Prop where
  slope : 0 < r
  fits : Fits T D
  rising : Rising r D
  zero : D 0 = 0

variable {X Y V : ι → ℝ}

theorem Charge.extend [Nonempty ι] (h : Charge T D r)
    (pair : ∀ i j, Y i - Y j ≤ D (X i - X j)) :
    ∃ F, Fits T F ∧ Rising r F ∧ ∀ i, F (X i) = Y i := by
  let F (x : ℝ) := ⨅ j, Y j + D (x-X j)
  have bd (x : ℝ) : BddBelow (Set.range fun j => Y j + D (x-X j)) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨Y i-envelope T (X i-x),?_⟩
    rintro _ ⟨j,rfl⟩
    have hu := h.fits.bound (x-X j) (X i-x)
    rw [show x-X j+(X i-x) = X i-X j by ring] at hu
    linarith [pair i j]
  have ofr (x : ℝ) (j : ι) : F x ≤ Y j + D (x-X j) := ciInf_le (bd x) j
  have rg : Rising r F := by
    intro a b hab
    rw [le_sub_iff_add_le]
    apply le_ciInf
    intro j
    linarith [ofr a j,h.rising (a-X j) (b-X j) (sub_le_sub_right hab _)]
  refine ⟨F,⟨rg.mono h.slope.le,?_⟩,rg,?_⟩
  · intro l c w x
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro j
    have hz := h.fits.2 w (x-X j)
    rw [show x-X j+l = x+l-X j by ring] at hz
    linarith [ofr (x+l) j]
  intro i
  exact le_antisymm (by simpa [h.zero] using ofr (X i) i)
    (le_ciInf fun j => by linarith [pair i j])

theorem Charge.affine [Nonempty ι] (h : Charge T D r) (hd : 0 < d) (hv : ∀ i, 0 ≤ V i)
    (pair : ∀ i j, ∀ s ∈ Icc (-d) d, ∀ t ∈ Icc (-d) d,
      (Y i+V i*s)-(Y j+V j*t) ≤ D ((X i+s)-(X j+t))) : Realizes T X Y := by
  let : Nonempty (Icc (-d) d) := ⟨⟨0,by constructor <;> linarith⟩⟩
  let A (a : ι × Icc (-d) d) := X a.1 + a.2.val
  let B (a : ι × Icc (-d) d) := Y a.1 + V a.1*a.2.val
  obtain ⟨F,p,g,hx⟩ := h.extend (X:=A) (Y:=B) (fun i j =>
    pair i.1 j.1 i.2.val i.2.property j.2.val j.2.property)
  exact Kernel.affine_interpolate hd h.slope p g hv (fun i s hs => hx (i,⟨s,hs⟩))

#print axioms Charge.extend
#print axioms Charge.affine
end Gravity.Windows.Marks
