import Gpt.RootMarkInterior

/-!
Relaxed offers allow an error ε in each marked value. This is necessary
when some tests are exact identities, so the feasible body may have
empty interior in the ambient space of records.
-/
noncomputable section
namespace Gravity.Windows.Marks
open Set MeasureTheory Filter Topology
open scoped ContDiff

variable {ι : Type*} {T : Tests} {r d ε : ℝ} {X Y : ι → ℝ}

structure Relaxed (T : Tests) (X Y : ι → ℝ) (r d ε : ℝ) : Prop where
  slope : 0 < r
  cap : r ≤ 1
  width : 0 < d
  slack : ∀ i j, Y i-Y j-ε ≤ price T r (X i-X j-d)

namespace Relaxed
variable (h : Relaxed T X Y r d ε)
include h

theorem floor (i j : ι) {t : ℝ} (ht : t ∈ Icc 0 d) :
    Y i-ε ≤ Y j + price T r (X i-t-X j) := by
  have hm := (price_fits T h.slope.le h.cap).1
  linarith [h.slack i j,hm (show X i-X j-d ≤ X i-t-X j by linarith [ht.2])]

variable [Nonempty ι]

theorem bdd (x : ℝ) : BddBelow (Set.range fun i => Y i + price T r (x-X i)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨Y i-ε-envelope T (X i-x),?_⟩
  rintro _ ⟨j,rfl⟩
  have he := h.floor i j (show (0:ℝ) ∈ Icc 0 d from ⟨le_rfl,h.width.le⟩)
  rw [sub_zero] at he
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

theorem box (i : ι) (t : ℝ) (ht : t ∈ Icc 0 d) :
    lower T X Y r (X i-t) ∈ Icc (Y i-ε) (Y i) := by
  refine ⟨le_ciInf (fun j => h.floor i j ht),(h.offer _ i).trans ?_⟩
  have hm := (price_fits T h.slope.le h.cap).1
  have hh := hm (show X i-t-X i ≤ 0 by linarith [ht.1])
  rw [price_zero] at hh
  linarith

theorem approximate :
    ∃ Z : ι → ℝ, Realizes T X Z ∧ ∀ i, Z i ∈ Icc (Y i-ε) (Y i) := by
  obtain ⟨K⟩ := kernel_exists h.width
  obtain ⟨g,hg,hp⟩ := K.density h.fits h.rising h.slope
  let F := lower T X Y r
  refine ⟨fun i => K.avg F (X i),⟨_,g,hg,hp,fun i j => ?_⟩,fun i => ?_⟩
  · have hc := (K.regular h.fits.1).differentiable (by simp)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hc t).hasDerivAt)
      (g.1.intervalIntegrable _ _)
  have hc : Monotone (fun _ : ℝ => (0:ℝ)) := monotone_const
  have hu := K.compare (x:=X i) (y:=0) (c:=Y i) h.fits.1 hc
    (fun t ht => by simpa only [zero_add] using (h.box i t ht).2)
  have hl := K.compare (x:=0) (y:=X i) (c:=-(Y i-ε)) hc h.fits.1
    (fun t ht => by linarith [(h.box i t ht).1])
  have eq : K.avg (fun _ => 0) 0 = 0 := by simp [Kernel.avg]
  rw [eq] at hu hl
  change _ ≤ K.avg (lower T X Y r) (X i) ∧ K.avg (lower T X Y r) (X i) ≤ _
  constructor <;> linarith

#print axioms approximate
end Relaxed
end Gravity.Windows.Marks
