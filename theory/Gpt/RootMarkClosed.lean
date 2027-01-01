import Gpt.RootMarkApprox

/-!
The closure of feasible records needs only closed pair constraints.
This includes coincident marks and translation tests with exact prices.
-/
noncomputable section
namespace Gravity.Windows.Marks
open Set MeasureTheory Filter Topology
open scoped ContDiff

def ClosedPairs {ι : Type*} (T : Tests) (X Y : ι → ℝ) :=
  ∀ i j c, Controls T (X i-X j) c → Y i-Y j ≤ c

def Approximable {ι : Type*} (T : Tests) (X Y : ι → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ Z : ι → ℝ, Realizes T X Z ∧ ∀ i, Z i ∈ Icc (Y i-ε) (Y i)

variable {ι : Type*} {T : Tests} {X Y : ι → ℝ}

theorem Approximable.closedPairs (p : Approximable T X Y) : ClosedPairs T X Y := by
  intro i j c hc
  by_contra! h
  obtain ⟨Z,⟨f,g,_,_,hz⟩,hd⟩ :=
    p ((Y i-Y j-c)/2) (by linarith)
  have hh := hc f g (X j)
  rw [show X j + (X i-X j) = X i by ring,hz] at hh
  linarith [(hd i).1,(hd j).2]

theorem ClosedPairs.approximable [Finite ι] [Nonempty ι]
    (p : ClosedPairs T X Y) : Approximable T X Y := by
  intro ε he
  have ev : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i j : ι, Y i-Y j-ε ≤ price T u (X i-X j-u) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : ¬ Controls T (X i-X j) (Y i-Y j-ε) := by
      intro hc
      linarith [p i j _ hc]
    filter_upwards [pair_slack h,eventually_mem_nhdsWithin] with u hu hp
    change 0 < u at hp
    linarith
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < 1 := eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨u,⟨hu,hh⟩,h⟩ := (hp.and ev).exists
  exact Relaxed.approximate (r:=u) (d:=u) ⟨hu,hh.le,hu,h⟩

theorem closure_iff [Finite ι] [Nonempty ι] :
    Approximable T X Y ↔ ClosedPairs T X Y :=
  ⟨Approximable.closedPairs,ClosedPairs.approximable⟩

#print axioms closure_iff
end Gravity.Windows.Marks
