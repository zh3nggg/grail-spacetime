import Gpt.RootMarkEnvelope

/-!
For finite records the ambient interior is exactly pairwise strict
feasibility. One may perturb every marked value independently, while
a single smooth positive density realizes all of the resulting data.
-/
noncomputable section
namespace Gravity.Windows.Marks
open Set MeasureTheory Filter Topology
open scoped ContDiff

def OpenPairs {ι : Type*} (T : Tests) (X Y : ι → ℝ) :=
  ∀ i j, i ≠ j → ¬ Controls T (X i-X j) (Y i-Y j)

def Robust {ι : Type*} (T : Tests) (X Y : ι → ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ Z : ι → ℝ, (∀ i, |Z i - Y i| ≤ ε) → Realizes T X Z

variable {ι : Type*} {T : Tests} {X Y : ι → ℝ}

theorem Robust.openPairs (p : Robust T X Y) : OpenPairs T X Y := by
  classical
  obtain ⟨ε,he,h⟩ := p
  intro i j hij hc
  let Z := fun k => Y k + if k=i then ε else 0
  have hd (k : ι) : |Z k - Y k| ≤ ε := by
    by_cases hk : k=i
    · simp [Z,hk,abs_of_pos he]
    simp [Z,hk,he.le]
  obtain ⟨f,g,_,_,hz⟩ := h Z hd
  have hh := hc f g (X j)
  rw [show X j + (X i-X j) = X i by ring,hz] at hh
  simp [Z,hij.symm] at hh
  linarith

theorem pair_slack {a b : ℝ} (h : ¬ Controls T a b) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), b+2*u ≤ price T u (a-u) := by
  rw [sharp_continuous] at h
  push Not at h
  obtain ⟨s,hs,hb⟩ := h
  have hc : Continuous (fun u : ℝ => price T u s - (b+2*u)) := by
    unfold price
    fun_prop
  have hp : 0 < price T 0 s - (b+2*0) := by simpa [price] using sub_pos.mpr hb
  have hh : ∀ᶠ u in 𝓝 (0:ℝ), 0 < price T u s - (b+2*u) :=
    hc.continuousAt.eventually (lt_mem_nhds hp)
  have hi : ∀ᶠ u in 𝓝 (0:ℝ), u < a-s ∧ u < 1 :=
    (show ∀ᶠ u in 𝓝 (0:ℝ), u < a-s from gt_mem_nhds (sub_pos.mpr hs)).and
      (gt_mem_nhds zero_lt_one)
  filter_upwards [(hh.and hi).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin]
    with u hd hu
  exact (sub_pos.mp hd.1).le.trans
    ((price_fits T (show 0 < u from hu).le hd.2.2.le).1 (by linarith [hd.2.1]))

variable [Finite ι] [Nonempty ι]

theorem OpenPairs.robust (p : OpenPairs T X Y) : Robust T X Y := by
  have ev : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i j : ι, i ≠ j →
      Y i-Y j+2*u ≤ price T u (X i-X j-u) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h hij)
    exact (pair_slack (p i j hij)).mono fun _ e _ => e
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < 1 := eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨u,⟨hu,hh⟩,h⟩ := (hp.and ev).exists
  refine ⟨u,hu,fun Z hz => Margin.realize (r:=u) (d:=u) ⟨hu,hh.le,hu,?_⟩⟩
  intro i j hij
  linarith [h i j hij,(abs_le.mp (hz i)).2,(abs_le.mp (hz j)).1]

theorem robust_iff : Robust T X Y ↔ OpenPairs T X Y :=
  ⟨Robust.openPairs, OpenPairs.robust⟩

#print axioms robust_iff
end Gravity.Windows.Marks
