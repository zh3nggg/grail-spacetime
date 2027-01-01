import Gpt.GrailQPair

/-!
Sharp corollaries stated without the construction. All coordinate
components can be required to be uniformly continuous on the whole
of Minkowski space and bounded by an arbitrarily small number.
-/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}
open Beam Matrix Gravity.Parallel
open scoped Matrix.Norms.Operator

variable {n : ℕ} {α ε : ℝ} {S : Tensor}

theorem anec_criterion (hε : 0 < ε) (w : ℝ → ℝ) :
    (Thin w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S → traceFree S →
      NullTests S → EnergyTests S → Uniform S → Small S ε → Along w S →
      Regular (component S) → 0 ≤ nullRead (component S) 0) ∧
    (Thin w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S → Decays S 0 →
      NullTests S → EnergyTests S → Uniform S → Small S ε → Along w S →
      Regular (component S) → 0 ≤ nullRead (component S) 0) := by
  have he {S : Tensor} (ht : Thin w) (hn : NullTests S) (hw : Along w S)
      (hr : Regular (component S)) : 0 ≤ nullRead (component S) 0 :=
    ht.anec constant_pos hr.smooth.continuous hw.control hn.fixed.timelike.local_test
      (hr.finite 0)
  constructor
  · refine ⟨fun h _ _ _ _ _ hn _ _ _ hw => he h hn hw,?_⟩
    intro hp
    by_contra hw
    obtain ⟨F,_,_,S,_,_,_,_,h,ht,_,hs,_,ha,hr,_,_,_,_,_,hb,_⟩ :=
      bounded_pair (by decide : 0 < 2) one_pos constant_pos hε hw
    have hh := hp S h.smooth h.symmetric h.conserved ht h.null h.energy h.uniform hs ha
    rw [h.axial] at hh
    exact hb.not_ge (hh hr)
  refine ⟨fun h _ _ _ _ _ hn _ _ _ hw => he h hn hw,?_⟩
  intro hp
  by_contra hw
  obtain ⟨F,_,S,_,_,_,_,h,_,_,hs,_,ha,_,hr,_,_,_,_,_,hb,_⟩ :=
    bounded_pair (by decide : 0 < 2) one_pos constant_pos hε hw
  have hh := hp S h.smooth h.symmetric h.conserved h.decay h.null h.energy h.uniform hs ha
  rw [h.axial] at hh
  exact hb.not_ge (hh hr)

theorem focusing_criterion (hn : 0 < n) (hα : 0 < α) (hε : 0 < ε) (w : ℝ → ℝ) :
    (Thin w ↔ ∀ (S : Tensor) (D : ℝ → Mat n), Smooth S → Symmetric S → conserved S →
      traceFree S → NullTests S → EnergyTests S → Uniform S → Small S ε → Along w S →
      Regular (component S) → Gravity.Plane.Observed D →
      ric D = (fun u => α*component S u 0) → ∀ t, D t = 0) ∧
    (Thin w ↔ ∀ (S : Tensor) (D : ℝ → Mat n), Smooth S → Symmetric S → conserved S →
      Decays S 0 → NullTests S → EnergyTests S → Uniform S → Small S ε → Along w S →
      Regular (component S) → Gravity.Plane.Observed D →
      ric D = (fun u => α*component S u 0) → ∀ t, D t = 0) := by
  have he {S : Tensor} {D : ℝ → Mat n} (ht : Thin w) (hs : Smooth S)
      (hu : NullTests S) (hw : Along w S) (ho : Gravity.Plane.Observed D)
      (hr : ric D = fun u => α*component S u 0) : ∀ t, D t = 0 :=
    no_pair hn hα ho.smooth.continuous ho.symm ho.no_pair hr
      (ht.often constant_pos hs.continuous_component hw.control
        hu.fixed.timelike.local_test patch_fixture)
  constructor
  · refine ⟨fun h _ _ hs _ _ _ hu _ _ _ hw _ => he h hs hu hw,?_⟩
    intro hp
    by_contra hw
    obtain ⟨F,D,_,S,_,_,_,_,h,ht,_,hs,_,ha,hr,_,_,ho,heq,hb,_⟩ :=
      bounded_pair hn hα constant_pos hε hw
    have hh := hp S D h.smooth h.symmetric h.conserved ht h.null h.energy h.uniform hs ha
    rw [h.axial] at hh
    exact hb (hh hr ho heq 0)
  refine ⟨fun h _ _ hs _ _ _ hu _ _ _ hw _ => he h hs hu hw,?_⟩
  intro hp
  by_contra hw
  obtain ⟨F,D,S,_,_,_,_,h,_,_,hs,_,ha,_,hr,_,_,ho,heq,hb,_⟩ :=
    bounded_pair hn hα constant_pos hε hw
  have hh := hp S D h.smooth h.symmetric h.conserved h.decay h.null h.energy h.uniform hs ha
  rw [h.axial] at hh
  exact hb (hh hr ho heq 0)

#print axioms anec_criterion
#print axioms focusing_criterion

end Tube
end Gravity.QEI
