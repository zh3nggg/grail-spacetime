import Gpt.GrailQCriteria
import Gpt.GrailQWeighted

/-! Sharp threshold for the all-scale test on bounded conserved fields.
A fixed arbitrarily small coordinate bound may be imposed first. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}
open Blocks

theorem weighted_criterion {ε : ℝ} (hε : 0 < ε) (w : ℝ → ℝ) :
    (Refined w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S → traceFree S →
      NullTests S → EnergyTests S → Uniform S → Small S ε → Along w S →
      ∀ g, Admissible g → Weak (component S) g) ∧
    (Refined w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S → Decays S 0 →
      NullTests S → EnergyTests S → Uniform S → Small S ε → Along w S →
      ∀ g, Admissible g → Weak (component S) g) := by
  have he {S : Tensor} (ht : Refined w) (hs : Smooth S) (hn : NullTests S)
      (hw : Along w S) (g : ℝ → ℝ) (hg : Admissible g) : Weak (component S) g :=
    fixed_weak ht hs hw.control hn.fixed hg.fixture
  constructor
  · refine ⟨fun h _ hs _ _ _ hn _ _ _ hw => he h hs hn hw,?_⟩
    intro hp
    by_contra hw
    obtain ⟨F,_,S,_,_,_,_,h,ht,_,hs,hc,hg,hb,_⟩ := weighted_pair hε hw
    have hh := hp S h.smooth h.symmetric h.conserved ht h.null h.energy h.uniform hs
      (h.along hc) _ hg
    rw [h.axial] at hh
    exact hb hh
  refine ⟨fun h _ hs _ _ _ hn _ _ _ hw => he h hs hn hw,?_⟩
  intro hp
  by_contra hw
  obtain ⟨F,S,_,_,_,_,h,_,_,hs,_,hc,hg,hb,_⟩ := weighted_pair hε hw
  have hh := hp S h.smooth h.symmetric h.conserved h.decay h.null h.energy h.uniform hs
    (h.along hc) _ hg
  rw [h.axial] at hh
  exact hb hh

theorem monotone_criterion {ε : ℝ} (hε : 0 < ε) (hm : MonotoneOn w (Ioi 0)) :
    Little w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S → traceFree S →
      NullTests S → EnergyTests S → Uniform S → Small S ε → Along w S →
      ∀ g, Admissible g → Weak (component S) g :=
  (show Little w ↔ Refined w from ⟨Little.refined,fun h => h.little_of_mono hm⟩).trans
    (weighted_criterion hε w).1

#print axioms weighted_criterion
#print axioms monotone_criterion

end Tube
end Gravity.QEI
