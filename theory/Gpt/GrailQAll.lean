import Gpt.GrailQTensor
import Gpt.GrailQInterior

/-!
Sharpness survives the simultaneous imposition of the coordinate
conservation law and both families of inertial inequalities on a
single smooth symmetric tensor. Trace-freeness is a separate statement
with only the fixed null projection tested. No state construction.
-/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}
variable {S : Tensor} {w : ℝ → ℝ}

theorem field_component (a : ℝ) :
    component (field a) = enhanced a := rfl

theorem field_uu (a : ℝ) (p : Space) :
    field a p 0 0 = enhanced a (p 0) (p 1) := rfl

theorem field_conserved (a : ℝ) : conserved (field a) :=
  lift_conserved (enhanced_smooth a) _ _

theorem field_symmetric (a : ℝ) : Symmetric (field a) :=
  lift_symmetric _ _ _

theorem counterexample (hn : ¬ Thin w) :
    ∃ S : Tensor, Smooth S ∧ Symmetric S ∧ conserved S ∧ NullTests S ∧ EnergyTests S ∧
      (∀ p : Space, S p 0 0 = component S (p 0) (p 1)) ∧
      UniformContinuous (fun p => contract S p e) ∧ Regular (component S) ∧
      Controlled w (component S) ∧ nullRead (component S) 0 < 0 ∧
      (∀ v, v ≠ 0 → 0 < nullRead (component S) v) ∧
      ∃ g, Test g ∧ tsupport g ⊆ Ioo (-1) 1 ∧ ∀ R, 4 ≤ R →
        center (component S) R g ≤ nullRead (component S) 0 := by
  obtain ⟨a,ha,ha',hw,_⟩ := critical constant_pos hn constant_pos
  obtain ⟨h₁,h₂⟩ := field_inertial ha ha'
  refine ⟨field a,field_smooth ha,field_symmetric a,field_conserved a,h₁,h₂,
    field_uu a,component_uniform (enhanced_regular ha) (field_uu a),
    enhanced_regular ha,enhanced_controlled hw,enhanced_central ha,
    fun _ => enhanced_neighbors ha,interior,interior_fixture.toTest,
    interior_compact,fun _ => enhanced_windows ha⟩

theorem trace_counterexample (hn : ¬ Thin w) :
    ∃ S : Tensor, Smooth S ∧ Symmetric S ∧ conserved S ∧ traceFree S ∧ FixedTests S ∧
      (∀ p : Space, S p 0 0 = component S (p 0) (p 1)) ∧
      UniformContinuous (fun p => contract S p e) ∧ Regular (component S) ∧
      Controlled w (component S) ∧ nullRead (component S) 0 < 0 := by
  obtain ⟨a,ha,_,hw,hq,hr,he,_⟩ := critical constant_pos hn one_pos
  obtain ⟨hs,hb,hc,ht,hf⟩ := traceLift_properties (T := witness a) (witness_smooth a)
  exact ⟨traceLift (witness a),hs,hb,hc,ht,fixed_of_component hf hq,hf,
    component_uniform hr hf,hr,hw,he⟩

theorem tensor_criterion (w : ℝ → ℝ) :
    (Thin w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S →
      NullTests S → EnergyTests S → UniformContinuous (fun p => contract S p e) →
      Regular (component S) → Controlled w (component S) → 0 ≤ nullRead (component S) 0) ∧
    (Thin w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S →
      traceFree S → FixedTests S → UniformContinuous (fun p => contract S p e) →
      Regular (component S) → Controlled w (component S) → 0 ≤ nullRead (component S) 0) := by
  have he := (classification constant_pos w).2.2.mp
  constructor
  · refine ⟨fun h _ _ _ _ h₁ _ _ hr hw => he h _ hr hw h₁.fixed.timelike,?_⟩
    intro h
    by_contra hn
    obtain ⟨S,hs,hb,hc,h₁,h₂,_,hu,hr,hw,hn',_⟩ := counterexample hn
    exact (not_lt.mpr (h S hs hb hc h₁ h₂ hu hr hw)) hn'
  refine ⟨fun h _ _ _ _ _ hq _ hr hw => he h _ hr hw hq.timelike,?_⟩
  intro h
  by_contra hn
  obtain ⟨S,hs,hb,hc,ht,hq,_,hu,hr,hw,hn'⟩ := trace_counterexample hn
  exact (not_lt.mpr (h S hs hb hc ht hq hu hr hw)) hn'

theorem fixed_weak (h : Refined w) (hs : Smooth S)
    (hw : Controlled w (component S)) (hq : FixedTests S) (hg : Fixture g) :
    Weak (component S) g :=
  h.weak constant_pos hs.continuous_component hw hq.timelike.local_test hg

#print axioms counterexample
#print axioms trace_counterexample
#print axioms tensor_criterion
#print axioms fixed_weak

end Flat
end Gravity.QEI
