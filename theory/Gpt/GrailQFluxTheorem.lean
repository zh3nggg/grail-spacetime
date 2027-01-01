import Gpt.GrailQFluxBaire
import Gpt.GrailQFluxSource

/-! Local-to-one-vertex formulation. The sign of timelike line
integrals is needed for almost every velocity through the vertex.
The conclusion on the sphere concerns Baire category. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

def NegativeCap (S : Tensor) (o : Pt) : Prop :=
  ∃ A : Set sky, IsOpen A ∧ A.Nonempty ∧ ∀ n ∈ A, ∃ l : ℝ, l < 0 ∧
    Tendsto (fun t => hard S o t n.val) atTop (𝓝 l)

theorem obstruction (h : C1 S) (hc : Conserved S) (ha : AWEC S o)
    (hn : NegativeCap S o) : ¬ Physical S o := by
  intro hm
  obtain ⟨A,hA,hp,hq⟩ := hn
  have hd := (residual h hc ((finite_physical h o).mpr hm) ha).2
  obtain ⟨n,hs,hg⟩ := hd.inter_open_nonempty A hA hp
  obtain ⟨l,hl,ht⟩ := hq n hs
  exact hl.not_ge (good_limit hg ht)

theorem physical_residual (h : C1 S) (hc : Conserved S) (hm : Physical S o) (ha : AWEC S o) :
    IsGδ (good S o) ∧ Dense (good S o) ∧
    ∀ n ∈ good S o, Integrable (fun t => W S o (t,n.val)) →
      0 ≤ ∫ t : ℝ, W S o (t,n.val) := by
  obtain ⟨hg,hd⟩ := residual h hc ((finite_physical h o).mpr hm) ha
  exact ⟨hg,hd,fun _ hn => good_integral hn⟩

theorem growth_residual {β : ℝ} (h : C1 S) (hc : Conserved S) (hg : Growth S o β)
    (hb : β < 2) (ha : AWEC S o) : IsGδ (good S o) ∧ Dense (good S o) :=
  residual h hc (subquadratic h hg hb) ha

theorem physical_timelike_integrable (h : C1 S) (hm : Physical S o) :
    ∀ᵐ v : Vel, a2 v < 1 → Integrable (fun t : ℝ => W S o (t,v)) := by
  have he : Integrable (mask S o) ((volume : Measure ℝ).prod (volume : Measure Vel)) :=
    (finite_physical h o).mpr hm
  filter_upwards [he.prod_left_ae] with v hv hh
  refine hv.mono' (h.one_cont o v).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,mask,Set.indicator_of_mem (show (t,v) ∈ inside from hh)]
  exact W_bound S o hh.le

theorem time_averages (ha : TimeAverage S) (o : Pt) : AWEC S o := by
  filter_upwards with v hv
  exact (ha o (driver v) (driver_future hv).2).2.ge

lemma C1.smooth (h : Smooth S) : C1 S := fun i j => (h i j).of_le (by simp)

theorem full_obstruction (h : Smooth S) (hc : Conserved S)
    (ha : TimeAverage S) (hn : ConeNegative S) : ¬ Physical S 0 := by
  have he : NegativeCap S 0 := by
    let n : Vel := Pi.single 0 1
    have hh : n ∈ sky := by simp [sky,n,a2,Pi.single_apply]
    refine ⟨univ,isOpen_univ,⟨⟨n,hh⟩,mem_univ _⟩,?_⟩
    intro w _
    obtain ⟨hi,hl⟩ := hn (driver w.val) (driver_light w.property)
    exact ⟨_,hl,intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id⟩
  exact obstruction (C1.smooth h) hc (time_averages ha 0) he

#print axioms physical_timelike_integrable
#print axioms obstruction
#print axioms physical_residual
#print axioms growth_residual
#print axioms full_obstruction

end Gravity.QEI.Flux
