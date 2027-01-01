import Gpt.GrailQAxis
import Gpt.GrailQMargin

/-! A fixed open-interval test. At a long dilation the added positive
margin contributes at most its whole-ray integral. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}
variable {S : Tensor} {w : ℝ → ℝ}

def interior (x : ℝ) := patch (2*x)

lemma interior_fixture : Fixture interior := by
  have he : interior = dilate (1/2) patch := by
    funext x
    norm_num [interior,dilate]
  refine ⟨he.symm ▸ patch_fixture.toTest.dilate_test (by norm_num : (0:ℝ) < 1/2),?_⟩
  intro x hx
  rw [he]
  exact patch_fixture.support (by norm_num) (by linarith)

lemma interior_compact : tsupport interior ⊆ Ioo (-1) 1 := by
  have he : Function.support interior ⊆ Icc (-(1:ℝ)/2) (1/2) := by
    intro x hx
    by_contra hn
    exact hx (patch_fixture.off _ (by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      by_contra! h
      exact hn (show x ∈ Icc _ _ from
        ⟨by linarith [neg_le_abs x],by linarith [le_abs_self x]⟩)))
  exact (closure_minimal he isClosed_Icc).trans
    (Icc_subset_Ioo (by norm_num) (by norm_num))

lemma interior_dilation (R : ℝ) : dilate R interior = dilate (R/2) patch := by
  funext x
  unfold dilate interior
  congr 1
  ring

lemma enhanced_windows (ha : 0 < a) (hR : 4 ≤ R) :
    center (enhanced a) R interior ≤ nullRead (enhanced a) 0 := by
  have hs : 0 < R/2 := by linarith
  have hg := patch_fixture.toTest.dilate_test hs
  have hi := hg.weighted (show Continuous (fun x => witness a x 0) from
    ProfileContinuous.trace (witness_smooth a).continuous 0)
  have he := hg.weighted (margin_smooth a).continuous
  have hh : (∫ x, margin a x * (dilate (R/2) patch x)^2) ≤ ∫ x, margin a x := by
    refine integral_mono he (margin_int a) ?_
    intro x
    exact mul_le_of_le_one_right (margin_pos ha _).le (pulse_top _)
  rw [center,interior_dilation,enhanced_mass,← margin_mass,
    ← witness_windows a (by linarith : 2 ≤ R/2),center]
  unfold enhanced
  simp only [add_mul]
  rw [integral_add hi he]
  exact add_le_add le_rfl hh

lemma component_uniform {T : Profile} (h : Regular T)
    (he : ∀ p : Space, S p 0 0 = T (p 0) (p 1)) :
    UniformContinuous (fun p => contract S p e) := by
  have hh (i : Axis) : UniformContinuous (fun p : Space => p i) :=
    uniformContinuous_pi.mp (show UniformContinuous (fun p : Space => p) from uniformContinuous_id) i
  have hc : UniformContinuous (fun p : Space => (p 0,p 1)) := (hh 0).prodMk (hh 1)
  simp only [contract_e,he]
  exact h.uniform.comp hc

#print axioms interior_compact
#print axioms enhanced_windows
#print axioms component_uniform

end Flat
end Gravity.QEI
