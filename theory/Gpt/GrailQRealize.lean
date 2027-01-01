import Gpt.GrailQBalance
import Gpt.GrailQCausal
import Gpt.GrailQUniform
import Gpt.GrailQDecay
import Gpt.GrailQWidth

/-! Two global completions of one axial function, with and without a
constant trace-canceling background. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

structure Completion (F : Profile) (S : Tensor) (d : ℝ) : Prop where
  smooth : Smooth S
  symmetric : Symmetric S
  conserved : Flat.conserved S
  null : NullTests S
  energy : EnergyTests S
  axial : component S = F
  vertical : ∀ p : Space, ∀ i : Axis, S p 1 i = if i = 0 then d else 0
  transverse : Transverse S F
  uniform : Uniform S
  decay : Decays S d
  bounded : Bounded S

theorem Input.complete (h : Input T F q C) (hl : Width F q L) (hx : 0 ≤ ξ)
    (hx' : ξ ≤ 1) :
    Completion F (shell F (roof C) q L (3*C) ξ) (ξ*(3*C)) := by
  have hp := h.budget
  have hc (u : ℝ) : 3*q u ≤ 3*C := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (le_mul_of_one_le_left (h.pos u).le (by simp)).trans (h.bound u)
  obtain ⟨hn,he⟩ := shell_inertial h.smooth hl (roof_smooth C) h.spare h.cover h.margin
    (by positivity : 0 ≤ 3*C) hc hx h.continuous h.test
  have hd := h.decays hl ((abs_of_nonneg hx).trans_le hx')
  exact ⟨shell_smooth h.smooth (roof_smooth C) h.spare hl _ _,
    shell_symmetric _ _ _ _ _ _,shell_conserved h.smooth hl _ _ _,hn,he,
    shell_component _ _ _ _ _ _,shell_v _ _ _ _ _ _,
    shell_transverse _ _ _ _ _ _,h.uniform hl _,hd,hd.bounded⟩

theorem realize (h : Input T F q C) :
    ∃ S₀ S₁ : Tensor, Completion F S₀ 0 ∧ Completion F S₁ (3*C) ∧ traceFree S₁ ∧
      Small S₀ (14*C) ∧ Small S₁ (14*C) := by
  obtain ⟨L,hl⟩ := width_exists h.smooth h.stall h.spare.continuous h.pos
  have h₀ := h.complete hl (le_refl 0) zero_le_one
  have h₁ := h.complete hl zero_le_one (le_refl 1)
  rw [zero_mul] at h₀
  rw [one_mul] at h₁
  have hp := h.budget
  refine ⟨_,_,h₀,h₁,shell_trace _ _ _ _ _,?_,?_⟩
  · apply (h.rate hl (by norm_num : |(0:ℝ)| ≤ 1)).small.mono
    rw [zero_mul,abs_zero]
    linarith
  apply (h.rate hl (by norm_num : |(1:ℝ)| ≤ 1)).small.mono
  rw [one_mul,abs_of_pos (by positivity : 0 < 3*C)]
  linarith

lemma Uniform.axis {S : Tensor} (h : Uniform S) :
    UniformContinuous (fun z : ℝ × ℝ => component S z.1 z.2) := by
  have hh : UniformContinuous (fun z : ℝ × ℝ => Flat.axis z.1 z.2) := by
    apply uniformContinuous_pi.mpr
    intro i
    fin_cases i
    · exact uniformContinuous_fst
    · exact uniformContinuous_snd
    · exact uniformContinuous_const
    · exact uniformContinuous_const
  exact (h 0 0).comp hh

lemma Completion.uniform_axial {S : Tensor} (h : Completion F S C) :
    UniformContinuous (fun z : ℝ × ℝ => F z.1 z.2) :=
  h.axial ▸ h.uniform.axis

#print axioms Input.complete
#print axioms realize
#print axioms Completion.uniform_axial

end Tube
end Gravity.QEI
