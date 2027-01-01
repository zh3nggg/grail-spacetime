import Gpt.GrailQKernel
import Gpt.GrailQWidthCore

/-! A bounded replacement for the polynomial transverse correction.
The parameter ξ may be zero (decaying tensor) or one (traceless tensor
on a constant background). -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

def plate (U V J : Space → ℝ) (C ξ : ℝ) (p : Space) : Axis → Axis → ℝ :=
  ![![U p, ξ*C, V p, 0],
    ![ξ*C, 0, 0, 0],
    ![V p, 0, ξ*C + J p, 0],
    ![0, 0, 0, ξ*(C-J p)]]

def face (F : Profile) (B L : ℝ → ℝ) (p : Space) :=
  B (p 0) + (atUV F p - B (p 0))*high (p 2 / L (p 0))

def side (F : Profile) (L : ℝ → ℝ) (p : Space) :=
  L (p 0) * atUV (dv F) p * mid (p 2 / L (p 0))

def pressure (F : Profile) (q L : ℝ → ℝ) (p : Space) :=
  2*q (p 0) + L (p 0)^2 * atUV (dv (dv F)) p * low (p 2 / L (p 0))

def shell (F : Profile) (B q L : ℝ → ℝ) (C ξ : ℝ) :=
  plate (face F B L) (side F L) (pressure F q L) C ξ

lemma shell_uu (F : Profile) (B q L : ℝ → ℝ) (C ξ : ℝ) (p : Space) :
    shell F B q L C ξ p 0 0 = face F B L p := rfl

lemma shell_component (F : Profile) (B q L : ℝ → ℝ) (C ξ : ℝ) :
    component (shell F B q L C ξ) = F := by
  funext u v
  change B u + (F u v - B u)*high (0/L u) = F u v
  rw [zero_div,high_zero,mul_one]
  ring

lemma shell_symmetric (F : Profile) (B q L : ℝ → ℝ) (C ξ : ℝ) :
    Symmetric (shell F B q L C ξ) := by
  intro p i j
  fin_cases i <;> fin_cases j <;> rfl

lemma shell_trace (F : Profile) (B q L : ℝ → ℝ) (C : ℝ) :
    traceFree (shell F B q L C 1) := by
  intro p
  simp [shell,plate]
  ring

lemma shell_contract (F : Profile) (B q L : ℝ → ℝ) (C ξ : ℝ) (p X : Space) :
    contract (shell F B q L C ξ) p X =
      (X 0)^2 * face F B L p + 2 * X 0 * X 2 * side F L p +
      (X 2)^2 * pressure F q L p +
      ξ*(C*(2*X 0*X 1+(X 2)^2)+(C-pressure F q L p)*(X 3)^2) := by
  simp [contract,shell,plate,Axis,Fin.sum_univ_succ]
  ring

lemma shell_smooth (hf : smooth2 F) (hb : ContDiff ℝ ∞ B) (hq : ContDiff ℝ ∞ q)
    (hL : Width F q L) (C ξ : ℝ) : Smooth (shell F B q L C ξ) := by
  have ha := hf.atUV_smooth
  have hd := hf.diff.atUV_smooth
  have he := hf.diff.diff.atUV_smooth
  have h₀ : ContDiff ℝ ∞ (fun p : Space => p 0) := by fun_prop
  have h₁ : ContDiff ℝ ∞ (fun p : Space => p 2/L (p 0)) :=
    (show ContDiff ℝ ∞ (fun p : Space => p 2) by fun_prop).div
      (hL.smooth.comp h₀) (fun p => (hL.pos _).ne')
  have hu : ContDiff ℝ ∞ (face F B L) :=
    (hb.comp h₀).add ((ha.sub (hb.comp h₀)).mul (high_smooth.comp h₁))
  have hv : ContDiff ℝ ∞ (side F L) :=
    ((hL.smooth.comp h₀).mul hd).mul (mid_smooth.comp h₁)
  have hj : ContDiff ℝ ∞ (pressure F q L) :=
    (contDiff_const.mul (hq.comp h₀)).add
      ((((hL.smooth.comp h₀).pow 2).mul he).mul (low_smooth.comp h₁))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shell,plate] <;> fun_prop

#print axioms shell_component
#print axioms shell_trace
#print axioms shell_smooth
#print axioms shell_contract

end Tube
end Gravity.QEI
