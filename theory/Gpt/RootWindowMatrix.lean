import Gpt.RootWindowRiccati
import Gpt.RootWindowSmooth
import Gpt.GravityPicone
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Prescribed shear in two screen dimensions. The coefficient is trace-free
on the entire real line. The Riccati equation is local to the slab.
-/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set
open scoped Matrix.Norms.Operator ContDiff

def J : Mat 2 := !![1, 0; 0, -1]
theorem J_symm : J.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem J_sq : J*J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J,Matrix.mul_apply,Fin.sum_univ_two]

theorem J_trace : J.trace = 0 := by
  simp [J,Matrix.trace,Fin.sum_univ_two]

def pencil (r v : ℝ) : Mat 2 := r • (1 : Mat 2) + v • J

theorem pencil_symm (r v : ℝ) : (pencil r v).IsSymm := by
  rw [IsSymm,pencil,transpose_add,transpose_smul,transpose_smul,transpose_one,J_symm.eq]

theorem pencil_sq (r v : ℝ) :
    pencil r v * pencil r v = pencil (r^2+v^2) (2*r*v) := by
  simp only [pencil,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,J_sq,
    mul_one,one_mul,smul_add,smul_smul,add_smul,sq]
  rw [mul_comm v r,show 2*r*v = r*v+r*v by ring,add_smul]
  abel

theorem pencil_trace (r v : ℝ) : (pencil r v).trace = 2*r := by
  simp [pencil,trace_add,trace_smul,trace_one,J_trace]
  ring

def shearPower (B : ℝ → Mat 2) (t : ℝ) :=
  (B t * B t).trace - (B t).trace^2 / 2

def beamForm (r v : ℝ → ℝ) (t : ℝ) := pencil (r t) (v t)

theorem power_beam (r v : ℝ → ℝ) (t : ℝ) : shearPower (beamForm r v) t = 2*(v t)^2 := by
  rw [shearPower,beamForm,pencil_sq,pencil_trace,pencil_trace]
  ring

def waveCoefficient (r v : ℝ → ℝ) (t : ℝ) : Mat 2 :=
  (-(deriv v t + 2*r t*v t)) • J

variable {R : ℝ} {r v : ℝ → ℝ}

theorem wave_regular (hr : ContDiff ℝ 2 r) (hv : ContDiff ℝ 3 v) :
    ContDiff ℝ 2 (waveCoefficient r v) := by
  have hd : ContDiff ℝ 2 (deriv v) := by
    rw [show (3 : WithTop ℕ∞) = 2+1 by norm_num] at hv
    exact hv.deriv'
  have hv' : ContDiff ℝ 2 v := hv.of_le (by decide)
  exact (hd.add ((contDiff_const.mul hr).mul hv')).neg.smul contDiff_const

theorem wave_symm (r v : ℝ → ℝ) (t : ℝ) : (waveCoefficient r v t).IsSymm := by
  rw [IsSymm,waveCoefficient,transpose_smul,J_symm.eq]

theorem wave_trace (r v : ℝ → ℝ) (t : ℝ) : (waveCoefficient r v t).trace = 0 := by
  rw [waveCoefficient,trace_smul,J_trace,smul_zero]

theorem wave_beam
    (hr : ∀ t ∈ Icc (-R) R, HasDerivAt r (-(r t ^ 2 + v t ^ 2)) t)
    (hv : Differentiable ℝ v) :
    Beam R (beamForm r v) (waveCoefficient r v) := by
  intro t ht
  refine ⟨pencil_symm _ _,?_⟩
  have h := ((hr t ht).smul_const (1 : Mat 2)).add ((hv t).hasDerivAt.smul_const J)
  have he : -(beamForm r v t * beamForm r v t + waveCoefficient r v t) =
      (-(r t ^ 2+v t ^ 2)) • (1 : Mat 2) + deriv v t • J := by
    rw [beamForm,pencil_sq,pencil,waveCoefficient,add_assoc,← add_smul]
    rw [show 2*r t*v t + -(deriv v t + 2*r t*v t) = -deriv v t by ring]
    simp only [neg_smul]
    rw [neg_add,neg_neg]
  rw [he]
  exact h

#print axioms power_beam
#print axioms wave_beam
#print axioms wave_regular
end Gravity.Windows
