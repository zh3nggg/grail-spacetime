import Gpt.GrailQShell

/-! The ordinary coordinate derivatives are computed along each
direction. Since there are no u derivatives of the variable entries
in the divergence, the width may vary without extra terms. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

lemma face_deriv (hf : smooth2 F) (u v b z : ℝ) :
    deriv (fun s => b+(F u s-b)*high z) v = dv F u v * high z := by
  exact ((((hf.slice u v).sub_const b).mul_const (high z)).const_add b).deriv

lemma side_deriv (hf : smooth2 F) (u v b z : ℝ) :
    deriv (fun s => b * dv F u s * mid z) v = b * dv (dv F) u v * mid z :=
  (((hf.diff.slice u v).const_mul b).mul_const (mid z)).deriv

lemma mid_scaled (hr : 0 < r) (d x : ℝ) :
    deriv (fun s => r*d*mid (s/r)) x = d*high (x/r) := by
  have he := ((mid_derivative (x/r)).comp x ((hasDerivAt_id' x).div_const r)).const_mul (r*d)
  exact he.deriv.trans (by field_simp)

lemma low_scaled (hr : 0 < r) (q d x : ℝ) :
    deriv (fun s => 2*q+r^2*d*low (s/r)) x = r*d*mid (x/r) := by
  have he := (((low_derivative (x/r)).comp x ((hasDerivAt_id' x).div_const r)).const_mul
      (r^2*d)).const_add (2*q)
  exact he.deriv.trans (by field_simp)

lemma shell_v (F : Profile) (B q L : ℝ → ℝ) (C ξ : ℝ) (p : Space) (i : Axis) :
    shell F B q L C ξ p 1 i = if i = 0 then ξ*C else 0 := by
  fin_cases i <;> simp [shell,plate]

lemma shell_ux (hf : smooth2 F) (B q L : ℝ → ℝ) (C ξ : ℝ) (p : Space) :
    Dcoord (shell F B q L C ξ) p 1 0 2 = L (p 0) * dv (dv F) (p 0) (p 1) *
      mid (p 2/L (p 0)) := by
  simpa [Dcoord,shell,plate,side,atUV] using
    side_deriv hf (p 0) (p 1) (L (p 0)) (p 2/L (p 0))

theorem shell_conserved (hf : smooth2 F) (hL : Width F q L)
    (B : ℝ → ℝ) (C ξ : ℝ) : conserved (shell F B q L C ξ) := by
  intro p j
  fin_cases j
  · simp [Dcoord,shell,plate,face,side,atUV,face_deriv hf,mid_scaled (hL.pos _)]
  · simp [Dcoord,shell,plate]
  · change -Dcoord (shell F B q L C ξ) p 1 0 2 - _ + _ + _ = _
    rw [shell_ux hf]
    simp [Dcoord,shell,plate,pressure,atUV,low_scaled (hL.pos _)]
  · simp [Dcoord,shell,plate,pressure,atUV]

#print axioms shell_v
#print axioms shell_conserved

end Tube
end Gravity.QEI
