import Gpt.GrailQLift

/-! A divergence-free quadratic correction in the transverse variables.
The third free profile affects only the yy entry, independently of y. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}
variable {S : Tensor} {p : Space} {M D : Profile}

lemma lift_uu (T M D : Profile) (p : Space) :
    lift T M D p 0 0 = T (p 0) (p 1) := rfl

lemma dv_zero_col (h : smooth2 T) (M D : Profile) (p : Space) :
    Dcoord (lift T M D) p 1 0 0 = atUV (dv T) p := by
  simp [Dcoord,lift,atUV]
  exact (h.slice _ _).deriv

lemma dv_x_col (h : smooth2 T) (M D : Profile) (p : Space) :
    Dcoord (lift T M D) p 1 0 2 = p 2 * atUV (dv (dv T)) p := by
  simp [Dcoord,lift,atUV]
  exact Or.inl (h.diff.slice _ _).deriv

lemma coeff_xx (x y m b : ℝ) :
    deriv (fun s => s^2*b/2 + m*(s^2+3*y^2)) x = x*b+2*m*x := by
  have hh := (hasDerivAt_id' x).pow 2
  exact (((hh.mul_const b).div_const 2).add
    ((hh.add_const (3*y^2)).const_mul m)).deriv.trans (by ring)

lemma coeff_yy (x y m d : ℝ) :
    deriv (fun s => m*(3*x^2+s^2)+x^2*d) y = 2*m*y := by
  have hh := (hasDerivAt_id' y).pow 2
  exact (((hh.const_add (3*x^2)).const_mul m).add_const (x^2*d)).deriv.trans (by ring)

theorem lift_conserved (h : smooth2 T) (M D : Profile) : conserved (lift T M D) := by
  intro p j
  fin_cases j
  · change -Dcoord (lift T M D) p 1 0 0 - _ + _ + _ = _
    rw [dv_zero_col h]
    simp [Dcoord,lift,atUV]
  · simp [Dcoord,lift]
  · change -Dcoord (lift T M D) p 1 0 2 - _ + _ + _ = _
    rw [dv_x_col h]
    simp [Dcoord,lift,atUV,coeff_xx]
  · simp [Dcoord,lift,atUV,coeff_yy]

def traceLift (T : Profile) : Tensor :=
  lift T 0 (fun u v => -(dv (dv T) u v)/2)

lemma traceLift_properties (h : smooth2 T) :
    Smooth (traceLift T) ∧ Symmetric (traceLift T) ∧ conserved (traceLift T) ∧
      traceFree (traceLift T) ∧ ∀ p : Space, traceLift T p 0 0 = T (p 0) (p 1) := by
  have hh : smooth2 (fun u v => -(dv (dv T) u v)/2) :=
    h.diff.diff.neg.div_const 2
  refine ⟨lift_smooth h contDiff_const hh,lift_symmetric _ _ _,lift_conserved h _ _,?_,
    lift_uu _ _ _⟩
  intro p
  simp [traceLift,lift,atUV]
  ring

#print axioms lift_conserved
#print axioms traceLift_properties

end Flat
end Gravity.QEI
