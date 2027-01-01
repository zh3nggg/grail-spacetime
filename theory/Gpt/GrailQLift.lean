import Gpt.GrailQMinkowski
import Mathlib.Tactic.FinCases

/-! All tensor components and ordinary coordinate derivatives are explicit.
The metric components are constant, so the two null-coordinate derivatives
enter the divergence with sign minus and interchanged indices. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}
variable {S : Tensor} {p : Space} {M D : Profile}

def smooth2 (T : Profile) : Prop := ContDiff ℝ ∞ (fun z : ℝ × ℝ => T z.1 z.2)

def dv (T : Profile) : Profile :=
  fun u v => fderiv ℝ (fun z : ℝ × ℝ => T z.1 z.2) (u,v) (0,1)

set_option maxHeartbeats 550000 in
lemma smooth2.diff (h : smooth2 T) : smooth2 (dv T) := by
  let f := fun z : ℝ × ℝ => T z.1 z.2
  have hf : ContDiff ℝ ∞ f := h
  have hh : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have he : ContDiff ℝ ∞ (fun z : ℝ × ℝ => fderiv ℝ f z (0,1)) :=
    hh.clm_apply contDiff_const
  exact he

lemma smooth2.slice (h : smooth2 T) (u v : ℝ) :
    HasDerivAt (fun s => T u s) (dv T u v) v := by
  have hi : HasDerivAt (fun s => (u,s)) ((0,1):ℝ × ℝ) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id' v)
  exact ((h.differentiable (by simp) (u,v)).hasFDerivAt).comp_hasDerivAt v hi

def Dcoord (S : Tensor) (p : Space) (r i j : Axis) :=
  deriv (fun s => S (Function.update p r s) i j) (p r)

def conserved (S : Tensor) : Prop :=
  ∀ p : Space, ∀ j : Axis,
    -Dcoord S p 1 0 j - Dcoord S p 0 1 j +
      Dcoord S p 2 2 j + Dcoord S p 3 3 j = 0

def traceFree (S : Tensor) : Prop :=
  ∀ p : Space, -S p 0 1 - S p 1 0 + S p 2 2 + S p 3 3 = 0

lemma Smooth.actual (h : Smooth S) (p : Space) (r i j : Axis) :
    HasDerivAt (fun s => S (Function.update p r s) i j) (Dcoord S p r i j) (p r) := by
  have hh : HasDerivAt (fun s => Function.update p r s) (Pi.single r (1:ℝ)) (p r) := by
    rw [hasDerivAt_pi]
    intro k
    by_cases hk : k = r
    · subst k
      simpa using hasDerivAt_id' (p r)
    simpa [Function.update_of_ne,hk] using hasDerivAt_const (p r) (p k)
  exact (((h i j).differentiable (by simp) _).comp (p r) hh.differentiableAt).hasDerivAt

def atUV (T : Profile) (p : Space) := T (p 0) (p 1)

def lift (T M D : Profile) (p : Space) : Axis → Axis → ℝ :=
  ![![atUV T p,0,p 2 * atUV (dv T) p,0],
    ![0,0,0,0],
    ![p 2 * atUV (dv T) p,0,(p 2)^2 * atUV (dv (dv T)) p / 2 +
      atUV M p * ((p 2)^2 + 3*(p 3)^2), -2 * atUV M p * p 2 * p 3],
    ![0,0,-2 * atUV M p * p 2 * p 3,
      atUV M p * (3*(p 2)^2 + (p 3)^2) + (p 2)^2 * atUV D p]]

lemma smooth2.atUV_smooth (h : smooth2 T) : ContDiff ℝ ∞ (atUV T) :=
  h.comp (show ContDiff ℝ ∞ (fun p : Space => (p 0,p 1)) by fun_prop)

lemma lift_smooth (h : smooth2 T) (hm : smooth2 M) (hd : smooth2 D) :
    Smooth (lift T M D) := by
  have ha := h.atUV_smooth
  have hb := h.diff.atUV_smooth
  have hc := h.diff.diff.atUV_smooth
  have he := hm.atUV_smooth
  have hf := hd.atUV_smooth
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lift] <;> fun_prop

lemma lift_symmetric (T M D : Profile) : Symmetric (lift T M D) := by
  intro p i j
  fin_cases i <;> fin_cases j <;> rfl

lemma lift_contract (T M D : Profile) (p X : Space) :
    contract (lift T M D) p X =
      (X 0)^2*atUV T p + 2*X 0*(p 2*X 2)*atUV (dv T) p +
      (p 2*X 2)^2*atUV (dv (dv T)) p/2 +
      atUV M p * (((p 2)^2+(p 3)^2)*((X 2)^2+(X 3)^2) +
        2*(p 3*X 2-p 2*X 3)^2) + (p 2*X 3)^2*atUV D p := by
  simp [contract,Axis,Fin.sum_univ_succ,lift]
  ring

#print axioms Smooth.actual
#print axioms lift_smooth
#print axioms lift_contract

end Flat
end Gravity.QEI
