import Gpt.RootFlashMollifier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Directional spatial derivatives, with the time coordinate fixed.
Commutation is derived from Fréchet symmetry on spacetime.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

def grad (a : Space) (P : Event → ℝ) (p : Event) := fderiv ℝ P p (0,a)
def spatial (a b : Space) (P : Event → ℝ) := grad a (grad b P)

variable {P : Event → ℝ} {a b v : Space} {p : Event}

theorem grad_smooth (h : ContDiff ℝ ∞ P) (a : Space) : ContDiff ℝ ∞ (grad a P) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem spatial_smooth (h : ContDiff ℝ ∞ P) (a b : Space) : ContDiff ℝ ∞ (spatial a b P) :=
  grad_smooth (grad_smooth h b) a

theorem spatial_eq (h : ContDiff ℝ ∞ P) (p : Event) (a b : Space) :
    spatial a b P p = fderiv ℝ (fderiv ℝ P) p (0,a) (0,b) := by
  have hd : Differentiable ℝ (fderiv ℝ P) :=
    (h.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  unfold spatial grad
  rw [fderiv_clm_apply (hd p) (differentiableAt_const (0,b))]
  simp

theorem spatial_symm (h : ContDiff ℝ ∞ P) (a b : Space) :
    spatial a b P = spatial b a P := by
  funext p
  rw [spatial_eq h,spatial_eq h]
  exact (h.contDiffAt (x:=p)).isSymmSndFDerivAt (by simp) _ _

theorem line_derivative (hp : ContDiff ℝ ∞ P) (v b a : Space) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => P (line v (b+r • a) t))
      (grad a P (line v (b+s • a) t)) s := by
  let g := fun r : ℝ => line v (b+r • a) t
  have he : g = fun r : ℝ => line v b t + r • ((0,a):Event) := by
    funext r
    simp [g,line,add_right_comm]
  have hg : HasDerivAt g ((0,a):Event) s := by
    rw [he]
    simpa using (((hasDerivAt_id' s).smul_const ((0,a):Event)).const_add (line v b t))
  exact ((hp.differentiable (by simp) (g s)).hasFDerivAt.comp_hasDerivAt s hg)

theorem grad_add_one (P : Event → ℝ) (a : Space) :
    grad a (fun x => P x + 1) = grad a P := by
  funext x
  simp only [grad,fderiv_add_const]

#print axioms spatial_symm
#print axioms line_derivative
end Gravity.Flash
