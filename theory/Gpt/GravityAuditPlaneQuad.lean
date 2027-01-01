import Gpt.GravityAuditPlaneRiemann

/-!
Covariant curvature evaluated on four vectors in the chart.
The final identity applies in particular to any transverse lift
with arbitrary longitudinal v component.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n}

def wedgeU (x y : Point n) := y u • trans x - x u • trans y

def curvatureForm (G inv : MetricField n) (p x y z t : Point n) :=
  sumN fun a => x a * sumN fun j => y j * sumN fun b => z b *
    sumN fun d => t d * covRiemann G inv p a j b d

def wedgePair (f : Fin n → ℝ) : Axis n → Axis n → ℝ
  | w i,u => f i
  | u,w i => -f i
  | _,_ => 0

theorem wedgePair_eval (x y : Point n) (f : Fin n → ℝ) :
    (sumN fun i => x i * sumN fun j => y j * wedgePair f i j) =
      wedgeU x y ⬝ᵥ f := by
  simp only [sumN,wedgePair,mul_zero,zero_add,add_zero,Finset.sum_const_zero,
    wedgeU,dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,trans]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem last_pair (M : Mat n) (z t : Point n) (a j : Axis n) :
    (sumN fun b => z b * sumN fun d => t d * covPattern M a j b d) =
      wedgePair (M *ᵥ wedgeU z t) a j := by
  cases a <;> cases j <;> simp [sumN,covPattern,wedgePair]
  · rename_i i
    have hh : covPattern M u (w i) = wedgePair (-(M i)) := by
      funext a b
      cases a <;> cases b <;> simp [covPattern,wedgePair]
    have hs := wedgePair_eval z t (-(M i))
    rw [← hh,dotProduct_neg,dotProduct_comm] at hs
    simpa [sumN,covPattern,wedgePair,Matrix.mulVec] using hs
  · rename_i i
    have hh : covPattern M (w i) u = wedgePair (M i) := by
      funext a b
      cases a <;> cases b <;> rfl
    have hs := wedgePair_eval z t (M i)
    rw [← hh,dotProduct_comm] at hs
    simpa [sumN,covPattern,wedgePair,Matrix.mulVec] using hs

theorem curvature_form (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p x y z t : Point n) :
    curvatureForm (g D) (inverse D) p x y z t =
      wedgeU x y ⬝ᵥ (D (p u) *ᵥ wedgeU z t) := by
  simp only [curvatureForm,cov_riemann_profile hd hs,last_pair,wedgePair_eval]

theorem curvature_transverse (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k : Point n) (x y : Fin n → ℝ) (a b : ℝ) :
    curvatureForm (g D) (inverse D) p (co 0 a x) k (co 0 b y) k =
      (k u)^2 * (x ⬝ᵥ (D (p u) *ᵥ y)) := by
  rw [curvature_form hd hs]
  simp only [wedgeU,trans_co,co,zero_smul,sub_zero,mulVec_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

end Gravity.Plane
