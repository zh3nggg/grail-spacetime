import Gpt.RootWindowMatrix
import Gpt.GravityPlaneJacobi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
A full transverse Jacobi frame. Each screen vector gives an actual
four-component Jacobi field by longitudinal zero lift. At every time
the evaluation map is a linear bijection and its derivative is B times
the field. This realizes the optical tensor, including its initial shear.
-/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set Plane
open scoped Matrix.Norms.Operator ContDiff

abbrev Screen := FieldVec 2

def rate (r v : ℝ → ℝ) (i : Fin 2) (t : ℝ) :=
  r t + (if i=0 then (1:ℝ) else -1)*v t

def growth (r v : ℝ → ℝ) (i : Fin 2) (t : ℝ) :=
  Real.exp (primitive (rate r v i) t)

def ray (r v : ℝ → ℝ) (x : Screen) (t : ℝ) : Screen :=
  fun i => growth r v i t * x i

theorem growth_ne (r v : ℝ → ℝ) (i : Fin 2) (t : ℝ) : growth r v i t ≠ 0 :=
  (Real.exp_pos _).ne'

theorem frame_linear (r v : ℝ → ℝ) (t : ℝ) :
    ∃ E : Screen ≃ₗ[ℝ] Screen, ∀ x, E x = ray r v x t := by
  let L : Screen ≃ₗ[ℝ] Screen :=
   { toFun := fun x => ray r v x t
     invFun := fun y i => y i / growth r v i t
     left_inv := fun x => by
       funext i
       exact mul_div_cancel_left₀ (x i) (growth_ne _ _ _ _)
     right_inv := fun y => by
       funext i
       exact mul_div_cancel₀ (y i) (growth_ne _ _ _ _)
     map_add' := fun x y => by
       funext i
       simp only [ray, Pi.add_apply,mul_add]
     map_smul' := fun c x => by
       funext i
       simp only [ray,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
       ring }
  exact ⟨L,fun _ => rfl⟩

theorem beam_action (r v : ℝ → ℝ) (t : ℝ) (x : Screen) (i : Fin 2) :
    (beamForm r v t *ᵥ x) i = rate r v i t * x i := by
  fin_cases i <;> simp [beamForm,pencil,J,Matrix.mulVec,dotProduct,Fin.sum_univ_two,rate,Matrix.one_apply]

variable {R : ℝ} {D B : ℝ → Mat 2} {r v : ℝ → ℝ}

theorem ray_derivative (hr : Continuous r) (hv : Continuous v) (x : Screen) (t : ℝ) :
    HasDerivAt (ray r v x) (beamForm r v t *ᵥ ray r v x t) t := by
  rw [hasDerivAt_pi]
  intro i
  have hc : Continuous (rate r v i) := hr.add (continuous_const.mul hv)
  have he : HasDerivAt (primitive (rate r v i)) (rate r v i t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [beam_action]
  apply (he.exp.mul_const (x i)).congr_deriv
  unfold ray growth
  ring

theorem frame_jacobi (hb : Beam R B D) (hs : ∀ t, (D t).IsSymm) (hd : Differentiable ℝ D)
    {Y : ℝ → Screen} (hy : ∀ t, HasDerivAt Y (B t *ᵥ Y t) t) :
    jacobiOn (g D) (inverse D) (liftField (fun i t => Y t i)) (-R) R := by
  have hz : SegmentSolution (fun _ => 0) (fun _ => 0) (-R) R :=
    ⟨continuousOn_const,fun t _ => ⟨differentiableAt_const _,by simp; exact hasDerivAt_const _ _⟩⟩
  apply (jacobi_iff hd hs).mpr
  refine ⟨hz,hz,?_⟩
  change Parallel.Field D (fun i t => Y t i) (-R) R
  intro i
  have di (s : ℝ) : HasDerivAt (fun t => Y t i) ((B s *ᵥ Y s) i) s :=
    hasDerivAt_pi.mp (hy s) i
  refine ⟨(continuous_iff_continuousAt.mpr fun t => (di t).continuousAt).continuousOn,?_⟩
  intro t ht
  refine ⟨(di t).differentiableAt,?_⟩
  have eq : deriv (fun s => Y s i) = (fun s => (B s *ᵥ Y s) i) :=
    funext fun s => (di s).deriv
  rw [eq]
  have h := product_deriv (hb t (Ioo_subset_Icc_self ht)).2 (hy t)
  rw [Matrix.neg_mulVec,Matrix.add_mulVec,← Matrix.mulVec_mulVec,neg_add,add_comm
    (-(B t *ᵥ B t *ᵥ Y t)),add_assoc,neg_add_cancel,add_zero] at h
  exact hasDerivAt_pi.mp h i

#print axioms frame_linear
#print axioms ray_derivative
#print axioms frame_jacobi
end Gravity.Windows
