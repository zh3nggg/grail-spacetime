import Gpt.RootWindowPoint

/-! The normalized fields give the full two-dimensional null pencil. -/
noncomputable section
namespace Gravity.Windows.Source
open Parallel Matrix Set Plane MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {R o t : ℝ} {y v : ℝ → ℝ} (s : Source R o y v)
include s

theorem point_linear (ht : t ∈ Ioc o R) :
    ∃ E : Screen ≃ₗ[ℝ] Screen, ∀ x, E x = pointRay o y v x t := by
  let L : Screen ≃ₗ[ℝ] Screen :=
   { toFun := fun x => pointRay o y v x t
     invFun := fun z i => z i / amplitude o y v i t
     left_inv := fun x => by
       funext i
       exact mul_div_cancel_left₀ (x i) (s.amplification_pos i ht).ne'
     right_inv := fun z => by
       funext i
       exact mul_div_cancel₀ (z i) (s.amplification_pos i ht).ne'
     map_add' := fun x z => by
       funext i
       simp only [pointRay, Pi.add_apply,mul_add]
     map_smul' := fun c x => by
       funext i
       simp only [pointRay,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
       ring }
  exact ⟨L,fun _ => rfl⟩

theorem point_initial (x : Screen) :
    pointRay o y v x o = 0 ∧ HasDerivAt (pointRay o y v x) x o := by
  constructor
  · funext i
    exact (congrArg (· * x i) (s.vertex_data i).1).trans (zero_mul _)
  rw [hasDerivAt_pi]
  intro i
  exact ((s.damplitude i o).mul_const (x i)).congr_deriv (by rw [(s.vertex_data i).2,one_mul])

theorem point_current (x : Screen) (ht : t ∈ Icc (-R) R) :
    HasDerivAt (pointRay o y v x) (beamForm (expansion y) v t *ᵥ pointRay o y v x t) t := by
  rw [hasDerivAt_pi]
  intro i
  rw [beam_action]
  exact ((s.damplitude i t).mul_const (x i)).congr_deriv
    (by rw [s.velocity_on i ht,mul_assoc]; rfl)

theorem point_solution (x : Screen) (i : Fin 2) (ht : t ≤ R) :
    HasDerivAt (deriv (fun u => pointRay o y v x u i))
      ((-(waveCoefficient (expansion y) v t *ᵥ pointRay o y v x t)) i) t := by
  have he : deriv (fun u => pointRay o y v x u i) =
      fun u => velocity o y v i u * x i :=
    funext fun u => ((s.damplitude i u).mul_const (x i)).deriv
  rw [he,Pi.neg_apply,wave_action]
  exact ((s.dvelocity i ht).mul_const (x i)).congr_deriv (by unfold pointRay; ring)

theorem cone_jacobi (x : Screen) :
    jacobiOn (g (waveCoefficient (expansion y) v)) (inverse (waveCoefficient (expansion y) v))
      (liftField (fun i t => pointRay o y v x t i)) o R := by
  have hz : SegmentSolution (fun _ => 0) (fun _ => 0) o R :=
    ⟨continuousOn_const,fun t _ => ⟨differentiableAt_const _,by simp; exact hasDerivAt_const _ _⟩⟩
  apply (jacobi_iff (s.vacuum.regular.differentiable (by decide)) s.vacuum.symmetric).mpr
  refine ⟨hz,hz,?_⟩
  change Parallel.Field (waveCoefficient (expansion y) v) (fun i t => pointRay o y v x t i) o R
  intro i
  have hd : Differentiable ℝ (fun t => pointRay o y v x t i) :=
    fun t => ((s.damplitude i t).mul_const (x i)).differentiableAt
  exact ⟨hd.continuous.continuousOn,fun t ht => ⟨hd t,s.point_solution x i ht.2.le⟩⟩

#print axioms point_initial
#print axioms point_current
#print axioms cone_jacobi
#print axioms point_linear
end Gravity.Windows.Source
