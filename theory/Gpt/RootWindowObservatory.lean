import Gpt.RootWindowCone
import Gpt.RootWindowRealize

/-!
The source is a single point on the axis. The first transverse covariant
derivatives at the source label the fields. Their evaluation is bijective
at every positive time up to the end of the observation interval.
-/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set Plane MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

structure PointSlab (R : ℝ) (B D : ℝ → Mat 2) : Prop extends VacuumSlab R B D where
  vertex : ∃ o < -R, ∃ Y : Screen → ℝ → Screen,
    (∀ t ∈ Ioc o R, ∃ E : Screen ≃ₗ[ℝ] Screen, ∀ x, E x = Y x t) ∧
    ∀ x, Y x o = 0 ∧ HasDerivAt (Y x) x o ∧
      jacobiOn (g D) (inverse D) (liftField (fun i t => Y x t i)) o R ∧
      (∀ j, covD (g D) (inverse D) (liftField (fun i t => Y x t i)) j o =
        liftField (fun i _ => x i) j o) ∧
      ∀ t ∈ Icc (-R) R, HasDerivAt (Y x) (B t *ᵥ Y x t) t

variable {α R o : ℝ} {D B : ℝ → Mat 2} {y v f : ℝ → ℝ}

theorem Source.point (s : Source R o y v) :
    PointSlab R (beamForm (expansion y) v) (waveCoefficient (expansion y) v) := by
  refine ⟨s.vacuum,o,s.prior,pointRay o y v,fun _ ht => s.point_linear ht,fun x =>
    ⟨(s.point_initial x).1,(s.point_initial x).2,s.cone_jacobi x,?_,
    fun _ ht => s.point_current x ht⟩⟩
  intro j
  rw [axis_covD (s.vacuum.regular.differentiable (by decide)) s.vacuum.symmetric]
  cases j with
  | u => simp [liftField]
  | v => simp [liftField]
  | w i => exact (hasDerivAt_pi.mp (s.point_initial x).2 i).deriv

theorem point_realize (ha : 0 < α) (hR : 0 < R) (hf : ContDiff ℝ 3 f) (hp : ∀ t, 0 < f t)
    (small : R*α*(∫ s in (-R)..R, f s) < 4) :
    ∃ B D, PointSlab R B D ∧ EqOn (measured α B) f (Icc (-R) R) := by
  let q : ℝ → ℝ := fun t => α/2 * f t
  let v : ℝ → ℝ := fun t => Real.sqrt (q t)
  have hq : ContDiff ℝ 3 q := contDiff_const.mul hf
  have pq (t : ℝ) : 0 < q t := mul_pos (half_pos ha) (hp t)
  have hv : ContDiff ℝ 3 v := hq.sqrt (fun t => (pq t).ne')
  have sqv : (fun t => v t^2) = q := funext fun t => Real.sq_sqrt (pq t).le
  have hs : (2*R)*(∫ t in (-R)..R, v t^2) < 4 := by
    rw [sqv]
    unfold q
    rw [intervalIntegral.integral_const_mul]
    linarith
  obtain ⟨o,y,w,s,e⟩ := source_exists hR hv (fun t => Real.sqrt_pos.mpr (pq t)) hs
  refine ⟨_,_,s.point,fun t ht => ?_⟩
  rw [measured,power_beam,e t ht.1,show v t ^ 2 = q t from congrFun sqv t]
  unfold q
  field_simp

#print axioms Source.point
#print axioms point_realize
end Gravity.Windows
