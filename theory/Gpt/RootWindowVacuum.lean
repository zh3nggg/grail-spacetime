import Gpt.RootWindowFrame
import Gpt.GravityAuditPlaneRegular
import Gpt.GravityPlaneExtension

/-!
The geometric class for the two-length theorem. The metric, connection
and Jacobi equations use all four coordinates. Only the optical frame
and absence of conjugate points on the distinguished ray are local.
-/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set Plane
open scoped Matrix.Norms.Operator ContDiff

structure VacuumSlab (R : ℝ) (B D : ℝ → Mat 2) : Prop where
  regular : ContDiff ℝ 2 D
  symmetric : ∀ t, (D t).IsSymm
  metric : ∀ i j, ContDiff ℝ 2 (fun p => g D p i j) ∧
    ContDiff ℝ 2 (fun p => inverse D p i j)
  reciprocal : ∀ p i j, (∑ l, g D p i l * inverse D p l j) = if i = j then 1 else 0
  lorentz : ∀ p a b, pair (g D) p (frame D p a) (frame D p b) =
    -(a Axis.u * b Axis.u) + a Axis.v * b Axis.v + trans a ⬝ᵥ trans b
  partials : AllPartials (g D) (inverse D)
  vacuum : ∀ p i j, einstein (g D) (inverse D) p i j = 0
  complete : ∀ (s : ℝ) (p ξ : Point 2), ∃ P V : ℝ → Point 2, P s = p ∧ V s = ξ ∧
    ∀ t, GeodesicAt (g D) (inverse D) P V t
  axisNull : nullAffineAxis (g D) (inverse D)
  curvature : screenTidal (g D) (inverse D) = D
  beam : Beam R B (screenTidal (g D) (inverse D))
  noPair : ∀ a b, -R ≤ a → b ≤ R → ¬ axisConjugate (g D) (inverse D) a b
  bundle : ∃ Y : Screen → ℝ → Screen,
    (∀ t ∈ Icc (-R) R, ∃ E : Screen ≃ₗ[ℝ] Screen, ∀ x, E x = Y x t) ∧
    ∀ x, jacobiOn (g D) (inverse D) (liftField (fun i t => Y x t i)) (-R) R ∧
      ∀ t ∈ Icc (-R) R, HasDerivAt (Y x) (B t *ᵥ Y x t) t

variable {R : ℝ} {D B : ℝ → Mat 2} {r v : ℝ → ℝ}

theorem VacuumSlab.nonneg (s : VacuumSlab R B D) {t : ℝ} (ht : t ∈ Icc (-R) R) :
    0 ≤ shearPower B t := by
  have h := trace_bound (s.beam t ht).1
  norm_num at h
  unfold shearPower
  linarith

theorem VacuumSlab.power_cont (s : VacuumSlab R B D) :
    ContinuousOn (shearPower B) (Icc (-R) R) := by
  intro t ht
  have d := (s.beam t ht).2
  exact ((trace_deriv (d.fun_mul d)).sub
    (((trace_deriv d).pow 2).div_const 2)).continuousAt.continuousWithinAt

theorem vacuum_pencil (hr : ContDiff ℝ 2 r) (hv : ContDiff ℝ 3 v)
    (ode : ∀ t ∈ Icc (-R) R, HasDerivAt r (-(r t ^ 2 + v t ^ 2)) t) :
    VacuumSlab R (beamForm r v) (waveCoefficient r v) := by
  have hd := wave_regular hr hv
  have he := hd.differentiable (by decide)
  have hs := wave_symm r v
  obtain ⟨hp,hq⟩ := (vacuum_regular_iff hd hs Set.univ).mpr (fun t _ => wave_trace r v t)
  have hb := wave_beam ode (hv.differentiable (by decide))
  refine ⟨hd,hs,fun i j => ⟨metric_C hd i j,inverse_C hd i j⟩,
    inverse_check _,signature _,hp,fun p => hq p trivial,full_geodesic (hd.of_le (by decide)) hs,
    axis_geodesic he hs,tidal_eq he hs,?_,?_,?_⟩
  · rw [tidal_eq he hs]
    exact hb
  · exact fun _ _ ha hb' hc => hb.excludes hd.continuous ha hb'
      ((axis_conjugate_iff he hs).mp hc)
  refine ⟨ray r v,fun t _ => frame_linear r v t,fun x => ?_⟩
  have hy := ray_derivative hr.continuous hv.continuous x
  exact ⟨frame_jacobi hb hs he hy,fun t _ => hy t⟩

#print axioms VacuumSlab.nonneg
#print axioms VacuumSlab.power_cont
#print axioms vacuum_pencil
end Gravity.Windows
