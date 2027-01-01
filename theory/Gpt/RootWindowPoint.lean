import Gpt.RootWindowSource

/-! The two polarizations of the normalized point-source solution. -/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set Plane MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

def pol (i : Fin 2) := if i=0 then (1:ℝ) else -1

def factor (o : ℝ) (v : ℝ → ℝ) (i : Fin 2) (t : ℝ) :=
  Real.exp (pol i * ∫ s in o..t, v s)

def amplitude (o : ℝ) (y v : ℝ → ℝ) (i : Fin 2) (t : ℝ) :=
  y t * factor o v i t / deriv y o

def velocity (o : ℝ) (y v : ℝ → ℝ) (i : Fin 2) (t : ℝ) :=
  (deriv y t + y t * (pol i * v t)) * factor o v i t / deriv y o

def pointRay (o : ℝ) (y v : ℝ → ℝ) (x : Screen) (t : ℝ) (i : Fin 2) :=
  amplitude o y v i t * x i

theorem pol_sq (i : Fin 2) : pol i^2 = 1 := by
  unfold pol
  split <;> norm_num

theorem wave_action (r v : ℝ → ℝ) (t : ℝ) (x : Screen) (i : Fin 2) :
    (waveCoefficient r v t *ᵥ x) i =
      -((deriv v t + 2*r t*v t) * pol i) * x i := by
  fin_cases i <;> simp [waveCoefficient,J,Matrix.mulVec,dotProduct,Fin.sum_univ_two,pol]

namespace Source
variable {R o t : ℝ} {y v : ℝ → ℝ} (s : Source R o y v)
include s

theorem dfactor (i : Fin 2) (t : ℝ) :
    HasDerivAt (factor o v i) (pol i * v t * factor o v i t) t := by
  have hc := s.regular.continuous
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable o t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact ((hi.const_mul (pol i)).exp).congr_deriv (by unfold factor; ring)

theorem damplitude (i : Fin 2) (t : ℝ) :
    HasDerivAt (amplitude o y v i) (velocity o y v i t) t := by
  have d := (s.scale.differentiable (by decide) t).hasDerivAt
  exact ((d.mul (s.dfactor i t)).div_const _).congr_deriv (by unfold velocity; ring)

theorem dvelocity (i : Fin 2) (ht : t ≤ R) :
    HasDerivAt (velocity o y v i)
      ((deriv v t+2*expansion y t*v t) * pol i * amplitude o y v i t) t := by
  have dy := (s.scale.differentiable (by decide) t).hasDerivAt
  have dv := (s.regular.differentiable (by decide) t).hasDerivAt
  have d := (s.acceleration t).add (dy.mul (dv.const_mul (pol i)))
  exact ((d.mul (s.dfactor i t)).div_const _).congr_deriv (by
    unfold amplitude
    rw [← mul_div_assoc]
    congr 1
    simp only [Pi.add_apply,Pi.mul_apply]
    linear_combination y t * v t^2 * factor o v i t * pol_sq i -
      2 * pol i * factor o v i t * s.exp_product ht)

theorem vertex_data (i : Fin 2) :
    amplitude o y v i o = 0 ∧ velocity o y v i o = 1 := by
  simp [amplitude,velocity,factor,s.zero,s.leaves.ne']

theorem amplification_pos (i : Fin 2) (ht : t ∈ Ioc o R) :
    0 < amplitude o y v i t :=
  div_pos (mul_pos (s.positive t ht) (Real.exp_pos _)) s.leaves

theorem velocity_on (i : Fin 2) (ht : t ∈ Icc (-R) R) :
    velocity o y v i t = rate (expansion y) v i t * amplitude o y v i t := by
  change _ = (expansion y t+pol i*v t) * _
  unfold amplitude velocity
  rw [← mul_div_assoc,← s.exp_rate ht]
  ring

#print axioms dvelocity
#print axioms vertex_data
#print axioms velocity_on
end Source
end Gravity.Windows
