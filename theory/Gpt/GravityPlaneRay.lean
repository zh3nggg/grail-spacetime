import Gpt.GravityPlaneFlow
import Gpt.GravityAuditPlaneQuad

/-!
Arbitrary paths. R(J,V)V has mixed-coordinate components
R^i{}_{jbd} V^j J^b V^d. A separate unknown W records ∇_V J.
The endpoints constrain J, not W. The generic tensor is evaluated
on four arbitrary tangent vectors, with no choice of screen.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ}

def rayForce (G inv : MetricField n) (p k x : Point n) : Point n :=
  fun i => sumN fun j => k j * sumN fun b => x b *
    sumN fun d => k d * riemann G inv p i j b d

def covRate (G inv : MetricField n) (P V J W : ℝ → Point n) (t : ℝ) : Prop :=
  HasDerivAt J (W t - connection G inv (P t) (V t) (J t)) t

def rayJacobi (G inv : MetricField n) (P V J : ℝ → Point n) (a b : ℝ) : Prop :=
  ContinuousOn J (Icc a b) ∧ ∃ W : ℝ → Point n, ∀ t ∈ Ioo a b,
    covRate G inv P V J W t ∧
    HasDerivAt W (-rayForce G inv (P t) (V t) (J t) -
      connection G inv (P t) (V t) (W t)) t

def rayConjugate (G inv : MetricField n) (P V : ℝ → Point n) (a b : ℝ) : Prop :=
  a < b ∧ ∃ J, rayJacobi G inv P V J a b ∧ J a = 0 ∧ J b = 0 ∧
    ∃ t ∈ Icc a b, J t ≠ 0

def genericForm (G inv : MetricField n) (p k x y z r : Point n) : ℝ :=
  let T (a : Point n) := pair G p k a
  T x * curvatureForm G inv p y k k z * T r -
  T y * curvatureForm G inv p x k k z * T r -
  T x * curvatureForm G inv p y k k r * T z +
  T y * curvatureForm G inv p x k k r * T z

def rayGeneric (G inv : MetricField n) (P V : ℝ → Point n) : Prop :=
  ∃ (t : ℝ) (x y z r : Point n), genericForm G inv (P t) (V t) x y z r ≠ 0

def nullRay (G inv : MetricField n) (P V : ℝ → Point n) : Prop :=
  ∀ t, GeodesicAt G inv P V t ∧ V t ≠ 0 ∧ pair G (P t) (V t) (V t) = 0

end Gravity.Plane
