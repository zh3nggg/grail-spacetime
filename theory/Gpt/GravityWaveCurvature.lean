import Gpt.GravityWaveMetric

/-!
Coordinate derivatives by one-dimensional slices. R^i{}_{jbd} =
∂b Γ^i_{dj} - ∂d Γ^i_{bj} + Γ^i_{bl} Γ^l_{dj} - Γ^i_{dl} Γ^l_{bj}.
This is the convention in PhyslibAlpha, CoordinateMetric.riemannComp.
-/

noncomputable section
namespace Gravity.Wave
open Axis
open scoped ContDiff

def dcoord (i : Axis) (f : Point → ℝ) (p : Point) :=
  deriv (fun s => f (Function.update p i s)) (p i)

def gamma (G inv : MetricField) (p : Point) (i j l : Axis) :=
  (1/2 : ℝ) * sum4 (fun b => inv p i b *
    (dcoord j (fun z => G z l b) p + dcoord l (fun z => G z j b) p -
      dcoord b (fun z => G z j l) p))

def riemann (G inv : MetricField) (p : Point) (i j b d : Axis) :=
  dcoord b (fun z => gamma G inv z i d j) p -
  dcoord d (fun z => gamma G inv z i b j) p +
  sum4 fun l => gamma G inv p i b l * gamma G inv p l d j -
    gamma G inv p i d l * gamma G inv p l b j

def ricci (G inv : MetricField) (p : Point) (j d : Axis) :=
  sum4 fun i => riemann G inv p i j i d

def covRiemann (G inv : MetricField) (p : Point) (a j b d : Axis) :=
  sum4 fun i => G p a i * riemann G inv p i j b d

def grad (k : ℝ → ℝ) (p : Point) : Axis → ℝ
  | u => deriv k (p u) * (p x ^ 2 + p y ^ 2)
  | v => 0
  | x => k (p u) * (2 * p x)
  | y => k (p u) * (2 * p y)

variable {k : ℝ → ℝ}

theorem dcoord_profile (_hk : Differentiable ℝ k) (p : Point) (i : Axis) :
    dcoord i (profile k) p = grad k p i := by
  cases i <;> simp [dcoord, profile, grad]

theorem metric_partial (hk : Differentiable ℝ k) (p : Point) (i j l : Axis) :
    dcoord i (fun z => g k z j l) p = if j = u ∧ l = u then grad k p i else 0 := by
  cases j <;> cases l <;> simp [g] <;> first | exact dcoord_profile hk p i | simp [dcoord]

theorem metric_partial_axis (hk : Differentiable ℝ k) (t : ℝ) (i j l : Axis) :
    dcoord i (fun z => g k z j l) (axis t) = 0 := by
  rw [metric_partial hk]
  cases i <;> simp [grad, axis, coord]

/-- Every Christoffel component vanishes on the central null ray. -/
theorem gamma_axis (hk : Differentiable ℝ k) (t : ℝ) (i j l : Axis) :
    gamma (g k) (inverse k) (axis t) i j l = 0 := by
  simp [gamma, sum4, metric_partial_axis hk]

def acceleration (k : ℝ → ℝ) (p : Point) : Axis → ℝ
  | u => 0
  | v => -(deriv k (p u) * (p x ^ 2 + p y ^ 2))/2
  | x => -(k (p u) * p x)
  | y => -(k (p u) * p y)

theorem gamma_uu (hk : Differentiable ℝ k) (p : Point) (i : Axis) :
    gamma (g k) (inverse k) p i u u = acceleration k p i := by
  cases i <;> simp [gamma, sum4, metric_partial hk, inverse, grad, acceleration] <;> ring

theorem axis_update (t s : ℝ) : Function.update (axis t) u s = axis s := by
  funext i
  cases i <;> simp [axis, coord]

theorem dcoord_u_gamma_axis (hk : Differentiable ℝ k) (t : ℝ) (i j l : Axis) :
    dcoord u (fun z => gamma (g k) (inverse k) z i j l) (axis t) = 0 := by
  simp [dcoord, axis_update, gamma_axis hk]

def transverse (k : ℝ → ℝ) (t : ℝ) : Axis → Axis → ℝ
  | x,x | y,y => -k t
  | _,_ => 0

theorem dcoord_acceleration (k : ℝ → ℝ) (t : ℝ) (i j : Axis) :
    dcoord j (fun z => acceleration k z i) (axis t) = transverse k t i j := by
  cases i <;> cases j <;> simp [dcoord, acceleration, axis, coord, transverse]


theorem ray_curvature (hk : Differentiable ℝ k) (t : ℝ) (i j : Axis) :
    riemann (g k) (inverse k) (axis t) i u j u = transverse k t i j := by
  unfold riemann
  rw [dcoord_u_gamma_axis hk]
  simp only [sum4, gamma_axis hk, mul_zero, sub_zero, add_zero]
  simp only [gamma_uu hk]
  exact dcoord_acceleration k t i j

theorem ray_ricci (hk : Differentiable ℝ k) (t : ℝ) :
    ricci (g k) (inverse k) (axis t) u u = -2 * k t := by
  simp [ricci, sum4, ray_curvature hk, transverse]
  ring

end Gravity.Wave
