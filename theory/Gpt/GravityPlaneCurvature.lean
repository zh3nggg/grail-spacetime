import Gpt.GravityPlaneMetric

/-!
Derivatives are one-dimensional slices of the actual metric components.
The convention is R^i{}_{jbd} = ∂b Γ^i_{dj} - ∂d Γ^i_{bj} + ...
Along the central line R^i{}_{u j u} is the transverse operator D.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n}

def dcoord (i : Axis n) (f : Point n → ℝ) (p : Point n) :=
  deriv (fun s => f (Function.update p i s)) (p i)

def gamma (G inv : MetricField n) (p : Point n) (i j l : Axis n) :=
  (1/2 : ℝ) * sumN (fun b => inv p i b *
    (dcoord j (fun z => G z l b) p + dcoord l (fun z => G z j b) p -
      dcoord b (fun z => G z j l) p))

def riemann (G inv : MetricField n) (p : Point n) (i j b d : Axis n) :=
  dcoord b (fun z => gamma G inv z i d j) p -
  dcoord d (fun z => gamma G inv z i b j) p +
  sumN fun l => gamma G inv p i b l * gamma G inv p l d j -
    gamma G inv p i d l * gamma G inv p l b j

def ricci (G inv : MetricField n) (p : Point n) (j d : Axis n) :=
  sumN fun i => riemann G inv p i j i d

def covRiemann (G inv : MetricField n) (p : Point n) (a j b d : Axis n) :=
  sumN fun i => G p a i * riemann G inv p i j b d

def grad (D : ℝ → Mat n) (p : Point n) : Axis n → ℝ
  | u => -(trans p ⬝ᵥ (deriv D (p u) *ᵥ trans p))
  | v => 0
  | w i => -2 * (D (p u) *ᵥ trans p) i

theorem trans_update_u (p : Point n) (s : ℝ) :
    trans (Function.update p u s) = trans p := by
  ext i
  simp [trans]

theorem trans_update_v (p : Point n) (s : ℝ) :
    trans (Function.update p v s) = trans p := by
  ext i
  simp [trans]

theorem trans_deriv (p : Point n) (j : Fin n) (s : ℝ) :
    HasDerivAt (fun t => trans (Function.update p (w j) t)) (Pi.single j 1) s := by
  rw [hasDerivAt_pi]
  intro i
  by_cases he : i = j
  · subst i
    simpa [trans] using hasDerivAt_id' s
  · simpa [trans,Function.update_of_ne,he] using hasDerivAt_const s (p (w i))

theorem trans_product_deriv (p : Point n) (j : Fin n) (A : Mat n) :
    HasDerivAt (fun t => A *ᵥ trans (Function.update p (w j) t)) (A.col j) (p (w j)) := by
  simpa only [Matrix.zero_mulVec,zero_add,Matrix.mulVec_single_one] using
    product_deriv (hasDerivAt_const (p (w j)) A) (trans_deriv p j (p (w j)))

theorem trans_quad_deriv (p : Point n) (j : Fin n) (A : Mat n) :
    HasDerivAt (fun t => trans (Function.update p (w j) t) ⬝ᵥ
      (A *ᵥ trans (Function.update p (w j) t)))
      ((A *ᵥ trans p) j + trans p ⬝ᵥ A.col j) (p (w j)) := by
  simpa only [Function.update_eq_self,single_dotProduct,one_mul] using
    dot_deriv (trans_deriv p j (p (w j))) (trans_product_deriv p j A)

theorem dcoord_profile (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i : Axis n) : dcoord i (profile D) p = grad D p i := by
  cases i with
  | u =>
    simp only [dcoord,profile,trans_update_u,Function.update_self,grad]
    exact (quad_deriv (hd (p u)).hasDerivAt (trans p)).neg.deriv
  | v => simp [dcoord,profile,trans_update_v,grad]
  | w i =>
    have he : trans p ⬝ᵥ (D (p u)).col i = (D (p u) *ᵥ trans p) i := by
      change ((trans p) ᵥ* D (p u)) i = _
      rw [← Matrix.mulVec_transpose,(hs _).eq]
    simp only [dcoord,profile,grad,Function.update_of_ne (show (u:Axis n) ≠ w i by simp)]
    exact ((trans_quad_deriv p i (D (p u))).neg.deriv).trans (by rw [he]; ring)

theorem metric_partial (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i j l : Axis n) :
    dcoord i (fun z => g D z j l) p = if j = u ∧ l = u then grad D p i else 0 := by
  cases j <;> cases l <;> simp [g] <;> first | exact dcoord_profile hd hs p i | simp [dcoord]

theorem metric_partial_axis (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (t : ℝ) (i j l : Axis n) :
    dcoord i (fun z => g D z j l) (axis n t) = 0 := by
  rw [metric_partial hd hs]
  cases i <;> simp [grad,trans_axis]

theorem gamma_axis (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (t : ℝ) (i j l : Axis n) :
    gamma (g D) (inverse D) (axis n t) i j l = 0 := by
  simp [gamma,sumN,metric_partial_axis hd hs]

def acceleration (D : ℝ → Mat n) (p : Point n) : Axis n → ℝ
  | u => 0
  | v => (trans p ⬝ᵥ (deriv D (p u) *ᵥ trans p)) / 2
  | w i => (D (p u) *ᵥ trans p) i

theorem gamma_uu (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i : Axis n) :
    gamma (g D) (inverse D) p i u u = acceleration D p i := by
  cases i <;> simp [gamma,sumN,metric_partial hd hs,inverse,grad,acceleration,ite_mul]
  ring

theorem axis_update (n : ℕ) (t s : ℝ) :
    Function.update (axis n t) u s = axis n s := by
  funext i
  cases i <;> simp [axis,co]

theorem dcoord_u_gamma_axis (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (t : ℝ) (i j l : Axis n) :
    dcoord u (fun z => gamma (g D) (inverse D) z i j l) (axis n t) = 0 := by
  simp [dcoord,axis_update,gamma_axis hd hs]

def transverse (D : ℝ → Mat n) (t : ℝ) : Axis n → Axis n → ℝ
  | w i,w j => D t i j
  | _,_ => 0

theorem axis_u (n : ℕ) (t : ℝ) : axis n t u = t := rfl

theorem dcoord_acceleration (D : ℝ → Mat n) (t : ℝ) (i j : Axis n) :
    dcoord j (fun z => acceleration D z i) (axis n t) = transverse D t i j := by
  cases j with
  | u => cases i <;> simp [dcoord,acceleration,transverse,axis_update,trans_axis]
  | v => cases i <;> simp [dcoord,acceleration,transverse,trans_update_v,trans_axis]
  | w j =>
    cases i with
    | u => simp [dcoord,acceleration,transverse]
    | v =>
      have hh := ((trans_quad_deriv (axis n t) j (deriv D t)).div_const 2).deriv
      simpa [dcoord,acceleration,transverse,trans_axis,axis_u] using hh
    | w i =>
      have hh := (hasDerivAt_pi.mp (trans_product_deriv (axis n t) j (D t)) i).deriv
      simpa [dcoord,acceleration,transverse,axis_u] using hh

theorem ray_curvature (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (t : ℝ) (i j : Axis n) :
    riemann (g D) (inverse D) (axis n t) i u j u = transverse D t i j := by
  unfold riemann
  rw [dcoord_u_gamma_axis hd hs]
  simp only [sumN,gamma_axis hd hs,mul_zero,sub_zero,add_zero,Finset.sum_const_zero]
  simp only [gamma_uu hd hs]
  exact dcoord_acceleration D t i j

theorem ray_ricci (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) (t : ℝ) :
    ricci (g D) (inverse D) (axis n t) u u = (D t).trace := by
  simp [ricci,sumN,ray_curvature hd hs,transverse,Matrix.trace]

end Gravity.Plane
