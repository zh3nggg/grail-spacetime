import Gpt.GravityPlaneCurvature

/-!
The central null ray, its parallel positive screen, and the tidal
matrix read directly from the covariant curvature components.
The transverse frame fixes the identification at different times.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n}

def along (G inv : MetricField n) (J : RayField n) (i : Axis n) (t : ℝ) :=
  sumN fun j => gamma G inv (axis n t) i u j * J j t

def covD (G inv : MetricField n) (J : RayField n) (i : Axis n) (t : ℝ) :=
  deriv (J i) t + along G inv J i t

def force (G inv : MetricField n) (J : RayField n) (i : Axis n) (t : ℝ) :=
  sumN fun j => riemann G inv (axis n t) i u j u * J j t

def nullAffineAxis (G inv : MetricField n) : Prop :=
  tangent n ≠ 0 ∧ ∀ t : ℝ, pair G (axis n t) (tangent n) (tangent n) = 0 ∧
    ∀ i, HasDerivAt (fun s => axis n s i) (tangent n i) t ∧
      HasDerivAt (fun _ => tangent n i) (-along G inv (fun j _ => tangent n j) i t) t

def screenVector (x : Fin n → ℝ) : Point n := co 0 0 x

def screenTidal (G inv : MetricField n) (t : ℝ) : Mat n :=
  Matrix.of fun i j => covRiemann G inv (axis n t) (w i) u (w j) u

def alongRic (G inv : MetricField n) (t : ℝ) := ricci G inv (axis n t) u u

def genericComponent (G inv : MetricField n) (t : ℝ) (a b e f : Axis n) :=
  let p := axis n t
  let T (i : Axis n) := G p i u
  T a * covRiemann G inv p b u u e * T f -
  T b * covRiemann G inv p a u u e * T f -
  T a * covRiemann G inv p b u u f * T e +
  T b * covRiemann G inv p a u u f * T e

def generic (G inv : MetricField n) : Prop :=
  ∃ t a b e f, genericComponent G inv t a b e f ≠ 0

theorem axis_along_zero (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (J : RayField n) (i : Axis n) (t : ℝ) :
    along (g D) (inverse D) J i t = 0 := by
  simp [along,sumN,gamma_axis hd hs]

theorem axis_covD (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (J : RayField n) (i : Axis n) :
    covD (g D) (inverse D) J i = deriv (J i) := by
  funext t
  simp [covD,axis_along_zero hd hs]

theorem axis_geodesic (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    nullAffineAxis (g D) (inverse D) := by
  refine ⟨tangent_ne_zero n,fun t => ⟨null_tangent D t,fun i => ⟨along_axis t i,?_⟩⟩⟩
  rw [axis_along_zero hd hs,neg_zero]
  exact hasDerivAt_const _ _

theorem axis_pair (D : ℝ → Mat n) (t : ℝ) (x : Point n) :
    pair (g D) (axis n t) (tangent n) x = -x v := by
  simp [pair_formula,profile,trans_axis,tangent,co,trans_co]

theorem quotient_pair (D : ℝ → Mat n) (t : ℝ) {x y : Point n}
    (hx : pair (g D) (axis n t) (tangent n) x = 0)
    (hy : pair (g D) (axis n t) (tangent n) y = 0) :
    pair (g D) (axis n t) x y = trans x ⬝ᵥ trans y := by
  rw [axis_pair,neg_eq_zero] at hx hy
  simp [pair_formula,profile,trans_axis,hx,hy]

theorem quotient_decomposition (D : ℝ → Mat n) (t : ℝ) {x : Point n}
    (hx : pair (g D) (axis n t) (tangent n) x = 0) :
    x = x u • tangent n + screenVector (trans x) := by
  rw [axis_pair,neg_eq_zero] at hx
  ext i
  cases i <;> simp [screenVector,trans,tangent,co,hx]

theorem quotient_kernel (D : ℝ → Mat n) (t : ℝ) {x : Point n}
    (hx : pair (g D) (axis n t) (tangent n) x = 0) :
    trans x = 0 ↔ ∃ c : ℝ, x = c • tangent n := by
  constructor
  · intro h
    refine ⟨x u,?_⟩
    have hh := quotient_decomposition D t hx
    rw [h,show screenVector (0 : Fin n → ℝ) = 0 by ext i; cases i <;> rfl,add_zero] at hh
    exact hh
  · rintro ⟨c,rfl⟩
    ext i
    simp [trans,tangent,co]

theorem screen_pair (D : ℝ → Mat n) (t : ℝ) (x y : Fin n → ℝ) :
    pair (g D) (axis n t) (tangent n) (screenVector x) = 0 ∧
    pair (g D) (axis n t) (screenVector x) (screenVector y) = x ⬝ᵥ y := by
  simp [pair_formula,screenVector,trans_co,co,profile,trans_axis,tangent]

theorem screen_parallel (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (x : Fin n → ℝ) (i : Axis n) (t : ℝ) :
    HasDerivAt (fun _ => screenVector x i)
      (-along (g D) (inverse D) (fun j _ => screenVector x j) i t) t := by
  rw [axis_along_zero hd hs,neg_zero]
  exact hasDerivAt_const _ _

theorem tidal_eq (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    screenTidal (g D) (inverse D) = D := by
  funext t
  ext i j
  simp [screenTidal,covRiemann,sumN,g,ray_curvature hd hs,transverse,ite_mul]

theorem ric_eq (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    alongRic (g D) (inverse D) = ric (screenTidal (g D) (inverse D)) := by
  rw [tidal_eq hd hs]
  exact funext (ray_ricci hd hs)

theorem reversed_curvature (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (t : ℝ) (i j : Axis n) :
    riemann (g D) (inverse D) (axis n t) i u u j = -transverse D t i j := by
  unfold riemann
  rw [dcoord_u_gamma_axis hd hs]
  simp only [sumN,gamma_axis hd hs,mul_zero,sub_zero,add_zero,Finset.sum_const_zero,
    gamma_uu hd hs,dcoord_acceleration,zero_sub]

theorem generic_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    generic (g D) (inverse D) ↔ ∃ t, D t ≠ 0 := by
  constructor
  · rintro ⟨t,a,b,e,f,hh⟩
    refine ⟨t,fun hz => hh ?_⟩
    have he (i j : Axis n) : transverse D t i j = 0 := by
      cases i <;> cases j <;> simp [transverse,hz]
    simp [genericComponent,covRiemann,sumN,reversed_curvature hd hs,he]
  · rintro ⟨t,ht⟩
    by_contra hn
    apply ht
    ext i j
    have he : genericComponent (g D) (inverse D) t v (w i) (w j) v = 0 := by
      by_contra he
      exact hn ⟨t,v,w i,w j,v,he⟩
    simpa [genericComponent,covRiemann,sumN,g,reversed_curvature hd hs,transverse,ite_mul]
      using he

end Gravity.Plane
