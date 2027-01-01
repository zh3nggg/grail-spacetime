import Gpt.GravityPlaneLift

/-!
Arbitrary paths with nonzero u-speed. The matrix in a parallel
screen is the observed curvature with both velocities contracted.
The mixed curvature term is computed separately, so a change of
basis on the screen cannot conceal a longitudinal term.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {t : ℝ}

def rayTidal (G inv : MetricField n) (P V : ℝ → Point n) (t : ℝ) : Mat n :=
  Matrix.of fun i j => curvatureForm G inv (P t)
    (lift (V t) (Pi.single i 1)) (V t) (lift (V t) (Pi.single j 1)) (V t)

def rayMatrix (D : ℝ → Mat n) (P V : ℝ → Point n) (t : ℝ) : Mat n :=
  (V t u)^2 • D (P t u)

theorem rayTidal_eq (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (P V : ℝ → Point n) :
    rayTidal (g D) (inverse D) P V = rayMatrix D P V := by
  funext t
  ext i j
  simp [rayTidal,rayMatrix,lift_tidal hd hs]

theorem rayMatrix_cont (hd : Continuous D) (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t) :
    Continuous (rayMatrix D P V) := by
  have hp : Continuous (fun t => P t u) :=
    continuous_iff_continuousAt.mpr fun t => (point_rate_iff.mp (hg t).1).1.continuousAt
  have hv : Continuous (fun t => V t u) :=
    continuous_iff_continuousAt.mpr fun t => (point_rate_iff.mp (hg t).2).1.continuousAt
  exact (hv.pow 2).smul (hd.comp hp)

theorem rayMatrix_symm (hs : ∀ t, (D t).IsSymm) (P V : ℝ → Point n) (t : ℝ) :
    (rayMatrix D P V t).IsSymm := by
  unfold Matrix.IsSymm rayMatrix
  rw [Matrix.transpose_smul,(hs _).eq]

theorem rayForce_u (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k a : Point n) : rayForce (g D) (inverse D) p k a u = 0 := by
  simp [rayForce,sumN,riemann_profile hd hs,mixedPattern]

theorem rayForce_trans (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k a : Point n) (ha : a u = 0) :
    trans (rayForce (g D) (inverse D) p k a) = ((k u)^2 • D (p u)) *ᵥ trans a := by
  ext i
  simp [trans,rayForce,sumN,riemann_profile hd hs,mixedPattern,ha,
    Matrix.mulVec,dotProduct,Finset.mul_sum,sq,mul_assoc,mul_comm,mul_left_comm]

theorem rayForce_v (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k a : Point n) (ha : a u = 0) :
    rayForce (g D) (inverse D) p k a v =
      (trans k ⬝ᵥ (D (p u) *ᵥ trans a)) * k u := by
  simp [trans,rayForce,sumN,riemann_profile hd hs,mixedPattern,ha,
    Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem rayForce_lift (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k : Point n) (hc : k u ≠ 0) (x : FieldVec n) :
    rayForce (g D) (inverse D) p k (lift k x) = lift k (((k u)^2 • D (p u)) *ᵥ x) := by
  refine point_decompose (rayForce_u hd hs _ _ _) ?_ (rayForce_trans hd hs _ _ _ rfl)
  rw [rayForce_v hd hs _ _ _ rfl,trans_lift,Matrix.smul_mulVec]
  simp only [lift,co,dotProduct_smul,smul_eq_mul]
  field_simp

theorem rayForce_lift_neg (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k : Point n) (hc : k u ≠ 0) (x : FieldVec n) :
    -rayForce (g D) (inverse D) p k (lift k x) = lift k (-(((k u)^2 • D (p u)) *ᵥ x)) := by
  rw [rayForce_lift hd hs p k hc]
  ext i
  cases i <;> simp [lift,co,dotProduct_neg,neg_div]

theorem rayRic_eq (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) (P V : ℝ → Point n) :
    (fun t => pair (ricci (g D) (inverse D)) (P t) (V t) (V t)) =
      ric (rayTidal (g D) (inverse D) P V) := by
  have he : ricci (g D) (inverse D) = radiation (fun t => (D t).trace) :=
    funext fun p => funext fun i => funext fun j => ricci_profile hd hs p i j
  rw [he,rayTidal_eq hd hs]
  funext t
  rw [radiation_pair,ric,rayMatrix,Matrix.trace_smul,smul_eq_mul]
  ring

end Gravity.Plane
