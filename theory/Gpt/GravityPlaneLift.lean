import Gpt.GravityPlaneExtension
import Gpt.GravityPlaneRay

/-!
Parallel screen along every affine geodesic transverse to the
parallel null generator. For null velocity the screen is a
representative of the positive metric quotient k^⊥ / span k.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {t : ℝ}

def lift (k : Point n) (x : FieldVec n) : Point n :=
  co 0 (trans k ⬝ᵥ x / k u) x

theorem trans_lift (k : Point n) (x : FieldVec n) : trans (lift k x) = x := rfl

theorem lift_zero (k : Point n) : lift k 0 = 0 := by
  ext i
  cases i <;> simp [lift,co]

theorem lift_perp (D : ℝ → Mat n) (p k : Point n) (hc : k u ≠ 0) (x : FieldVec n) :
    pair (g D) p k (lift k x) = 0 := by
  simp only [pair_formula,lift,trans_co,co]
  field_simp
  ring

theorem lift_pair (D : ℝ → Mat n) (p k : Point n) (x y : FieldVec n) :
    pair (g D) p (lift k x) (lift k y) = x ⬝ᵥ y := by
  simp [pair_formula,lift,trans_co,co]

def screenProj (k a : Point n) := trans a - (a u / k u) • trans k

theorem screen_cover (D : ℝ → Mat n) (p k a : Point n) (hc : k u ≠ 0)
    (hk : pair (g D) p k k = 0) (ha : pair (g D) p k a = 0) :
    a = (a u / k u) • k + lift k (screenProj k a) := by
  rw [pair_formula] at hk ha
  ext i
  cases i with
  | u => simp [lift,co,hc]
  | v =>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,lift,co,screenProj,
      dotProduct_sub,dotProduct_smul]
    field_simp
    linarith [congrArg (fun x => a u * x) hk,congrArg (fun x => k u * x) ha]
  | w i => simp [lift,co,screenProj,trans]

theorem screen_kernel (D : ℝ → Mat n) (p k a : Point n) (hc : k u ≠ 0)
    (hk : pair (g D) p k k = 0) (ha : pair (g D) p k a = 0) :
    screenProj k a = 0 ↔ ∃ z : ℝ, a = z • k := by
  constructor
  · intro h
    exact ⟨a u / k u,by simpa only [h,lift_zero,add_zero] using screen_cover D p k a hc hk ha⟩
  · rintro ⟨z,rfl⟩
    ext i
    simp [screenProj,trans,hc]

theorem lift_tidal (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k : Point n) (x y : FieldVec n) :
    curvatureForm (g D) (inverse D) p (lift k x) k (lift k y) k =
      x ⬝ᵥ (((k u)^2 • D (p u)) *ᵥ y) := by
  unfold lift
  rw [curvature_transverse hd hs,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem lift_rate (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : GeodesicAt (g D) (inverse D) P V t) (hc : V t u ≠ 0)
    {X : ℝ → FieldVec n} {x : FieldVec n} (hx : HasDerivAt X x t) :
    HasDerivAt (fun s => lift (V s) (X s))
      (lift (V t) x - connection (g D) (inverse D) (P t) (V t) (lift (V t) (X t))) t := by
  obtain ⟨_,hu,_,hy⟩ := (geodesic_iff hd hs).mp hg
  rw [hasDerivAt_pi]
  intro i
  cases i with
  | u =>
    simp only [Pi.sub_apply,connection_u hd hs,lift,co,sub_zero]
    exact hasDerivAt_const _ _
  | v =>
    have hh := (dot_deriv hy hx).div hu hc
    apply hh.congr_deriv
    simp only [Pi.sub_apply,connection_v hd hs,lift,co,trans_co,Matrix.smul_mulVec,
      neg_dotProduct,smul_dotProduct,smul_eq_mul]
    field_simp
    ring
  | w i =>
    simp only [Pi.sub_apply,connection_w hd hs,lift,co,mul_zero,sub_zero]
    exact hasDerivAt_pi.mp hx i

theorem lift_parallel (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : GeodesicAt (g D) (inverse D) P V t) (hc : V t u ≠ 0) (x : FieldVec n) :
    covRate (g D) (inverse D) P V (fun s => lift (V s) x) (fun _ => 0) t := by
  have hh := lift_rate hd hs hg hc (hasDerivAt_const t x)
  rw [lift_zero] at hh
  exact hh

end Gravity.Plane
