import Gpt.GravityAuditPlaneQuad
import Gpt.GravityPlaneFlow

/-!
The parallel null generator ∂v. A null vector with zero u-component
is exactly a multiple of this direction. We keep the zero multiple
for the affine initial value problem.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n}

theorem generator_null_iff (D : ℝ → Mat n) (p k : Point n) :
    k u = 0 ∧ pair (g D) p k k = 0 ↔ ∃ c : ℝ, k = c • generator n := by
  constructor
  · rintro ⟨hu,hk⟩
    have hz : trans k = 0 := dotProduct_self_eq_zero.mp (by simpa [pair_formula,hu] using hk)
    refine ⟨k v,?_⟩
    ext i
    cases i with
    | u => simp [hu,generator,co]
    | v => simp [generator,co]
    | w i => simpa [trans,generator,co] using congrFun hz i
  · rintro ⟨c,rfl⟩
    have ht : trans (c • generator n) = 0 := by ext i; simp [trans,generator,co]
    have hu : (c • generator n) u = 0 := by simp [generator,co]
    exact ⟨hu, by simp [pair_formula,hu,ht]⟩

theorem generator_connection (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p a : Point n) (c : ℝ) :
    connection (g D) (inverse D) p (c • generator n) a = 0 ∧
    connection (g D) (inverse D) p a (c • generator n) = 0 := by
  have ht : trans (c • generator n) = 0 := by ext i; simp [trans,generator,co]
  have hu : (c • generator n) u = 0 := by simp [generator,co]
  constructor <;> ext i <;> cases i <;>
    simp [connection_u hd hs,connection_v hd hs,connection_w hd hs,hu,ht]

theorem generator_riemann (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i j k : Axis n) :
    riemann (g D) (inverse D) p i v j k = 0 ∧
    riemann (g D) (inverse D) p i j v k = 0 ∧
    riemann (g D) (inverse D) p i j k v = 0 := by
  cases i <;> cases j <;> cases k <;> simp [riemann_profile hd hs,mixedPattern]

theorem generator_form (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p x y : Point n) (c : ℝ) :
    curvatureForm (g D) (inverse D) p x (c • generator n) y (c • generator n) = 0 := by
  have ht : trans (c • generator n) = 0 := by ext i; simp [trans,generator,co]
  have hu : (c • generator n) u = 0 := by simp [generator,co]
  simp [curvature_form hd hs,wedgeU,hu,ht]

theorem generator_ricci (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (c : ℝ) :
    pair (ricci (g D) (inverse D)) p (c • generator n) (c • generator n) = 0 := by
  have he : ricci (g D) (inverse D) = radiation (fun t => (D t).trace) :=
    funext fun p => funext fun i => funext fun j => ricci_profile hd hs p i j
  simp [he,radiation_pair,generator,co]

def generatorLine (s : ℝ) (p : Point n) (c t : ℝ) := p + (t-s) • (c • generator n)

theorem generator_line_initial (s : ℝ) (p : Point n) (c : ℝ) :
    generatorLine s p c s = p := by simp [generatorLine]

theorem generator_geodesic (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (s : ℝ) (p : Point n) (c t : ℝ) :
    GeodesicAt (g D) (inverse D) (generatorLine s p c) (fun _ => c • generator n) t := by
  constructor
  · simpa only [one_smul] using!
      ((((hasDerivAt_id' t).sub_const s).smul_const (c • generator n)).const_add p)
  · rw [(generator_connection hd hs _ _ _).1,neg_zero]
    exact hasDerivAt_const _ _

end Gravity.Plane
