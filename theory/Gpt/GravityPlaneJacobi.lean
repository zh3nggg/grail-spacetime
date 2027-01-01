import Gpt.GravityPlaneScreen
import Gpt.GravitySegment

/-!
Between two points on the axis we allow all n+2 components of a
covariant Jacobi field. Only continuity is used at the endpoints.
The two longitudinal components vanish independently, leaving the
exact transverse equation, with the converse supplied by zero lift.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {J : RayField n} {a b : ℝ}

def jacobiOn (G inv : MetricField n) (J : RayField n) (a b : ℝ) : Prop :=
  ∀ i, ContinuousOn (J i) (Icc a b) ∧ ∀ t ∈ Ioo a b,
    DifferentiableAt ℝ (J i) t ∧
    HasDerivAt (covD G inv J i) (-(along G inv (covD G inv J) i t + force G inv J i t)) t

def axisConjugate (G inv : MetricField n) (a b : ℝ) : Prop :=
  a < b ∧ ∃ J, jacobiOn G inv J a b ∧ (∀ i, J i a = 0) ∧ (∀ i, J i b = 0) ∧
    ∃ i t, t ∈ Icc a b ∧ J i t ≠ 0

def projectField (J : RayField n) (i : Fin n) := J (w i)

def liftField (y : Fin n → ℝ → ℝ) : RayField n
  | u | v => fun _ => 0
  | w i => y i

theorem axis_force (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (J : RayField n) (i : Fin n) (t : ℝ) :
    force (g D) (inverse D) J (w i) t = (D t *ᵥ fun j => projectField J j t) i := by
  simp [force,sumN,ray_curvature hd hs,transverse,projectField,Matrix.mulVec,dotProduct]

theorem jacobi_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    jacobiOn (g D) (inverse D) J a b ↔
      SegmentSolution (fun _ => 0) (J u) a b ∧
      SegmentSolution (fun _ => 0) (J v) a b ∧
      Parallel.Field D (projectField J) a b := by
  simp only [jacobiOn,axis_along_zero hd hs,axis_covD hd hs,zero_add]
  constructor
  · intro h
    refine ⟨?_,?_,fun i => ?_⟩
    · simpa [SegmentSolution,force,sumN,ray_curvature hd hs,transverse] using h u
    · simpa [SegmentSolution,force,sumN,ray_curvature hd hs,transverse] using h v
    · simpa only [axis_force hd hs,projectField] using h (w i)
  · rintro ⟨h₁,h₂,h⟩ i
    cases i with
    | u => simpa [SegmentSolution,force,sumN,ray_curvature hd hs,transverse] using h₁
    | v => simpa [SegmentSolution,force,sumN,ray_curvature hd hs,transverse] using h₂
    | w i => simpa only [axis_force hd hs,projectField] using h i

theorem axis_conjugate_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    axisConjugate (g D) (inverse D) a b ↔ Conjugate D a b := by
  constructor
  · rintro ⟨hab,J,hJ,ha,hb,i,t,ht,hne⟩
    obtain ⟨hu,hv,hy⟩ := (jacobi_iff hd hs).mp hJ
    refine ⟨hab,projectField J,hy,fun i => ha (w i),fun i => hb (w i),?_⟩
    cases i with
    | u => exact (hne (free_no_segment_zeros _ a b hab hu (ha u) (hb u) t ht)).elim
    | v => exact (hne (free_no_segment_zeros _ a b hab hv (ha v) (hb v) t ht)).elim
    | w i => exact ⟨i,t,ht,hne⟩
  · rintro ⟨hab,y,hy,ha,hb,i,t,ht,hne⟩
    have hz : SegmentSolution (fun _ => 0) (fun _ => 0) a b := by
      exact ⟨continuousOn_const,fun t _ => ⟨differentiableAt_const _,by simp; exact hasDerivAt_const _ _⟩⟩
    exact ⟨hab,liftField y,(jacobi_iff hd hs).mpr ⟨hz,hz,hy⟩,
      by intro j; cases j <;> simp [liftField,ha],
      by intro j; cases j <;> simp [liftField,hb],w i,t,ht,hne⟩

theorem axis_global_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    axisConjugate (g D) (inverse D) a b ↔ GlobalConjugate D a b :=
  (axis_conjugate_iff hd hs).trans (conjugate_iff_global hd.continuous)

end Gravity.Plane
