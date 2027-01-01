import Gpt.GravityPlaneConjugacy
import Gpt.GravityPlaneSampling

/-!
The entire class of smooth symmetric disconjugate systems is realized
by geodesically complete Brinkmann metrics with no pair of conjugate
points on any geodesic. Conversely their full affine null geodesics
give smooth symmetric disconjugate tidal systems. The zero-u-speed
branch has identically zero curvature operator on null geodesics.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D B : ℝ → Mat n} {P V : ℝ → Point n} {G inv : MetricField n}

def AllDisconjugate (G inv : MetricField n) : Prop :=
  ∀ P V : ℝ → Point n, (∀ t, GeodesicAt G inv P V t) →
    ∀ a b, ¬ rayConjugate G inv P V a b

theorem axis_ray (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    nullRay (g D) (inverse D) (axis n) (fun _ => tangent n) := by
  intro t
  refine ⟨⟨hasDerivAt_pi.mpr (along_axis t),?_⟩,tangent_ne_zero n,null_tangent D t⟩
  have he : connection (g D) (inverse D) (axis n t) (tangent n) (tangent n) = 0 := by
    funext i
    simp [connection,sumN,gamma_axis hd hs]
  rw [he,neg_zero]
  exact hasDerivAt_const _ _

theorem axis_tidal (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    rayTidal (g D) (inverse D) (axis n) (fun _ => tangent n) = D := by
  rw [rayTidal_eq hd hs]
  funext t
  simp [rayMatrix,axis_u,tangent,co]

theorem affine_beam (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t)
    (hb : WholeBeam B D) :
    WholeBeam (fun t => V t u • B (P t u)) (rayMatrix D P V) := by
  intro t
  refine ⟨?_,?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_smul,(hb _).1.eq]
  · have hu := ((geodesic_iff hd hs).mp (hg t)).2.1
    have hp := (point_rate_iff.mp (hg t).1).1
    have hh := hu.smul ((hb _).2.scomp t hp)
    apply hh.congr_deriv
    simp [rayMatrix,smul_smul,smul_add,sq]

theorem all_disconjugate_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    AllDisconjugate (g D) (inverse D) ↔ ∀ a b, ¬ Conjugate D a b := by
  constructor
  · intro h a b hc
    have hg := fun t => (axis_ray hd hs t).1
    apply h _ _ hg a b
    rw [ray_conjugate_iff hd hs hg,axis_tidal hd hs]
    exact hc
  · intro ha P V hg a b hc
    obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd.continuous hs).mpr ha
    rw [ray_conjugate_iff hd hs hg,rayTidal_eq hd hs] at hc
    exact (whole_iff_disconjugate (rayMatrix_cont hd.continuous hg) (rayMatrix_symm hs P V)).mp
      ⟨_,affine_beam hd hs hg hb⟩ a b hc

theorem ray_smooth (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t) :
    ContDiff ℝ ∞ (rayTidal (g D) (inverse D) P V) := by
  have hc := hd.differentiable (by simp)
  have he : rayTidal (g D) (inverse D) P V =
      fun t => (V 0 u)^2 • D (P 0 u + (t-0) * V 0 u) := by
    rw [rayTidal_eq hc hs]
    funext t
    rw [rayMatrix,u_position hc hs hg 0 t,u_speed hc hs hg t 0]
  rw [he]
  exact (contDiff_const (c := (V 0 u)^2)).smul
    (hd.comp (show ContDiff ℝ ∞ (fun t => P 0 u + (t-0)*V 0 u) by fun_prop))

theorem Brinkmann.disconjugate_iff (h : Brinkmann G inv) :
    AllDisconjugate G inv ↔ ∀ a b, ¬ axisConjugate G inv a b := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc := hd.differentiable (by simp)
  simp only [all_disconjugate_iff hc hs,axis_conjugate_iff hc hs]

theorem Brinkmann.ray_facts (h : Brinkmann G inv) (hr : nullRay G inv P V) :
    ContDiff ℝ ∞ (rayTidal G inv P V) ∧ (∀ t, (rayTidal G inv P V t).IsSymm) ∧
    (rayGeneric G inv P V ↔ ∃ t, rayTidal G inv P V t ≠ 0) ∧
    (∀ a b, rayConjugate G inv P V a b ↔ Conjugate (rayTidal G inv P V) a b) ∧
    (fun t => pair (ricci G inv) (P t) (V t) (V t)) = ric (rayTidal G inv P V) := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc := hd.differentiable (by simp)
  have hg := fun t => (hr t).1
  refine ⟨ray_smooth hd hs hg,?_,ray_generic_iff hc hs hr,
    fun _ _ => ray_conjugate_iff hc hs hg,rayRic_eq hc hs P V⟩
  rw [rayTidal_eq hc hs]
  exact rayMatrix_symm hs P V

theorem full_range_iff (D : ℝ → Mat n) :
    (∃ (G inv : MetricField n) (P V : ℝ → Point n), Brinkmann G inv ∧
      Complete G inv ∧ AllDisconjugate G inv ∧ nullRay G inv P V ∧ rayTidal G inv P V = D) ↔
      ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ ∀ a b, ¬ Conjugate D a b := by
  constructor
  · rintro ⟨G,inv,P,V,hm,_,ha,hr,rfl⟩
    obtain ⟨hd,hs,_,hc,_⟩ := hm.ray_facts hr
    exact ⟨hd,hs,fun a b => mt (hc a b).mpr (ha P V (fun t => (hr t).1) a b)⟩
  · rintro ⟨hd,hs,ha⟩
    have hc := hd.differentiable (by simp)
    have hm : Brinkmann (g D) (inverse D) := ⟨D,hd,hs,rfl,rfl⟩
    exact ⟨_,_,_,_,hm,hm.complete,(all_disconjugate_iff hc hs).mpr ha,
      axis_ray hc hs,axis_tidal hc hs⟩

end Gravity.Plane
