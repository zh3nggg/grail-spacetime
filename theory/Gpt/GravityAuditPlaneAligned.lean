import Gpt.GravityAuditPlaneGenerator
import Gpt.GravityPlaneRay

/-!
Parallel-generator rays are nongeneric and have no conjugate points.
The proofs keep the full Jacobi field, including longitudinal components.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {a b : ℝ}

def Aligned (V : ℝ → Point n) : Prop := ∀ t, ∃ c : ℝ, V t = c • generator n

theorem aligned_iff (h : nullRay (g D) (inverse D) P V) :
    Aligned V ↔ ∀ t, V t u = 0 := by
  constructor
  · intro hv t
    obtain ⟨c,hc⟩ := hv t
    simp [hc,generator,co]
  · intro hv t
    exact (generator_null_iff D (P t) (V t)).mp ⟨hv t,(h t).2.2⟩

theorem generator_force (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p x : Point n) (c : ℝ) :
    rayForce (g D) (inverse D) p (c • generator n) x = 0 := by
  ext i
  have hz (j b) := (generator_riemann hd hs p i j b).2.2
  simp [rayForce,sumN,generator,co,hz]

theorem generator_generic_zero (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p x y z r : Point n) (c : ℝ) :
    genericForm (g D) (inverse D) p (c • generator n) x y z r = 0 := by
  have ht : trans (c • generator n) = 0 := by ext i; simp [trans,generator,co]
  have hu : (c • generator n) u = 0 := by simp [generator,co]
  simp [genericForm,curvature_form hd hs,wedgeU,hu,ht]

theorem Aligned.not_generic (h : Aligned V) (hd : Differentiable ℝ D)
    (hs : ∀ t, (D t).IsSymm) (P : ℝ → Point n) :
    ¬ rayGeneric (g D) (inverse D) P V := by
  rintro ⟨t,x,y,z,r,he⟩
  obtain ⟨c,hc⟩ := h t
  rw [hc] at he
  exact he (generator_generic_zero hd hs (P t) x y z r c)

theorem Aligned.jacobi_free (h : Aligned V) (hd : Differentiable ℝ D)
    (hs : ∀ t, (D t).IsSymm) {J : ℝ → Point n}
    (hj : rayJacobi (g D) (inverse D) P V J a b) (i : Axis n) :
    SegmentSolution (fun _ => 0) (fun t => J t i) a b := by
  obtain ⟨hc,W,hw⟩ := hj
  have hm (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => J s i) (W t i) t ∧ HasDerivAt (fun s => W s i) 0 t := by
    obtain ⟨c,he⟩ := h t
    have hh := hw t ht
    have h₀ (z) := (generator_connection hd hs (P t) z c).1
    simp only [covRate,he,h₀,generator_force hd hs,sub_zero,neg_zero] at hh
    exact ⟨hasDerivAt_pi.mp hh.1 i,hasDerivAt_pi.mp hh.2 i⟩
  refine ⟨(continuous_apply i).comp_continuousOn hc,?_⟩
  intro t ht
  refine ⟨(hm t ht).1.differentiableAt,?_⟩
  rw [zero_mul]
  apply (hm t ht).2.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hst
  exact (hm s hst).1.deriv

theorem Aligned.no_pair (h : Aligned V) (hd : Differentiable ℝ D)
    (hs : ∀ t, (D t).IsSymm) (P : ℝ → Point n) (a b : ℝ) :
    ¬ rayConjugate (g D) (inverse D) P V a b := by
  rintro ⟨hab,J,hj,ha,hb,t,ht,hne⟩
  apply hne
  ext i
  exact free_no_segment_zeros _ _ _ hab (h.jacobi_free hd hs hj i)
    (congrFun ha i) (congrFun hb i) t ht

theorem generator_ray (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (s : ℝ) (p : Point n) {c : ℝ} (hc : c ≠ 0) :
    let P := generatorLine s p c
    let V := fun _ : ℝ => c • generator n
    nullRay (g D) (inverse D) P V ∧ ¬ rayGeneric (g D) (inverse D) P V ∧
      (∀ a b, ¬ rayConjugate (g D) (inverse D) P V a b) ∧
      ∀ t, pair (ricci (g D) (inverse D)) (P t) (V t) (V t) = 0 := by
  have h : Aligned (fun _ => c • generator n) := fun _ => ⟨c,rfl⟩
  exact ⟨fun t => ⟨generator_geodesic hd hs s p c t,smul_ne_zero hc (generator_ne_zero n),
    ((generator_null_iff D _ _).mpr ⟨c,rfl⟩).2⟩,h.not_generic hd hs _,h.no_pair hd hs _,
    fun _ => generator_ricci hd hs _ c⟩

theorem generator_every_point (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (s : ℝ) (p : Point n) :
    ∃ P V : ℝ → Point n, P s = p ∧ nullRay (g D) (inverse D) P V ∧
      ¬ rayGeneric (g D) (inverse D) P V ∧
      (∀ a b, ¬ rayConjugate (g D) (inverse D) P V a b) ∧
      ∀ t, pair (ricci (g D) (inverse D)) (P t) (V t) (V t) = 0 :=
  ⟨_,_,generator_line_initial s p 1,generator_ray hd hs s p one_ne_zero⟩

end Gravity.Plane
