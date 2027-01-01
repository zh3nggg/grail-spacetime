import Gpt.GravityAuditPlaneAligned
import Gpt.GravityPlaneExtension

/-!
The degenerate branch of the full null-geodesic initial-value
problem. A single vanishing u-speed fixes the entire solution.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {s : ℝ}

theorem generator_solution (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t)
    (hu : V s u = 0) (hn : pair (g D) (P s) (V s) (V s) = 0) :
    ∃ c : ℝ, P = generatorLine s (P s) c ∧ V = (fun _ => c • generator n) := by
  obtain ⟨c,hc⟩ := (generator_null_iff D _ _).mp ⟨hu,hn⟩
  exact ⟨c,global_unique hd hs hg (generator_geodesic hd hs s (P s) c)
    (generator_line_initial _ _ _).symm hc⟩

theorem zero_speed_ray (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (h : nullRay (g D) (inverse D) P V) (hu : V s u = 0) :
    (∃ c : ℝ, c ≠ 0 ∧ P = generatorLine s (P s) c ∧ V = (fun _ => c • generator n)) ∧
      ¬ rayGeneric (g D) (inverse D) P V ∧
      (∀ a b, ¬ rayConjugate (g D) (inverse D) P V a b) ∧
      ∀ t, pair (ricci (g D) (inverse D)) (P t) (V t) (V t) = 0 := by
  obtain ⟨c,hp,hv⟩ := generator_solution hd hs (fun t => (h t).1) hu (h s).2.2
  have hc : c ≠ 0 := by
    intro hz
    exact (h s).2.1 (by simp [hv,hz])
  refine ⟨⟨c,hc,hp,hv⟩,?_⟩
  rw [hp,hv]
  exact (generator_ray hd hs s (P s) hc).2

theorem generic_u_ne_zero (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (h : nullRay (g D) (inverse D) P V) (hgen : rayGeneric (g D) (inverse D) P V)
    (t : ℝ) : V t u ≠ 0 :=
  fun hz => (zero_speed_ray hd hs h hz).2.1 hgen

end Gravity.Plane
