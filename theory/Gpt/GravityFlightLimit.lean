import Gpt.GravityFlightMesh

/-!
Every sufficiently fine mesh of the marked real interval is
allowed. No asymptotic ratio between adjacent cell lengths enters
the convergence of either reading.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {a b d K : ℝ}

theorem mesh_tendsto {f : Grid → ℝ} {x : ℝ} (E : ℝ → ℝ)
    (hc : Continuous E) (he : E 0 = 0)
    (h : ∀ d, K*d^2 ≤ 1/12 → ∀ P, Fine a b d P → |f P - x| ≤ E d) :
    Tendsto f (meshes a b) (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ : ∀ᶠ d : ℝ in 𝓝[>] 0, E d < ε :=
    (hc.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by rw [he]; exact hε))
  have hk : Continuous (fun d : ℝ => K*d^2) := by fun_prop
  have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, K*d^2 < 1/12 :=
    (hk.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by norm_num))
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hk',he'⟩ := (hp.and (h₁.and h₀)).exists
  refine meshes_eventually.mpr ⟨d,hd,fun P hp => ?_⟩
  rw [Real.dist_eq]
  exact (h d hk'.le P hp).trans_lt he'

theorem flight_limits (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (i j : Fin n) :
    Tendsto (elapsed (flight (Reach (g D))) i) (meshes a b) (𝓝 (b-a)) ∧
    Tendsto (relay (flight (Reach (g D))) i j) (meshes a b) (𝓝 (tidalEntry D i j a b)) := by
  obtain ⟨r,_,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hd.norm.continuousOn
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  have hh : ∀ s ∈ Icc a b, ‖D s‖ ≤ ‖D r‖ := fun _ h' => h h'
  constructor
  · exact mesh_tendsto (K := ‖D r‖) (fun d => 12 * ‖D r‖ * d^2 * (b-a))
      (by fun_prop) (by simp) fun _ hm _ hp =>
        elapsed_error hd hs hb ha (norm_nonneg _) hh hm hp i
  · exact mesh_tendsto (K := ‖D r‖) (fun d => 6 * ‖D r‖^2 * d^2 * (b-a) + 12 * ‖D r‖ * d)
      (by fun_prop) (by simp) fun _ hm _ hp =>
        relay_error hd hs hb ha (norm_nonneg _) hh hm hp i j

end Gravity.Plane
