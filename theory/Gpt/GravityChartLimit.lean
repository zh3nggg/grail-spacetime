import Gpt.GravityUniformTube

/-!
Limit of regular finite charts through one ultrafilter. First extract
pointwise limits in the finite-dimensional value space. On smaller
intervals their uniform Lipschitz bounds give joint convergence, so
the first-order equation passes to the limit.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

section
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  {ι : Type*} {F : ι → ℝ → E} {l : Ultrafilter ι}

theorem compact_chart_limit
    (hb : ∀ a : ℝ, ∃ C K : ℝ, ∀ᶠ i in l,
      (∀ s ∈ Icc (-a) a, ‖F i s‖ ≤ C) ∧
        ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, ‖F i t - F i s‖ ≤ K * ‖t-s‖) :
    ∃ B : ℝ → E, Continuous B ∧
      (∀ t, Tendsto (fun i => F i t) l (𝓝 (B t))) ∧
      ∀ t, Tendsto (fun p : ι × ℝ => F p.1 p.2) ((l : Filter ι) ×ˢ 𝓝 t) (𝓝 (B t)) := by
  have hex : ∀ t : ℝ, ∃ b : E, Tendsto (fun i => F i t) l (𝓝 b) := by
    intro t
    obtain ⟨C, K, h⟩ := hb |t|
    have hm : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
    obtain ⟨b, _, ht⟩ := (isCompact_closedBall (0:E) C).ultrafilter_le_nhds
      (l.map (fun i => F i t)) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact h.mono fun i hi => by
          simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hi.1 t hm)
    rw [Ultrafilter.coe_map] at ht
    exact ⟨b, ht⟩
  choose B hB using hex
  have hj : ∀ t : ℝ, ContinuousAt B t ∧
      Tendsto (fun p : ι × ℝ => F p.1 p.2) ((l : Filter ι) ×ˢ 𝓝 t) (𝓝 (B t)) := by
    intro t
    let a := |t|+1
    have ht : t ∈ Ioo (-a) a :=
      ⟨by unfold a; linarith [neg_abs_le t], by unfold a; linarith [le_abs_self t]⟩
    have he : ∀ᶠ s in 𝓝 t, s ∈ Icc (-a) a :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    obtain ⟨C,K,h⟩ := hb a
    have hk : Tendsto (fun s : ℝ => K * ‖s-t‖) (𝓝 t) (𝓝 0) := by
      simpa [Pi.mul_def] using ((continuous_const (y := K)).mul
        (continuous_id'.sub (continuous_const (y := t))).norm).tendsto t
    constructor
    · change Tendsto B (𝓝 t) (𝓝 (B t))
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
        (Eventually.of_forall fun _ => dist_nonneg) ?_
      filter_upwards [he] with s hs
      rw [dist_eq_norm]
      exact le_of_tendsto ((hB s).sub (hB t)).norm
        (h.mono fun i hi => hi.2 t (Ioo_subset_Icc_self ht) s hs)
    · rw [tendsto_iff_dist_tendsto_zero]
      have h₁ := tendsto_iff_dist_tendsto_zero.mp (hB t)
      have hh : Tendsto (fun p : ι × ℝ => K*‖p.2-t‖ + dist (F p.1 t) (B t))
          ((l : Filter ι) ×ˢ 𝓝 t) (𝓝 0) := by
        simpa only [Function.comp_def, add_zero] using
          ((hk.comp (tendsto_snd (f := (l : Filter ι)))).add
            (h₁.comp (tendsto_fst (g := 𝓝 t))))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
        (Eventually.of_forall fun _ => dist_nonneg) ?_
      refine eventually_prod_iff.mpr ⟨_,h,_,he,?_⟩
      intro i hi s hs
      exact (dist_triangle (F i s) (F i t) (B t)).trans
        (add_le_add (by rw [dist_eq_norm]; exact hi.2 t (Ioo_subset_Icc_self ht) s hs) le_rfl)
  exact ⟨B, continuous_iff_continuousAt.mpr (fun t => (hj t).1), hB, fun t => (hj t).2⟩

end
end Gravity.Parallel
