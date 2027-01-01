import Gpt.GravityCausalPatch
import Gpt.GravityFlightEdge

/-!
Regular neighborhoods transport all station thresholds even if
the long-range relation has caustics. Only one small neighborhood
of zero is used to establish a numerical unit.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {s t A : ℝ} {W : Station n → ℝ → ℝ ≃o ℝ}

theorem patch_model (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ (l h : ℝ) (E : ℝ → Mat n), r ∈ Ioo l h ∧ Continuous E ∧
      (∀ t, (E t).IsSymm) ∧ (∀ a b, ¬ Conjugate E a b) ∧ EqOn D E (Ioo l h) := by
  obtain ⟨E,he,ht,hf,hr⟩ := local_disconjugate hd hs r
  obtain ⟨l,h,⟨hl,hh⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hr
  exact ⟨l,h,E,⟨hl,hh⟩,he,ht,hf,fun _ hu => hi hu⟩

def FiniteFlight (D : ℝ → Mat n) (s t : ℝ) : Prop :=
  ∀ (x y : FieldVec n) (v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
    flight (Reach (g D)) s t x y ≤ w-v

theorem finite_flight_near (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, s < t → FiniteFlight D s t := by
  obtain ⟨l,h,E,hr,he,ht,hf,hi⟩ := patch_model hd hs r
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  refine ⟨Ioo l h,Ioo_mem_nhds hr.1 hr.2,?_⟩
  intro s hu t hv hst x y v w
  have hh : EqOn D E (Icc s t) := hi.mono (Icc_subset_Ioo hu.1 hv.2)
  rw [flight_replace hh,← flight_iff he hb hf hst]
  exact reach_eq_on hh

theorem near_edges (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (h : ∀ (x y : Station n) (s t v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
      Reach (g E) (co (φ s) (W x s v) x) (co (φ t) (W y t w) y)) :
    NearEdges (flight (Reach (g D))) (flight (Reach (g E))) φ W := by
  intro r
  obtain ⟨U,hu,hU⟩ := finite_flight_near hd hs r
  obtain ⟨V,hv,hV⟩ := finite_flight_near he ht (φ r)
  refine ⟨U ∩ φ ⁻¹' V,inter_mem hu (φ.continuous.continuousAt hv),?_⟩
  intro s ha t hb hst x y
  apply maps_threshold
  intro v w
  rw [← hU s ha.1 t hb.1 hst,← hV _ ha.2 _ hb.2 (φ.strictMono hst)]
  exact h x y s t v w

theorem NearEdges.affine (h : NearEdges (flight (Reach (g D))) H φ W) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    ∃ A : ℝ, 0 < A ∧ ∀ x s, LinearUnit A (W x s) := by
  obtain ⟨l,r,E,hr,he,ht,hf,hmatch⟩ := patch_model hd hs 0
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  obtain ⟨U,hu,hu'⟩ := h 0
  let f (t : ℝ) := coupler (flight (Reach (g E))) 0 t⁻¹ i i
  have hp : ∀ᶠ t in atTop, Shift (W (origin n) 0) (f t) := by
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0,hi hu,hi (gt_mem_nhds hr.2)] with t h₀ h₁ h₂
    have hh := (hu' 0 (mem_of_mem_nhds hu) _ h₁ (inv_pos.mpr h₀)).period i i
    have hL : EqOn D E (Icc 0 t⁻¹) := hmatch.mono (Icc_subset_Ioo hr.1 h₂)
    simpa only [f,coupler,Matrix.of_apply,crossDelay,flight_replace hL] using hh
  obtain ⟨A,hA,hW⟩ := affine_of_shifts hp (cross_asymptotic he ht hb hf i)
  exact ⟨A,hA,h.propagate hW⟩

end Gravity.Plane
