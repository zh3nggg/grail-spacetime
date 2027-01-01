import Gpt.RootReach

/-! Any margin that is stable under cheap forward endpoint extensions
passes a tail obstruction from summable grids to closed strips. -/
noncomputable section
namespace Gravity
open Set MeasureTheory

variable {Γ Δ : ℝ → ℝ → Prop} {C c r : ℝ} {W V : ℝ → ℝ}

theorem passes_to_closed (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s))
    (hw : Continuous W) (hn : ∀ t, 0 ≤ W t) (uw : UnitBudget W C)
    (hv : Continuous V) (hn' : ∀ t, 0 ≤ V t) (uv : UnitBudget V C)
    (hc : 0 < c)
    (he : ∀ u v x y, Tail Γ r u v → reach W (2*c) u x → reach V (2*c) v y → Δ x y) :
    ∀ s, ¬ ClosedStrip (Tail Δ s) := by
  rintro s ⟨A,B,_,_,ha,hb,hcov⟩
  obtain ⟨K,g,hg⟩ := protected_grid hw hn uw hc ha
  obtain ⟨J,g',hg'⟩ := protected_grid hv hn' uv hc hb
  refine hΓ (max 0 (max r s)) ⟨K,J,g,g',?_⟩
  rintro u v ⟨h,hu,hv⟩
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
  obtain ⟨hur,hus⟩ := max_le_iff.mp hu'
  obtain ⟨hvr,hvs⟩ := max_le_iff.mp hv'
  by_cases ha' : u ∈ protectedSet W A (2*c)
  · exact Or.inl (hg u hu ha')
  unfold protectedSet at ha'
  simp only [mem_ofPred_eq] at ha'
  push Not at ha'
  obtain ⟨x,hux,hx,hxa⟩ := ha'
  right
  refine hg' v hv ?_
  intro y hvy hy
  exact (hcov x y ⟨he u v x y ⟨h,hur,hvr⟩ ⟨hux,hx⟩ ⟨hvy,hy⟩,
    hus.trans hux.le,hvs.trans hvy.le⟩).resolve_left hxa

/-- A fixed directional scalar field may spend less than the common
envelope. The chosen field may depend on the sampled pair. -/
theorem extend_integral {F : ℝ → ℝ} (hf : Continuous F)
    (hw : Continuous W) (hfw : ∀ t, -W t ≤ F t)
    {u v x y : ℝ} (hu : reach (fun t => W (-t)) c u x) (hv : reach W c v y) :
    cut F u v - 2*c ≤ cut F x y := by
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨hv,hv'⟩ := hv
  rw [intervalIntegral.integral_comp_neg] at hu'
  have p := intervalIntegral.integral_mono_on (neg_le_neg hu.le)
    (hw.neg.intervalIntegrable (-x) (-u) (μ:=volume)) (hf.intervalIntegrable (-x) (-u))
    (fun t _ => hfw t)
  have q := intervalIntegral.integral_mono_on hv.le
    (hw.neg.intervalIntegrable v y (μ:=volume)) (hf.intervalIntegrable v y) (fun t _ => hfw t)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at p q
  have a := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-x) (-u) (μ:=volume)) (hf.intervalIntegrable (-u) v)
  have b := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-x) v (μ:=volume)) (hf.intervalIntegrable v y)
  unfold cut
  linarith

#print axioms passes_to_closed
#print axioms extend_integral
end Gravity
