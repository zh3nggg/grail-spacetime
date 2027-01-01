import Gpt.GravitySheetDirections

/-!
Connectedness glues local axis choices. The two increasing
coordinates are then bijective as a consequence of the sheet
bijection, with no topology supplied on the original event map.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {s t : ℝ} {F : Label ≃ Label}

def ParallelAxes (F : Label ≃ Label) (s t : ℝ) : Prop :=
  (Upright F s ∧ Upright F t ∧ ∀ v, (F (s,v)).2 = (F (t,v)).2) ∨
  (LevelLine F s ∧ LevelLine F t ∧ ∀ v, (F (s,v)).1 = (F (t,v)).1)

theorem ParallelAxes.symm (h : ParallelAxes F s t) : ParallelAxes F t s := by
  rcases h with ⟨hu,hv,he⟩|⟨hu,hv,he⟩
  · exact Or.inl ⟨hv,hu,fun v => (he v).symm⟩
  · exact Or.inr ⟨hv,hu,fun v => (he v).symm⟩

theorem SheetMatch.local_axes (h : SheetMatch D E T) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∀ᶠ s in 𝓝 r, ParallelAxes (T (origin n)) r s := by
  obtain ⟨l,u,hl,hr,hseg⟩ := horizontal_segments hd hs r
  obtain ⟨m,v,hm,hq,hw⟩ := origin_window hd hs r
  have hc : ∀ s ∈ Ioo l u ∩ Ioo m v, ∀ t ∈ Ioo l u ∩ Ioo m v, s < t →
      ParallelAxes (T (origin n)) s t := by
    intro s ha t hb hst
    have hh := h.crossing hst (hseg s t ha.1.1 hst.le hb.1.2)
      (fun a b => hw (s,a) (t,b) ha.2.1 hb.2.2) he ht
    rcases hh 0 with ⟨hu,hv,_⟩|⟨hu,hv,_⟩
    · exact Or.inl ⟨hu,hv,fun v => ((hh v).resolve_right (fun hn => axes_exclusive hu hn.1)).2.2⟩
    · exact Or.inr ⟨hu,hv,fun v => ((hh v).resolve_left (fun hn => axes_exclusive hn.1 hu)).2.2⟩
  have hr' : r ∈ Ioo l u ∩ Ioo m v := ⟨⟨hl,hr⟩,hm,hq⟩
  filter_upwards [inter_mem (Ioo_mem_nhds hl hr) (Ioo_mem_nhds hm hq)] with s h₀
  rcases lt_trichotomy r s with h₁|rfl|h₁
  · exact hc _ hr' _ h₀ h₁
  · exact (h.vertical_axes he ht r).imp (fun hu => ⟨hu,hu,fun _ => rfl⟩)
      (fun hv => ⟨hv,hv,fun _ => rfl⟩)
  · exact (hc _ h₀ _ hr' h₁).symm

theorem separate_axes (h : ∀ r, ∀ᶠ t in 𝓝 r, ParallelAxes F r t) :
    (∀ s v, F (s,v) = ((F (s,0)).1,(F (0,v)).2)) ∨
    (∀ s v, F (s,v) = ((F (0,v)).1,(F (s,0)).2)) := by
  have hc : IsLocallyConstant (Upright F) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro r
    filter_upwards [h r] with t ht
    rcases ht with ⟨hu,hv,_⟩|⟨hu,hv,_⟩
    · exact propext (iff_of_true hv hu)
    · exact propext (iff_of_false (fun h => axes_exclusive h hv) (fun h => axes_exclusive h hu))
  by_cases hu : Upright F 0
  · left
    intro s v
    have hv (r : ℝ) : Upright F r := (hc.apply_eq_of_preconnectedSpace r 0).mpr hu
    have hm : IsLocallyConstant (fun t => (F (t,v)).2) := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
      intro r
      filter_upwards [h r] with t ht
      exact ((ht.resolve_right (fun hn => axes_exclusive (hv r) hn.1)).2.2 v).symm
    exact Prod.ext (hv s _ _) (hm.apply_eq_of_preconnectedSpace s 0)
  · right
    intro s v
    have hv (r : ℝ) : ¬ Upright F r := fun he => hu ((hc.apply_eq_of_preconnectedSpace r 0).mp he)
    have hm : IsLocallyConstant (fun t => (F (t,v)).1) := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
      intro r
      filter_upwards [h r] with t ht
      exact ((ht.resolve_left (fun hn => hv r hn.1)).2.2 v).symm
    have hh : LevelLine F s := ((h s).self_of_nhds.resolve_left (fun hn => hv s hn.1)).1
    exact Prod.ext (hm.apply_eq_of_preconnectedSpace s 0) (hh _ _)

end Gravity.Plane
