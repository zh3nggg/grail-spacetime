import Gpt.GravitySheetSegments

/-!
The causal order on the origin sheet always contains the product
order. It coincides with it locally in phase, even when whole
vertical fibers become mutually comparable at large separations.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {s t a b : ℝ} {p q : Label}

theorem zero_field (D : ℝ → Mat n) : GlobalField D (fun _ => 0) := by
  refine ⟨contDiff_const,fun t => ?_⟩
  simpa using hasDerivAt_const t (0 : FieldVec n)

theorem origin_product (D : ℝ → Mat n) (hu : p.1 ≤ q.1) (hv : p.2 ≤ q.2) :
    onSheet D 0 p q := by
  rcases hu.eq_or_lt with he|hl
  · exact reach_vertical D he rfl hv
  · refine reach_between (zero_field D) hl rfl rfl ?_
    simpa [offset,atLabel,co,trans_co] using hv

theorem origin_window (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ l h : ℝ, l < r ∧ r < h ∧ ∀ p q : Label, l < p.1 → q.1 < h →
      onSheet D 0 p q → p.2 ≤ q.2 := by
  obtain ⟨l,h,E,hr,he,ht,hf,hi⟩ := patch_model hd hs r
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  refine ⟨l,h,hr.1,hr.2,?_⟩
  rintro ⟨s,a⟩ ⟨t,b⟩ hu hv h₀
  have hm : s ≤ t := Reach.u_le h₀
  rcases hm.eq_or_lt with rfl|hl
  · exact (vertical_iff_all D _ _ _ _).mp h₀
  have hh : EqOn D E (Icc s t) := hi.mono (Icc_subset_Ioo hu hv)
  have hc : Reach (g E) (co s a 0) (co t b 0) := Reach.replace_on h₀ hh
  have hp := (reach_threshold he hb (zero_field E) hl rfl rfl a b).mp hc
  simpa using hp

theorem horizontal_segments (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ l h : ℝ, l < r ∧ r < h ∧ ∀ s t : ℝ, l < s → s ≤ t → t < h →
      ∀ a : ℝ, ChartSegment (onSheet D 0) (s,a) (t,a) := by
  obtain ⟨l,h,hl,hr,hi⟩ := origin_window hd hs r
  refine ⟨l,h,hl,hr,?_⟩
  intro s t h₁ hst h₂ a
  refine ⟨s,t,fun x => (x,a),hst,rfl,rfl,?_,?_⟩
  · exact fun _ _ _ _ => ⟨fun h => Reach.u_le h,fun hh => origin_product D hh le_rfl⟩
  · rintro ⟨u,b⟩ ha hb
    have hu : u ∈ Icc s t := ⟨Reach.u_le ha,Reach.u_le hb⟩
    have hv : a = b := le_antisymm (hi _ _ h₁ (hu.2.trans_lt h₂) ha)
      (hi _ _ (h₁.trans_le hu.1) h₂ hb)
    exact ⟨u,hu,congrArg (u,·) hv⟩

theorem origin_not_both_increase (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : ChartSegment (onSheet D 0) p q) (hu : p.1 < q.1) : q.2 ≤ p.2 := by
  by_contra! hv
  obtain ⟨l,h',hl,hr,hi⟩ := origin_window hd hs p.1
  obtain ⟨s,h₁,h₂⟩ := exists_between (lt_min hu hr)
  let x : Label := (p.1,q.2)
  let y : Label := (s,p.2)
  have hx : onSheet D 0 p x := origin_product D le_rfl hv.le
  have hx' : onSheet D 0 x q := origin_product D hu.le le_rfl
  have hy : onSheet D 0 p y := origin_product D h₁.le le_rfl
  have hy' : onSheet D 0 y q := origin_product D (lt_min_iff.mp h₂).1.le hv.le
  rcases h.chain hx hx' hy hy' with he|he
  · exact hv.not_ge (hi x y hl (lt_min_iff.mp h₂).2 he)
  · exact h₁.not_ge (Reach.u_le he)

end Gravity.Plane
