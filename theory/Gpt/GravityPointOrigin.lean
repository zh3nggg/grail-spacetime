import Gpt.GravitySheetOrigin

/-!
Here the alignment of the two null coordinates is proved using only
the two central sheets. Neither sheet indices away from the centre
nor equality of screen dimensions are part of this subproblem.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {s t : ℝ} {F : Label ≃ Label}

def AxisMatch (D : ℝ → Mat n) (E : ℝ → Mat m) (F : Label ≃ Label) : Prop :=
  ∀ p q, onSheet D 0 p q ↔ onSheet E 0 (F p) (F q)

theorem AxisMatch.vertical_axes (h : AxisMatch D E F)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (s : ℝ) :
    Upright F s ∨ LevelLine F s := by
  apply axes_alternative
  have hh (a b : ℝ) (hab : a ≤ b) : PointAxis (F (s,a)) (F (s,b)) :=
    (origin_axes he ht ((vertical_segment D 0 s hab).map F h)).2.2
  intro a b
  rcases le_total a b with hl|hl
  · exact hh a b hl
  · exact (hh b a hl).symm

theorem AxisMatch.crossing (h : AxisMatch D E F) (hst : s < t)
    (hseg : ∀ a : ℝ, ChartSegment (onSheet D 0) (s,a) (t,a))
    (hw : ∀ a b : ℝ, onSheet D 0 (s,a) (t,b) → a ≤ b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (v : ℝ) :
    (Upright F s ∧ Upright F t ∧
        (F (s,v)).2 = (F (t,v)).2) ∨
    (LevelLine F s ∧ LevelLine F t ∧
        (F (s,v)).1 = (F (t,v)).1) := by
  have hc : ∀ a b, onSheet D 0 a b ↔ onSheet E 0 (F a) (F b) := h
  have no (a b : ℝ) (hab : b < a) : ¬ PointAxis (F (s,a)) (F (t,b)) := by
    intro hx
    rcases hx.comparable E with h₁|h₁
    · exact hab.not_ge (hw a b ((hc _ _).mpr h₁))
    · exact hst.not_ge (Reach.u_le ((hc _ _).mpr h₁))
  have hl := no (v+1) v (by linarith)
  have hr := no v (v-1) (by linarith)
  have hs' := h.vertical_axes he ht s
  have ht' := h.vertical_axes he ht t
  rcases (origin_axes he ht ((hseg v).map F h)).2.2 with hu|hv
  · exact Or.inr ⟨hs'.resolve_left (fun hn => hl (Or.inl ((hn _ _).trans hu))),
      ht'.resolve_left (fun hn => hr (Or.inl (hu.trans (hn _ _)))),hu⟩
  · exact Or.inl ⟨hs'.resolve_right (fun hn => hl (Or.inr ((hn _ _).trans hv))),
      ht'.resolve_right (fun hn => hr (Or.inr (hv.trans (hn _ _)))),hv⟩

theorem AxisMatch.local_axes (h : AxisMatch D E F) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∀ᶠ s in 𝓝 r, ParallelAxes F r s := by
  obtain ⟨l,u,hl,hr,hseg⟩ := horizontal_segments hd hs r
  obtain ⟨m,v,hm,hq,hw⟩ := origin_window hd hs r
  have hc : ∀ s ∈ Ioo l u ∩ Ioo m v, ∀ t ∈ Ioo l u ∩ Ioo m v, s < t →
      ParallelAxes F s t := by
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

theorem AxisMatch.origin_law (h : AxisMatch D E F) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ φ ψ : ℝ ≃o ℝ, (∀ a b, F (a,b) = (φ a,ψ b)) ∨
      (∀ a b, F (a,b) = (φ b,ψ a)) := by
  have hr : ∀ p q : Label, p.1 ≤ q.1 → p.2 ≤ q.2 →
      onSheet E 0 (F p) (F q) :=
    fun p q hp hq => (h _ _).mp (origin_product D hp hq)
  rcases separate_axes (h.local_axes hd hs he ht) with hu|hv
  · obtain ⟨φ,ψ,hφ⟩ := separate_orders _ hu hr
    exact ⟨φ,ψ,Or.inl hφ⟩
  · let e := (Equiv.prodComm ℝ ℝ).trans F
    have hh (a b : ℝ) : e (a,b) = ((F (0,a)).1,(F (b,0)).2) := hv b a
    obtain ⟨φ,ψ,hφ⟩ := separate_orders (E := E) e hh
      (fun p q hp hq => hr (p.2,p.1) (q.2,q.1) hq hp)
    exact ⟨φ,ψ,Or.inr (fun a b => hφ b a)⟩

end Gravity.Plane
