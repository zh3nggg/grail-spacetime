import Gpt.GravitySheetFlat

/-!
A continuous ordered chain of observed events that contains a
nonvertical phase interval on a single sheet forces pointwise
annihilation of that station throughout a sufficiently short arc.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {x : FieldVec n} {p q : Label} {a b : ℝ}

theorem ChartSegment.flight (h : ChartSegment (onSheet E x) p q)
    (hu : p.1 < q.1) (hf : FiniteFlight E p.1 q.1) :
    flight (Reach (g E)) p.1 q.1 x x = q.2 - p.2 := by
  let k := Plane.flight (Reach (g E)) p.1 q.1 x x
  have hh : k ≤ q.2 - p.2 := (hf _ _ _ _).mp h.rel
  refine hh.eq_or_lt.resolve_right ?_
  intro h₀
  let A : Label := (p.1,q.2-k)
  let B : Label := (q.1,p.2+k)
  have h₁ : onSheet E x p A := (vertical_iff_all E x p.1 p.2 (q.2-k)).mpr (by linarith)
  have h₂ : onSheet E x A q := (hf x x (q.2-k) q.2).mpr
    (by change k ≤ q.2-(q.2-k); linarith)
  have h₃ : onSheet E x p B := (hf x x p.2 (p.2+k)).mpr
    (by change k ≤ p.2+k-p.2; linarith)
  have h₄ : onSheet E x B q := (vertical_iff_all E x q.1 (p.2+k) q.2).mpr (by linarith)
  rcases h.chain h₁ h₂ h₃ h₄ with ha|hb
  · have hh' : k ≤ p.2+k-(q.2-k) := (hf x x _ _).mp ha
    linarith
  · exact hu.not_ge (Reach.u_le hb)

theorem ChartSegment.relay (h : ChartSegment (onSheet E x) p q)
    (hu : p.1 < q.1) (hf : ∀ a b, p.1 ≤ a → a < b → b ≤ q.1 → FiniteFlight E a b)
    (hw : ∀ s ∈ Ioo p.1 q.1, ∃ z, onSheet E x p (s,z) ∧ onSheet E x (s,z) q) :
    RelayWindow (Reach (g E)) x p.1 q.1 := by
  intro s hs v w h₀
  obtain ⟨z,h₁,h₂⟩ := hw _ hs
  have h₃ := hf p.1 q.1 le_rfl hu le_rfl
  have h₄ := hf p.1 s le_rfl hs.1 hs.2.le
  have h₅ := hf s q.1 hs.1.le hs.2 le_rfl
  have hp := (h₃ x x v w).mp h₀
  rw [h.flight hu h₃] at hp
  have ha := (h₄ x x p.2 z).mp h₁
  have hb := (h₅ x x z q.2).mp h₂
  exact ⟨v+z-p.2,(h₄ _ _ _ _).mpr (by linarith),(h₅ _ _ _ _).mpr (by linarith)⟩

theorem chain_vanish_near (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∃ U ∈ 𝓝 r, ∀ (x : FieldVec n) (p q : Label), p.1 ∈ U → q.1 ∈ U → p.1 < q.1 →
      ChartSegment (onSheet E x) p q →
      (∀ s ∈ Ioo p.1 q.1, ∃ z, onSheet E x p (s,z) ∧ onSheet E x (s,z) q) →
      E p.1 *ᵥ x = 0 := by
  obtain ⟨l,u,hl,hr,hw⟩ := short_window he ht r
  obtain ⟨V,hv,hf⟩ := finite_flight_near he ht r
  obtain ⟨m,v,h₀,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  refine ⟨Ioo l u ∩ Ioo m v,inter_mem (Ioo_mem_nhds hl hr) (Ioo_mem_nhds h₀.1 h₀.2),?_⟩
  intro x p q hp hq hu h hs
  have hh : Icc p.1 q.1 ⊆ V := (Icc_subset_Ioo hp.2.1 hq.2.2).trans hi
  have hz : RelayWindow (Reach (g E)) x p.1 q.1 := h.relay hu
    (fun a b ha hab hb => hf a (hh ⟨ha,hab.le.trans hb⟩) b (hh ⟨ha.trans hab.le,hb⟩) hab) hs
  have hn : Ioo p.1 q.1 ⊆ {t | E t *ᵥ x = 0} := fun _ h' =>
    (hw p.1 q.1 hp.1.1 hu hq.1.2 x).mp hz _ h'
  have hc : IsClosed {t | E t *ᵥ x = 0} :=
    isClosed_eq (he.matrix_mulVec continuous_const) continuous_const
  have h₂ := closure_minimal hn hc
  rw [closure_Ioo hu.ne] at h₂
  exact h₂ (left_mem_Icc.mpr hu.le)

theorem continuous_relay {f : ℝ → Label} (hc : Continuous f)
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, onSheet E x (f a) (f t) ∧ onSheet E x (f t) (f b)) :
    ∀ s ∈ Ioo (f a).1 (f b).1, ∃ z, onSheet E x (f a) (s,z) ∧ onSheet E x (s,z) (f b) := by
  intro s hs
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc.fst.continuousOn (Ioo_subset_Icc_self hs)
  exact ⟨(f t).2,by rw [← he]; exact h t ht⟩

end Gravity.Plane
