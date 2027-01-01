import Gpt.GravityPointChain

/-!
The image of the origin sheet must lie at a transverse site
annihilated by the entire target profile. Two short independent
axis chains emanate from each origin event. At least one of their
images must advance the target phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {x : FieldVec m}

theorem image_of_origin (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (A : Label ≃ₜ Label)
    (h : ∀ p q, onSheet D 0 p q ↔ onSheet E x (A p) (A q)) (r : ℝ) :
    E r *ᵥ x = 0 := by
  obtain ⟨⟨s,v⟩,hp⟩ := A.surjective (r,0)
  obtain ⟨l,u,hl,hr,hseg⟩ := horizontal_segments hd hs s
  obtain ⟨a,b,ha,hb,hbnd⟩ := origin_window hd hs s
  obtain ⟨U,hu,hU⟩ := chain_vanish_near he ht r
  let f (z : ℝ) := A (z,v)
  let g (z : ℝ) := A (s,z)
  have hf : Continuous f := A.continuous.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous g := A.continuous.comp (continuous_const.prodMk continuous_id)
  have hs₀ : (f s).1 = r := congrArg Prod.fst hp
  have hv₀ : (g v).1 = r := congrArg Prod.fst hp
  have hf₀ : ∀ᶠ z in 𝓝[>] s, (f z).1 ∈ U :=
    hf.fst.continuousWithinAt (by rwa [hs₀])
  have hg₀ : ∀ᶠ z in 𝓝[>] v, (g z).1 ∈ U :=
    hg.fst.continuousWithinAt (by rwa [hv₀])
  have hf₁ : ∀ᶠ z in 𝓝[>] s, s < z := self_mem_nhdsWithin
  have hg₁ : ∀ᶠ z in 𝓝[>] v, v < z := self_mem_nhdsWithin
  have hf₂ : ∀ᶠ z in 𝓝[>] s, z < min u b :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hr hb))
  obtain ⟨t,ht₀,hst,ht₁⟩ := (hf₀.and (hf₁.and hf₂)).exists
  obtain ⟨w,hw,hvw⟩ := (hg₀.and hg₁).exists
  have hu₀ : (f s).1 ∈ U := by rw [hs₀]; exact mem_of_mem_nhds hu
  have h₁ := (hseg s t hl hst.le (lt_min_iff.mp ht₁).1 v).map A.toEquiv h
  have h₂ := (vertical_segment D 0 s hvw.le).map A.toEquiv h
  have hf₃ : (f s).1 ≤ (f t).1 := Reach.u_le h₁.rel
  have hg₃ : (g v).1 ≤ (g w).1 := Reach.u_le h₂.rel
  have hdif : (f t).1 ≠ (g w).1 := by
    intro hz
    rcases le_total (f t).2 (g w).2 with hv|hv
    · have hq : onSheet E x (f t) (g w) := reach_vertical E hz rfl hv
      exact hst.not_ge (Reach.u_le ((h _ _).mpr hq))
    · have hq : onSheet E x (g w) (f t) := reach_vertical E hz.symm rfl hv
      exact hvw.not_ge (hbnd (s,w) (t,v) ha (lt_min_iff.mp ht₁).2 ((h _ _).mpr hq))
  rcases hf₃.eq_or_lt with h₃|h₃
  · have hh := hg₃.lt_of_ne (fun hh => hdif (h₃.symm.trans hh))
    rw [← hv₀]
    apply hU x _ _ hu₀ hw hh h₂
    exact continuous_relay hg hvw.le (fun z hz => ⟨(h _ _).mp (origin_product D le_rfl hz.1),
      (h _ _).mp (origin_product D le_rfl hz.2)⟩)
  · rw [← hs₀]
    apply hU x _ _ hu₀ ht₀ h₃ h₁
    exact continuous_relay hf hst.le (fun z hz => ⟨(h _ _).mp (origin_product D hz.1 le_rfl),
      (h _ _).mp (origin_product D hz.2 le_rfl)⟩)

end Gravity.Plane
