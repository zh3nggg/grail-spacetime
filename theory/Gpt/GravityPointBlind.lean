import Gpt.GravityPointVisible

/-!
For a fixed receiving phase, the common nullspace of the
past mixed arrival blocks is an exact obstruction. Opposite
transverse endpoints at equal vertical height furnish witnesses.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b v w : ℝ} {S : Set (FieldVec n)}
  {x y z : FieldVec n}

theorem Blind.opposite_flight (h : Blind D S b z) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (hx : x ∈ S) :
    flight (Reach (g D)) a b x z = flight (Reach (g D)) a b x (-z) := by
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) x 0
  have hh := flight_difference hd hs hb ha hy hab 0 z
  rw [h₀,h₁,add_zero,zero_add,sub_zero,zero_sub,zero_dotProduct,sub_zero,
    ← cross_velocity hd hs hb ha hy hab h₀ h₁,h a hab x hx,mul_zero] at hh
  exact sub_eq_zero.mp hh

theorem Blind.opposite (h : Blind D S b z) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hz : z ≠ 0) (v : ℝ) :
    pastSample D S (co b v z) = pastSample D S (co b v (-z)) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  ext p
  obtain ⟨⟨x,hx⟩,a,r⟩ := p
  change Reach (g D) (co a r x) (co b v z) ↔ Reach (g D) (co a r x) (co b v (-z))
  rcases lt_trichotomy a b with hl|rfl|hl
  · rw [flight_iff hd hb ha hl,flight_iff hd hb ha hl,h.opposite_flight hd hs hb ha hl hx]
  · obtain ⟨h₁,h₂⟩ := h.excludes hd hs hz
    exact iff_of_false (fun hr => h₁
      ((show x = z from ((reach_equal_u_all D (p := co a r x) (q := co a v z) rfl).mp hr).1) ▸ hx))
      (fun hr => h₂ ((show x = -z from ((reach_equal_u_all D (p := co a r x) (q := co a v (-z)) rfl).mp hr).1) ▸ hx))
  · exact iff_of_false (fun hr => hl.not_ge hr.u_le) (fun hr => hl.not_ge hr.u_le)

theorem blind_of_equal_past (h₀ : 0 ∈ S) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (h : pastSample D S (co b v x) = pastSample D S (co b w y)) : Blind D S b (x-y) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  intro a hab z hz
  have hh := past_equation (S := S) (v := v) (w := w) (x := x) (y := y) hd hb ha hab
    (fun s hs r => Set.ext_iff.mp h (⟨s,hs⟩,a,r))
  obtain ⟨Y,hy,h₁,h₂⟩ := field_endpoints hd hab (ha _ _) z 0
  rw [cross_velocity hd hs hb ha hy hab h₁ h₂,sub_dotProduct,
    ← cross_velocity hd hs hb ha hy hab h₁ h₂,← cross_velocity hd hs hb ha hy hab h₁ h₂]
  unfold crossDelay
  linarith [hh z hz,hh 0 h₀]

theorem resolvesAt_iff (h₀ : 0 ∈ S) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (b : ℝ) :
    ResolvesAt D S b ↔ ∀ z, Blind D S b z → z = 0 := by
  constructor
  · intro h z hz
    by_contra hn
    have hh := (h z (-z) 0 0 (hz.opposite hd hs ha hn 0)).1
    have h₂ : (2 : ℝ) • z = 0 := by rw [two_smul,← sub_neg_eq_add,← hh,sub_self]
    exact hn ((smul_eq_zero.mp h₂).resolve_left two_ne_zero)
  · intro h x y v w hh
    have he := sub_eq_zero.mp (h _ (blind_of_equal_past h₀ hd hs ha hh))
    obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
    have ht := past_equation (S := S) (v := v) (w := w) (x := x) (y := y)
      hd hb ha (sub_lt_self b zero_lt_one)
      (fun s hs r => Set.ext_iff.mp hh (⟨s,hs⟩,b-1,r)) 0 h₀
    rw [he,sub_self] at ht
    exact ⟨he,sub_eq_zero.mp ht.symm⟩

theorem injective_iff_all_phases (hn : S.Nonempty) (hd : Continuous D) :
    Function.Injective (pastSample D S) ↔ ∀ b, ResolvesAt D S b := by
  constructor
  · intro h b x y v w hh
    exact ⟨congrArg trans (h hh),congrFun (h hh) Axis.v⟩
  · intro h p q hh
    have hu := le_antisymm (past_phase_le hd hn hh.le) (past_phase_le hd hn hh.ge)
    have hh' : pastSample D S (co (p u) (p v) (trans p)) =
        pastSample D S (co (p u) (q v) (trans q)) := by
      rw [co_trans,hu,co_trans,hh]
    obtain ⟨hx,hv⟩ := h _ _ _ _ _ hh'
    exact (co_trans p).symm.trans (by rw [hu,hv,hx,co_trans])

end Gravity.Plane
