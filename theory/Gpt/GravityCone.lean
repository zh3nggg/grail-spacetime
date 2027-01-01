import Gpt.GravityCore

/-!
Localized spectral tests on compact sets of directions. A single
positive charge works on any compact set disjoint from the common
kernel. The set need not span a subspace or be invariant under D.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Plane (n : ℕ) := Submodule ℝ (Vec n)

def common (D : ℝ → Mat n) : Plane n where
  carrier := {x | ∀ t, D t *ᵥ x = 0}
  zero_mem' := fun t => Matrix.mulVec_zero _
  add_mem' := by
    intro x y hx hy t
    rw [Matrix.mulVec_add, hx t, hy t, add_zero]
  smul_mem' := by
    intro r x hx t
    rw [Matrix.mulVec_smul, hx t, smul_zero]

def unitPart (S : Plane n) := {x : Vec n | x ∈ S ∧ x ⬝ᵥ x = 1}

variable {n : ℕ} {a b L : ℝ} {D B : ℝ → Mat n} {K : Set (Vec n)} {x : Vec n}

theorem compact_part (S : Plane n) : IsCompact (unitPart S) := by
  have hc : IsClosed (unitPart S) :=
    S.isClosed_of_finiteDimensional.inter (isClosed_eq (continuous_id.dotProduct continuous_id)
      continuous_const)
  refine (isCompact_Icc (a := fun _ : Fin n => (-1:ℝ)) (b := fun _ : Fin n => (1:ℝ)))
    |>.of_isClosed_subset hc ?_
  intro x hx
  have hp : ∀ i, |x i| ≤ 1 := by
    intro i
    have hh := pair_le_self x i i
    rw [hx.2, abs_of_nonneg (mul_self_nonneg _)] at hh
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact ⟨fun i => (abs_le.mp (hp i)).1, fun i => (abs_le.mp (hp i)).2⟩

theorem Beam.energy_mono (h : Beam L B D) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (x : Vec n) : x ⬝ᵥ (mEnergy B a *ᵥ x) ≤ x ⬝ᵥ (mEnergy B b *ᵥ x) := by
  rw [← h.directional_integral ha (hab.trans hb), ← h.directional_integral (ha.trans hab) hb]
  have hsub := Icc_subset_Icc (neg_le_neg hb) hb
  have cc : ContinuousOn (directional B x) (Icc (-b) b) :=
    (formLin x).continuous_of_finiteDimensional.comp_continuousOn
      ((h.cont.mul h.cont).mono hsub)
  refine intervalIntegral.integral_mono_interval (neg_le_neg hab) (by linarith) hab ?_
    (cc.intervalIntegrable_of_Icc (by linarith))
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
  change 0 ≤ directional B x s
  rw [directional_eq (h _ (hsub (Ioc_subset_Icc_self hs))).1]
  exact self_nonneg _

def Charged (D : ℝ → Mat n) (K : Set (Vec n)) : Prop :=
  ∃ a e : ℝ, 0 < a ∧ 0 < e ∧ ∀ L, a+1 ≤ L → ∀ B, Beam L B D →
    ∀ x ∈ K, e ≤ x ⬝ᵥ (mEnergy B a *ᵥ x)

theorem Charged.union {K' : Set (Vec n)} (h : Charged D K) (h' : Charged D K') :
    Charged D (K ∪ K') := by
  obtain ⟨a, e, ha, he, hh⟩ := h
  obtain ⟨b, f, hb, hf, hh'⟩ := h'
  refine ⟨max a b, min e f, lt_max_of_lt_left ha, lt_min he hf, ?_⟩
  intro L hl B ho x hx
  have hl' : max a b ≤ L := by linarith
  rcases hx with hx | hx
  · have h₁ : a+1 ≤ L := by linarith [le_max_left a b]
    exact ((min_le_left e f).trans (hh L h₁ B ho x hx)).trans
      (ho.energy_mono ha.le (le_max_left _ _) hl' x)
  · have h₁ : b+1 ≤ L := by linarith [le_max_right a b]
    exact ((min_le_right e f).trans (hh' L h₁ B ho x hx)).trans
      (ho.energy_mono hb.le (le_max_right _ _) hl' x)

theorem local_charged (hD : Continuous D) (hx : x ∉ common D) :
    ∃ U ∈ 𝓝 x, Charged D U := by
  obtain ⟨t, ht⟩ := not_forall.mp hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
  let f : ℝ × Vec n → ℝ := fun w => (D w.1 *ᵥ w.2) i
  have hf : Continuous f := (continuous_apply i).comp
    ((hD.comp continuous_fst).matrix_mulVec continuous_snd)
  change f (t,x) ≠ 0 at hi
  let c := |f (t,x)| / 2
  have hpos := abs_pos.mpr hi
  have hc : 0 < c := half_pos hpos
  have hn : {w | |f w - f (t,x)| < c} ∈ 𝓝 (t,x) :=
    (isOpen_lt (hf.sub continuous_const).abs continuous_const).mem_nhds (show |f (t,x) - f (t,x)| < c by simpa using hc)
  obtain ⟨V, hv, U, hu, h⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨b, hb, hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hv)
  let a := |t| + (b-t)
  let r := (b-t)/3
  have ha : 0 < a := by unfold a; linarith [abs_nonneg t]
  have hr : 0 < r := by unfold r; linarith
  obtain ⟨C, hC, bound⟩ := beam_bound hD a
  refine ⟨U, hu, a, charge c r / (1 + C/c), ha,
    div_pos (charge_pos hc hr) (by positivity), ?_⟩
  intro L hL B ho y hy
  have hh : ∀ s ∈ Icc t (t+3*r), |(D s *ᵥ y) i - f (t,x)| < c := by
    intro s hst
    have hv' : s ∈ V := hs ⟨hst.1, by unfold r at hst; linarith [hst.2]⟩
    exact h (show (s,y) ∈ V ×ˢ U from ⟨hv', hy⟩)
  apply ho.charge_lower ha.le (by linarith) hc hC hr (bound hL ho) i
    (by unfold a; linarith [neg_le_abs t] : -a ≤ t)
    (by unfold a r; linarith [le_abs_self t])
  rcases lt_or_gt_of_ne hi with hneg | hp
  · right
    intro s hs'
    have h₁ := (abs_lt.mp (hh s hs')).2
    have he : c = -f (t,x)/2 := by unfold c; rw [abs_of_neg hneg]
    linarith
  · left
    intro s hs'
    have h₁ := (abs_lt.mp (hh s hs')).1
    have he : c = f (t,x)/2 := by unfold c; rw [abs_of_pos hp]
    linarith

theorem compact_charged (hD : Continuous D) (hc : IsCompact K)
    (hk : ∀ x ∈ K, x ∉ common D) : Charged D K := by
  refine hc.induction_on (p := Charged D) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ hx => (notMem_empty _ hx).elim⟩
  · rintro S T hsub ⟨a,e,ha,he,hh⟩
    exact ⟨a,e,ha,he,fun L hl B ho x hx => hh L hl B ho x (hsub hx)⟩
  · exact fun _ _ ha hb => ha.union hb
  · intro x hx
    obtain ⟨U, hu, hh⟩ := local_charged hD (hk x hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, hh⟩

end Gravity.Parallel
