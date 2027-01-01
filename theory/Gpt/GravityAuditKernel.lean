import Gpt.GravityParallel

/-!
Quantitative compactness for a family of tidal matrices. The time
interval, coordinate and sign may depend on the unit vector. The lower
bound, interval length and ambient compact window are uniform.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n}

def NoKernel (D : ℝ → Mat n) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → ∃ t, D t *ᵥ x ≠ 0

private def windowAt (D : ℝ → Mat n) (x : Fin n → ℝ) (a c r : ℝ) : Prop :=
  ∃ i : Fin n, ∃ t : ℝ, -a ≤ t ∧ t+3*r ≤ a ∧
    ((∀ s ∈ Icc t (t+3*r), c ≤ (D s *ᵥ x) i) ∨ ∀ s ∈ Icc t (t+3*r), c ≤ -(D s *ᵥ x) i)

private theorem shrink_window {x : Fin n → ℝ} {a c r A C R : ℝ}
    (h : windowAt D x a c r) (ha : a ≤ A) (hc : C ≤ c) (hr : R ≤ r) :
    windowAt D x A C R := by
  obtain ⟨i, t, hl, hu, he⟩ := h
  refine ⟨i, t, (neg_le_neg ha).trans hl, by linarith, ?_⟩
  have hs : Icc t (t+3*R) ⊆ Icc t (t+3*r) := Icc_subset_Icc_right (by linarith)
  exact he.imp (fun g s h => hc.trans (g s (hs h))) (fun g s h => hc.trans (g s (hs h)))

private theorem positive_patch {f : ℝ × (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {t : ℝ}
    (hf : Continuous f) (ht : 0 < f (t,x)) :
    ∃ U ∈ 𝓝 x, ∃ a c r : ℝ, 0 < a ∧ 0 < c ∧ 0 < r ∧ -a ≤ t ∧ t+3*r ≤ a ∧
      ∀ y ∈ U, ∀ s ∈ Icc t (t+3*r), c ≤ f (s,y) := by
  let c := f (t,x) / 2
  have hh : {w | c < f w} ∈ 𝓝 (t,x) :=
    (isOpen_lt continuous_const hf).mem_nhds (show c < f (t,x) by unfold c; linarith)
  obtain ⟨V, hv, U, hu, h⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨b, hb, hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hv)
  refine ⟨U, hu, |t| + (b-t), c, (b-t)/3, by linarith [abs_nonneg t], by unfold c; linarith,
    by linarith, by linarith [neg_le_abs t], by linarith [le_abs_self t], ?_⟩
  intro y hy s hst
  have hv' : s ∈ V := hs ⟨hst.1, by linarith [hst.2]⟩
  exact le_of_lt (show c < f (s,y) from h (show (s,y) ∈ V ×ˢ U from ⟨hv', hy⟩))

private theorem compact_unit :
    IsCompact {x : Fin n → ℝ | x ⬝ᵥ x = 1} := by
  have hc : IsClosed {x : Fin n → ℝ | x ⬝ᵥ x = 1} :=
    isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  refine (isCompact_Icc (a := fun _ : Fin n => (-1:ℝ)) (b := fun _ : Fin n => (1:ℝ))).of_isClosed_subset hc ?_
  intro x hx
  have hp : ∀ i, |x i| ≤ 1 := by
    intro i
    have hh : x i * x i ≤ x ⬝ᵥ x := Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    change x ⬝ᵥ x = 1 at hx
    rw [hx, ← sq] at hh
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact ⟨fun i => (abs_le.mp (hp i)).1, fun i => (abs_le.mp (hp i)).2⟩

theorem NoKernel.window (hk : NoKernel D) (hD : Continuous D) :
    ∃ a c r : ℝ, 0 < a ∧ 0 < c ∧ 0 < r ∧ ∀ x : Fin n → ℝ, x ⬝ᵥ x = 1 →
      ∃ i : Fin n, ∃ t : ℝ, -a ≤ t ∧ t+3*r ≤ a ∧
        ((∀ s ∈ Icc t (t+3*r), c ≤ (D s *ᵥ x) i) ∨ ∀ s ∈ Icc t (t+3*r), c ≤ -(D s *ᵥ x) i) := by
  let P (S : Set (Fin n → ℝ)) := ∃ a c r : ℝ, 0 < a ∧ 0 < c ∧ 0 < r ∧
    ∀ x ∈ S, windowAt D x a c r
  change P {x | x ⬝ᵥ x = 1}
  refine (compact_unit (n := n)).induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1,1,1,one_pos,one_pos,one_pos,fun _ h => False.elim h⟩
  · intro S T hsub h
    obtain ⟨a,c,r,ha,hc,hr,g⟩ := h
    exact ⟨a,c,r,ha,hc,hr,fun x hx => g x (hsub hx)⟩
  · intro S T hS hT
    obtain ⟨a,c,r,ha,hc,hr,g⟩ := hS
    obtain ⟨b,d,q,hb,hd,hq,k⟩ := hT
    refine ⟨max a b, min c d, min r q, lt_max_of_lt_left ha, lt_min hc hd, lt_min hr hq, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact shrink_window (g x hx) (le_max_left _ _) (min_le_left _ _) (min_le_left _ _)
    · exact shrink_window (k x hx) (le_max_right _ _) (min_le_right _ _) (min_le_right _ _)
  · intro x hx
    have hne : x ≠ 0 := by
      change x ⬝ᵥ x = 1 at hx
      intro hzero
      simp [hzero] at hx
    obtain ⟨t, ht⟩ := hk x hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
    let f : ℝ × (Fin n → ℝ) → ℝ := fun w => (D w.1 *ᵥ w.2) i
    have hf : Continuous f := (continuous_apply i).comp
      ((hD.comp continuous_fst).matrix_mulVec continuous_snd)
    change f (t,x) ≠ 0 at hi
    rcases lt_or_gt_of_ne hi with hn | hp
    · obtain ⟨U, hu, a, c, r, ha, hc, hr, hl, hr', g⟩ :=
        positive_patch (f := fun w => -f w) hf.neg (neg_pos.mpr hn)
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, a, c, r, ha, hc, hr,
        fun y hy => ⟨i, t, hl, hr', Or.inr (g y hy)⟩⟩
    · obtain ⟨U, hu, a, c, r, ha, hc, hr, hl, hr', g⟩ := positive_patch hf hp
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, a, c, r, ha, hc, hr,
        fun y hy => ⟨i, t, hl, hr', Or.inl (g y hy)⟩⟩

end Gravity.Parallel

