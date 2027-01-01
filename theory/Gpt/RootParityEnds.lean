import Gpt.RootMarkSpan

/-!
The endpoint tolerances force a common painted slope. Thus the
two-point tests suffice even on the boundary of the attainable set.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set

variable {W : Widths} {R α : ℝ}

private theorem high_range (W : Widths) : W.Slopes (1+W.e) :=
  ⟨by linarith [W.lo], by linarith [W.lo], le_rfl⟩

private theorem fixed_paint {ι : Type*} (e : W.e = 0 ∨ W.e = 1)
    (b : ι → Bool) (i : ι) (h : W.Slopes (W.paint b i)) :
    W.paint b i = 1+W.e := by
  have hp := h.1
  by_cases hb : b i = true
  · rcases e with h0 | h1
    · simp [paint,h0]
    · simp [paint,h1,hb] at hp
  · simp [paint,hb]

private theorem endpoint_upper (e : W.e = 0 ∨ W.e = 1)
    (ha : 0 < α) (hR : 3*W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2) :
    W.WitnessSize α R 2 := by
  intro n hn X Y hx bad
  let inst : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra! h
  have pair (i j : Fin n) :
      W.Tangent (fun k : ↥({i,j} : Finset (Fin n)) => X k)
        (fun k => Y k) (fun _ => 1+W.e) := by
    let s : Finset (Fin n) := {i,j}
    have hc : s.card ≤ 2 := by
      simpa using Finset.card_insert_le i ({j} : Finset (Fin n))
    obtain ⟨b, hb⟩ := Records.paint (W := W)
      (h s ⟨i, by simp [s]⟩ hc) ha hR (fun k => hx k)
    have he : W.paint b = fun _ => 1+W.e :=
      funext fun k => fixed_paint e b k (hb.range k)
    rw [he] at hb
    exact hb
  apply bad
  apply (exact_iff ha hR hs hx).mpr
  refine ⟨fun _ => false, fun _ => high_range W, ?_, ?_⟩
  · intro i j he
    exact (pair i j).same ⟨i, by simp⟩ ⟨j, by simp⟩ he
  · intro i j hij
    exact (pair i j).contact ⟨i, by simp⟩ ⟨j, by simp⟩ hij

/-- Two distinct readings at the same position conflict, although
each singleton by itself can be realised. -/
theorem two_le_witness_size (ha : 0 < α) (hR : 3*W.L ≤ 2*R)
    (hs : (1+W.e)*α*R^2 < 2) {k : ℕ} (p : W.WitnessSize α R k) :
    2 ≤ k := by
  let X : Fin 2 → ℝ := fun _ => 0
  let Y : Fin 2 → ℝ := fun i => (i.val : ℝ)
  have hx (i : Fin 2) : X i ∈ Ioo (-R) R := by
    change -R < (0 : ℝ) ∧ (0 : ℝ) < R
    constructor <;> linarith [W.pos]
  have bad : ¬ W.allLong.Records α R X Y := by
    intro h
    obtain ⟨_, hb⟩ := Records.paint (W := W) h ha hR hx
    have := (hb.same 0 1 rfl).1
    norm_num [Y] at this
  obtain ⟨s, hn, hc, hbad⟩ := p 2 (by decide) X Y hx bad
  by_contra! h
  have inst : Nonempty ↥s := hn.to_subtype
  apply hbad
  apply (exact_iff (X := fun i : ↥s => X i) (Y := fun i : ↥s => Y i) ha hR hs (fun i => hx i)).mpr
  refine ⟨fun _ => false, fun _ => high_range W, ?_, ?_⟩
  · intro i j _
    have hij := Finset.card_le_one.mp (show s.card ≤ 1 by omega) _ i.property _ j.property
    exact ⟨congrArg Y hij, rfl⟩
  · intro i j hij
    exact False.elim (lt_irrefl (0 : ℝ) hij)

/-- For zero or unit tolerance the least witness size is exactly two. -/
theorem endpoint_witness_size (e : W.e = 0 ∨ W.e = 1)
    (ha : 0 < α) (hR : 3*W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2) :
    IsLeast {k | W.WitnessSize α R k} 2 :=
  ⟨endpoint_upper e ha hR hs, fun _ h => two_le_witness_size ha hR hs h⟩

#print axioms two_le_witness_size
#print axioms endpoint_witness_size
end Gravity.Windows.Widths

