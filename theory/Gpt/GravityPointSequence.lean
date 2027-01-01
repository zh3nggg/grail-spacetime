import Gpt.GravityPointTimelike

/-!
Test sequences approaching an event from each side. Their only
essential data are incidence and comparisons in the sampled set.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

section
variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
  {F : X → Y} {p q : X}

theorem Forked.map (h : Forked R p q) (e : ∀ a b, R a b ↔ S (F a) (F b)) :
    Forked S (F p) (F q) := by
  obtain ⟨hp,a,b,ha,ha',hb,hb',h₁,h₂⟩ := h
  exact ⟨(e _ _).mp hp,F a,F b,(e _ _).mp ha,(e _ _).mp ha',(e _ _).mp hb,(e _ _).mp hb',
    mt (e _ _).mpr h₁,mt (e _ _).mpr h₂⟩

theorem RichBefore.map (h : RichBefore R p q) (e : ∀ a b, R a b ↔ S (F a) (F b)) :
    RichBefore S (F p) (F q) := by
  obtain ⟨z,hz,hk⟩ := h
  exact ⟨F ∘ z,fun k => ⟨(e _ _).mp (hz k).1,(e _ _).mp (hz k).2⟩,fun k => (hk k).map e⟩

theorem RichAfter.map (h : RichAfter R p q) (e : ∀ a b, R a b ↔ S (F a) (F b)) :
    RichAfter S (F p) (F q) := by
  obtain ⟨z,hz,hk⟩ := h
  exact ⟨F ∘ z,fun k => ⟨(e _ _).mp (hz k).1,(e _ _).mp (hz k).2⟩,fun k => (hk k).map e⟩

theorem rich_line {p q : ℝ} (h : p < q) (L : ℝ → X)
    (hl : ∀ a b, p ≤ a → a < b → b ≤ q → Forked R (L a) (L b)) :
    RichBefore R (L p) (L q) ∧ RichAfter R (L p) (L q) := by
  let z : ℕ → ℝ := Nat.rec ((p+q)/2) (fun _ x => (x+q)/2)
  have hz (k : ℕ) : p < z k ∧ z k < q := by
    induction k with
    | zero => change p < (p+q)/2 ∧ (p+q)/2 < q; constructor <;> linarith
    | succ k ih =>
      change p < (z k+q)/2 ∧ (z k+q)/2 < q
      constructor <;> linarith [ih.1,ih.2]
  have hs (k : ℕ) : z k < z (k+1) := by
    change z k < (z k+q)/2
    linarith [(hz k).2]
  constructor
  · exact ⟨L ∘ z,fun k => ⟨(hl _ _ le_rfl (hz k).1 (hz k).2.le).1,
      (hl _ _ (hz k).1.le (hz k).2 le_rfl).1⟩,
      fun k => hl _ _ (hz k).1.le (hs k) (hz (k+1)).2.le⟩
  · refine ⟨fun k => L (p+q-z k),?_,?_⟩
    · intro k
      have ht := hz k
      exact ⟨(hl _ _ le_rfl (by linarith [ht.2]) (by linarith [ht.1])).1,
        (hl _ _ (by linarith [ht.2]) (by linarith [ht.1]) le_rfl).1⟩
    · intro k
      exact hl _ _ (by linarith [(hz (k+1)).2]) (by linarith [hs k]) (by linarith [(hz k).1])

end

variable {n : ℕ} {S : Set (FieldVec n)} {D : ℝ → Mat n} {l r M : ℝ} {x : Record S}

theorem rich_around (hl : l < mu x) (hr : mu x < r)
    (hf : ∀ a b, l < a → a < b → b < r →
      Forked (observedOrder D) (fixedLine x M a) (fixedLine x M b)) :
    (∀ᶠ s in 𝓝[<] (mu x), RichBefore (observedOrder D) (fixedLine x M s) x) ∧
    (∀ᶠ t in 𝓝[>] (mu x), RichAfter (observedOrder D) x (fixedLine x M t)) := by
  constructor
  · have hs : ∀ᶠ s in 𝓝[<] (mu x), s < mu x := self_mem_nhdsWithin
    filter_upwards [hs,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)] with s hst hu
    have hh := (rich_line hst (fixedLine x M)
      (fun a b ha hab hb => hf a b (lt_of_lt_of_le hu ha) hab (hb.trans_lt hr))).1
    rwa [fixedLine_self] at hh
  · have ht : ∀ᶠ t in 𝓝[>] (mu x), mu x < t := self_mem_nhdsWithin
    filter_upwards [ht,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t hst hu
    have hh := (rich_line hst (fixedLine x M)
      (fun a b ha hab hb => hf a b (hl.trans_le ha) hab (lt_of_le_of_lt hb hu))).2
    rwa [fixedLine_self] at hh

end Gravity.Plane
