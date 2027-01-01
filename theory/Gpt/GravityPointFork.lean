import Gpt.GravityPointSlack

/-!
Arbitrarily long ordered sequences of non-chain intervals have a
short link. The argument works in either time direction. It does
not assume that the full relation is closed, nor even that the
sampled phases are supplied as data.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D B E : ℝ → Mat n} {x y : Record S}

theorem observedOrder.phase (h : observedOrder D x y) : mu x ≤ mu y :=
  Reach.u_le h

theorem observedOrder.eq_on (hh : EqOn D E (Icc (mu x) (mu y))) :
    observedOrder D x y ↔ observedOrder E x y := reach_eq_on hh

theorem Forked.eq_on (h : Forked (observedOrder D) x y)
    (hh : EqOn D E (Icc (mu x) (mu y))) : Forked (observedOrder E) x y := by
  obtain ⟨hr,a,b,ha,ha',hb,hb',h₁,h₂⟩ := h
  have he {z w : Record S} (hl : mu x ≤ mu z) (hu : mu w ≤ mu y) :
      observedOrder D z w ↔ observedOrder E z w :=
    observedOrder.eq_on (hh.mono (Icc_subset_Icc hl hu))
  exact ⟨(observedOrder.eq_on hh).mp hr,a,b,(he le_rfl ha'.phase).mp ha,
    (he ha.phase le_rfl).mp ha',(he le_rfl hb'.phase).mp hb,
    (he hb.phase le_rfl).mp hb',mt (he ha.phase hb'.phase).mpr h₁,
    mt (he hb.phase ha'.phase).mpr h₂⟩

theorem Forked.near_slack (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ U ∈ 𝓝 r, ∀ x y : Record S, mu x ∈ U → mu y ∈ U → Forked (observedOrder D) x y →
      ∃ δ > 0, observedOrder D x (elevate y (-δ)) ∧ observedOrder D (elevate x δ) y := by
  obtain ⟨l,u,E,hr,he,ht,hf,hi⟩ := patch_model hd hs r
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  refine ⟨Ioo l u,Ioo_mem_nhds hr.1 hr.2,?_⟩
  intro x y hx hy h
  have hh : EqOn D E (Icc (mu x) (mu y)) := hi.mono (Icc_subset_Ioo hx.1 hy.2)
  obtain ⟨δ,hδ,h₁,h₂⟩ := (h.eq_on hh).slack he ht hb hf
  exact ⟨δ,hδ,(observedOrder.eq_on (x := x) (y := elevate y (-δ)) hh).mpr h₁,
    (observedOrder.eq_on (x := elevate x δ) (y := y) hh).mpr h₂⟩

def RichBefore {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ z : ℕ → X, (∀ k, R x (z k) ∧ R (z k) y) ∧ ∀ k, Forked R (z k) (z (k+1))

def RichAfter {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ z : ℕ → X, (∀ k, R x (z k) ∧ R (z k) y) ∧ ∀ k, Forked R (z (k+1)) (z k)

theorem RichBefore.allowance (h : RichBefore (observedOrder D) x y)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    ∃ a b δ, 0 < δ ∧ observedOrder D x a ∧ observedOrder D a (elevate b (-δ)) ∧
      observedOrder D b y ∧ mu b < mu y := by
  obtain ⟨z,hz,hk⟩ := h
  have hm : Monotone (fun k => mu (z k)) :=
    monotone_nat_of_le_succ (fun k => (hk k).phase.le)
  have hb : BddAbove (range (fun k => mu (z k))) :=
    ⟨mu y,forall_mem_range.mpr fun k => (hz k).2.phase⟩
  have ht := tendsto_atTop_ciSup hm hb
  obtain ⟨U,hu,hU⟩ := Forked.near_slack (S := S) hd hs (⨆ k, mu (z k))
  have he : ∀ᶠ k in atTop, mu (z k) ∈ U := ht hu
  obtain ⟨k,ha,hb⟩ := (he.and ((tendsto_add_atTop_nat 1).eventually he)).exists
  obtain ⟨δ,hδ,h₁,_⟩ := hU _ _ ha hb (hk k)
  exact ⟨z k,z (k+1),δ,hδ,(hz k).1,h₁,(hz _).2, (hk (k+1)).phase.trans_le (hz _).2.phase⟩

theorem RichAfter.allowance (h : RichAfter (observedOrder D) x y)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    ∃ a b δ, 0 < δ ∧ observedOrder D x a ∧ observedOrder D (elevate a δ) b ∧
      observedOrder D b y ∧ mu x < mu a := by
  obtain ⟨z,hz,hk⟩ := h
  have hm : Antitone (fun k => mu (z k)) :=
    antitone_nat_of_succ_le (fun k => (hk k).phase.le)
  have hb : BddBelow (range (fun k => mu (z k))) :=
    ⟨mu x,forall_mem_range.mpr fun k => (hz k).1.phase⟩
  have ht := tendsto_atTop_ciInf hm hb
  obtain ⟨U,hu,hU⟩ := Forked.near_slack (S := S) hd hs (⨅ k, mu (z k))
  have he : ∀ᶠ k in atTop, mu (z k) ∈ U := ht hu
  obtain ⟨k,ha,hb⟩ := (he.and ((tendsto_add_atTop_nat 1).eventually he)).exists
  obtain ⟨δ,hδ,_,h₁⟩ := hU _ _ hb ha (hk k)
  exact ⟨z (k+1),z k,δ,hδ,(hz _).1,h₁,(hz _).2,(hz _).1.phase.trans_lt (hk (k+1)).phase⟩

end Gravity.Plane
