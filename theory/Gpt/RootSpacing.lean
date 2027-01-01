import Gpt.RootBurst
import Gpt.RootEndpoint

/-! No uniformly bounded number of summably small windows in each
unit cell can cover all these diagonal pairs, even on a tail. -/
noncomputable section
namespace Gravity
open Filter Set Topology

variable {K J : ℕ}

lemma Grid.eventually_short (g : Grid K) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ j, g.right n j - g.left n j < d :=
  eventually_all.mpr fun j => (g.small j).tendsto_atTop_zero.eventually (gt_mem_nhds hd)

lemma Grid.locate (g : Grid K) {x : ℝ} {n : ℕ}
    (hx : x ∈ Ioo (n:ℝ) (n+1)) (h : g.hits x) :
    ∃ j, x ∈ Icc (g.left n j) (g.right n j) := by
  obtain ⟨m,j,hm⟩ := h
  have he : n = m := by
    rcases lt_trichotomy n m with hn | hn | hn
    · have hh : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
      exact False.elim (hx.2.not_ge ((hh.trans (g.lower m j)).trans hm.1))
    · exact hn
    · have hh : (m:ℝ)+1 ≤ n := by exact_mod_cast hn
      exact False.elim (hx.1.not_ge ((hm.2.trans (g.upper m j)).trans hh))
  exact ⟨j,he.symm ▸ hm⟩

namespace Burst

theorem no_thin (s : ℝ) : ¬ ThinStrip (Tail schedule s) := by
  rintro ⟨K,J,g,h,hcov⟩
  let k := K + J
  let d : ℝ := 1/((k:ℝ)+2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt s
  obtain ⟨n,⟨⟨hn,hk⟩,hg⟩,hh⟩ := (((eventually_ge_atTop m).and
    (eventually_ge_atTop k)).and (g.eventually_short hd) |>.and (h.eventually_short hd)).exists
  let L : Fin K ⊕ Fin J → ℝ := Sum.elim (g.left n) (h.left n)
  let R : Fin K ⊕ Fin J → ℝ := Sum.elim (g.right n) (h.right n)
  have small (i) : R i - L i < d := by
    cases i with
    | inl i => exact hg i
    | inr i => exact hh i
  have hit (i : Fin (k+1)) : ∃ t, mark n k i ∈ Icc (L t) (R t) := by
    have ha := inside n k i
    have ht := ((hm.trans_le (Nat.cast_le.mpr hn)).trans ha.1).le
    rcases hcov _ _ ⟨⟨member hk i,rfl⟩,ht,ht⟩ with e|e
    · obtain ⟨j,hj⟩ := g.locate ha e
      exact ⟨Sum.inl j,hj⟩
    · obtain ⟨j,hj⟩ := h.locate ha e
      exact ⟨Sum.inr j,hj⟩
  choose t ht using hit
  have sep (i j) (hij : i < j) : t i ≠ t j := by
    intro heq
    have hl := (ht i).1
    rw [heq] at hl
    have hv : d ≤ mark n k j - mark n k i := spaced n k i j hij
    linarith [small (t j),(ht j).2]
  have hi : Function.Injective t := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun h' => sep j i h' h.symm)
      (le_of_not_gt fun h' => sep i j h' h)
  have e := Fintype.card_le_of_injective t hi
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at e
  exact Nat.not_succ_le_self _ e

theorem strict {m : ℝ} (hm : 0 < m) :
    DetectsL1 m schedule ∧ ¬ Detects m schedule :=
  ⟨detectsL1_of_no_thin no_thin,fails hm⟩

theorem strict_matrix {n : ℕ} (hn : 0 < n) :
    Parallel.FixedWindowL1 n schedule ∧ ¬ Parallel.Universal n schedule := by
  refine ⟨Parallel.fixed_windowL1 hn no_thin,?_⟩
  intro h
  exact fails (show 0 < (1:ℝ) by norm_num)
    (detects_of_no_strip ((Parallel.universal_iff hn).mp h))

#print axioms strict
#print axioms strict_matrix
end Burst
end Gravity
