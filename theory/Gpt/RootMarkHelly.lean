import Gpt.RootMarkBreak

/-!
For every even N ≥ 2 the given N+1 marks form a minimal obstruction.
A finite nonempty family, with possible repetitions, is realizable
if and only if it misses at least one of the N+1 labels.
-/
noncomputable section
namespace Gravity.Windows.Widths.Chain
open Set
open Triple (observation)
variable {ι : Type*} {N i j k : ℕ} {a : ι → ℕ}

theorem ordered (hi : i ≤ N) (hj : j ≤ N) : X N i < X N j ↔ i < j := by
  constructor
  · intro h
    rcases lt_trichotomy i j with ht|ht|ht
    · exact ht
    · subst j
      exact False.elim (lt_irrefl _ h)
    · linarith [spacing ht hi]
  exact fun h => by linarith [spacing h hj]

theorem feasible (h : 2 ≤ N) (he : N%2 = 0) (ha : ∀ t, a t ≤ N)
    (hk : k≤N) (gap : ∀ t, a t ≠ k) :
    observation.Tangent (X N ∘ a) (Y N ∘ a) (slope k ∘ a) := by
  refine ⟨fun i => slope_range k (a i),?_,?_⟩
  · intro i j hh
    simp only [Function.comp_apply] at hh ⊢
    have hc : a i = a j := by
      exact le_antisymm
        (le_of_not_gt fun h' => (ordered (ha j) (ha i)).mpr h' |>.ne hh.symm)
        (le_of_not_gt fun h' => (ordered (ha i) (ha j)).mpr h' |>.ne hh)
    rw [hc]
    exact ⟨rfl,rfl⟩
  · intro i j hh
    exact after_cut h he hk ((ordered (ha j) (ha i)).mp hh) (ha i) (gap j) (gap i)

def Possible (N : ℕ) (a : ι → ℕ) :=
  observation.allLong.Records (scale N) (radius N) (X N ∘ a) (Y N ∘ a)

theorem possible_iff [Finite ι] [Nonempty ι]
    (h : 2 ≤ N) (he : N%2 = 0) (ha : ∀ t, a t ≤ N) :
    Possible N a ↔ ¬ Full N a := by
  constructor
  · intro p hf
    obtain ⟨_,hv⟩ := Records.paint (W:=observation) p (scale_pos N) (span N)
      (fun i => inside (ha i))
    exact impossible h he hf hv
  intro hf
  unfold Full at hf
  push Not at hf
  obtain ⟨k,hk,hgap⟩ := hf
  exact Records.of_smooth (scale_pos N) (by change observation.L ≤ 2*radius N; linarith [span N,observation.pos]) (slight N)
    (fun i => Ioo_subset_Icc_self (inside (ha i))) (feasible h he ha hk hgap).realize

theorem minimal (h : 2 ≤ N) (he : N%2 = 0) :
    (¬ Possible N (fun t : Fin (N+1) => t.val)) ∧
    ∀ (k : ℕ), k ≤ N → Possible N (fun t : {i : Fin (N+1) // i.val ≠ k} => t.val.val) := by
  have ha (t : Fin (N+1)) : t.val ≤ N := Nat.le_of_lt_succ t.isLt
  constructor
  · rw [possible_iff h he ha,not_not]
    exact fun i hi => ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
  intro k hk
  let a := fun t : {i : Fin (N+1) // i.val ≠ k} => t.val.val
  have : Nonempty {i : Fin (N+1) // i.val ≠ k} := by
    by_cases hz : k=0
    · exact ⟨⟨⟨1,by omega⟩,show 1≠k by omega⟩⟩
    exact ⟨⟨⟨0,by omega⟩,show 0≠k by omega⟩⟩
  rw [possible_iff h he (a:=a) (fun t => ha t.val)]
  intro hf
  obtain ⟨t,ht⟩ := hf k hk
  exact t.property ht

#print axioms possible_iff
#print axioms minimal
end Gravity.Windows.Widths.Chain
