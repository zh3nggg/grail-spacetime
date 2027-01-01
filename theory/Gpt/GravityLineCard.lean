import Gpt.GravityLinePair
import Gpt.GravityPointRows

/-!
Sharp finite sender counts at a fixed receiving phase.
With one standard station omitted the count is n+2 whenever
recovery is possible, with no restriction on the earlier phase
of the first n senders. A sender comprises an entire null line.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {L : Set (Sender n)}

theorem omitted_card_le (j : Fin n) : (omitSite j).encard ≤ (n : ENat) := by
  let f (i : Fin n) : FieldVec n := if i=j then 0 else basis i
  have hh : omitSite j ⊆ f '' Set.univ := by
    rintro x (rfl|⟨i,hi,rfl⟩)
    · exact ⟨j,mem_univ _,by simp [f]⟩
    · exact ⟨i,mem_univ _,by simp [f,hi]⟩
  apply (encard_le_encard hh).trans
  exact (encard_image_le f _).trans (by simp)

theorem twoLaunch.card_le (h : S.encard ≤ (n : ENat)) (a c : ℝ) (s : FieldVec n) :
    (twoLaunch S a c s).encard ≤ ((n+2 : ℕ) : ENat) := by
  have hh : (launch a S).encard ≤ n := (encard_image_le _ _).trans h
  have he : ({(c,0),(c,s)} : Set (Sender n)).encard ≤ 2 := by
    by_cases h₀ : s = 0
    · subst s
      simp
    rw [encard_pair (fun he => h₀ (congrArg Prod.snd he.symm))]
  have hi := (encard_union_le (launch a S) {(c,0),(c,s)}).trans (add_le_add hh he)
  simpa only [twoLaunch,Nat.cast_add,Nat.cast_ofNat] using hi

theorem twoLaunch.card_eq (hf : HyperplaneSites S e) (h : S.encard ≤ (n : ENat))
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (hcb : c < b) (hz : z ∈ S) (hr : Resolving D (twoLaunch S a c z) b) :
    (twoLaunch S a c z).encard = ((n+2 : ℕ) : ENat) := by
  have hl := hf.minimum hd hs ha (before_two hab hcb) (from_two hf.1 hz) hr
  obtain ⟨_,i,hi,hu⟩ := encard_le_coe_iff.mp (twoLaunch.card_le h a c z)
  rw [hi] at hl ⊢
  have he : n+1 < i := by exact_mod_cast hl
  rw [show i = n+2 by omega]

theorem omitted_optimum (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (j : Fin n) (hab : a < b) :
    (∃ t < b, ∃ i, i ≠ j ∧ D t i j ≠ 0) ↔
      ∃ c < b, c ≠ a ∧ ∃ i, i ≠ j ∧
        (twoLaunch (omitSite j) a c (basis i)).encard = ((n+2 : ℕ) : ENat) ∧
        Resolving D (twoLaunch (omitSite j) a c (basis i)) b := by
  have hf := omit_hyperplane j
  rw [← omitted_phase_iff hd hs ha j b,second_phase_iff hf hd hs ha hab]
  constructor
  · rintro ⟨c,hc,he,s,hs',hn,hr⟩
    rcases hs' with h|⟨i,hi,rfl⟩
    · exact (hn h).elim
    exact ⟨c,hc,he,i,hi,twoLaunch.card_eq hf (omitted_card_le j)
      hd hs ha hab hc (Or.inr ⟨i,hi,rfl⟩) hr,hr⟩
  · rintro ⟨c,hc,he,i,hi,_,hr⟩
    exact ⟨c,hc,he,basis i,Or.inr ⟨i,hi,rfl⟩,
      fun h => marker_ne_origin i (Subtype.ext h),hr⟩

theorem four_senders {D : ℝ → Mat 2} (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) :
    (∃ t < b, D t 0 1 ≠ 0) ↔
      ∃ c < b, c ≠ a ∧ (twoLaunch twoSites a c (basis 0)).encard = 4 ∧
        Resolving D (twoLaunch twoSites a c (basis 0)) b := by
  rw [← two_sites_iff hd hs ha b,twoSites_eq,omitted_phase_iff hd hs ha,
    omitted_optimum hd hs ha _ hab]
  constructor
  · rintro ⟨c,hc,he,i,hi,hh,hr⟩
    have hi' : i = 0 := by omega
    subst i
    exact ⟨c,hc,he,by norm_num at hh; exact hh,hr⟩
  · rintro ⟨c,hc,he,hh,hr⟩
    exact ⟨c,hc,he,0,by decide,by norm_num; exact hh,hr⟩

theorem three_insufficient {D : ℝ → Mat 2} {L : Set (Sender 2)}
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hu : BeforePhase L b) (hi : FromSites L twoSites) (hc : L.encard ≤ 3) :
    ¬ Resolving D L b := by
  rw [twoSites_eq] at hi
  intro h
  have hh := (omit_hyperplane 1).minimum hd hs ha hu hi h
  norm_num at hh
  exact hh.not_ge hc

end Gravity.Plane
