import Gpt.GravityFlightRelay

/-! Synchronizing all labelled vertical fibers using reachability alone.
No continuity or orientation is imposed on the supplied permutations.
The set of stations can be arbitrary and nonempty. -/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

def stations (n : ℕ) : Set (FieldVec n) :=
  {x | x = 0 ∨ ∃ i : Fin n, x = basis i}

theorem zero_station (n : ℕ) : 0 ∈ stations n := Or.inl rfl

theorem basis_station {n : ℕ} (i : Fin n) : basis i ∈ stations n := Or.inr ⟨i,rfl⟩

theorem stations_nonempty (n : ℕ) : (stations n).Nonempty := ⟨0,zero_station n⟩

def FiberMatch {n : ℕ} (S : Set (FieldVec n)) (D E : ℝ → Mat n)
    (P : ↥S → ℝ ≃ ℝ) (W : ↥S → ℝ → ℝ ≃ ℝ) : Prop :=
  ∀ (x y : ↥S) (s t v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
    Reach (g E) (co (P x s) (W x s v) x) (co (P y t) (W y t w) y)

variable {n : ℕ} {S : Set (FieldVec n)} {D E B C : ℝ → Mat n}
  {P : ↥S → ℝ ≃ ℝ} {W : ↥S → ℝ → ℝ ≃ ℝ}

theorem vertical_iff (hd : Continuous D) (hb : WholeBeam B D)
    (x : FieldVec n) (s v w : ℝ) :
    Reach (g D) (co s v x) (co s w x) ↔ v ≤ w := by
  rw [reach_equal_u (p := co s v x) (q := co s w x) hd hb rfl]
  simp [trans_co,co]

theorem fibers_connect (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (x y : ↥S) (s t : ℝ) :
    (∃ v w : ℝ, Reach (g D) (co s v x) (co t w y)) ↔ s < t ∨ (x = y ∧ s = t) := by
  constructor
  · rintro ⟨v,w,hr⟩
    have hu : s ≤ t := hr.u_le
    rcases hu.eq_or_lt with he|hl
    · exact Or.inr ⟨Subtype.ext ((reach_equal_u hd hb he).mp hr).1,he⟩
    · exact Or.inl hl
  · rintro (hl|⟨rfl,rfl⟩)
    · exact ⟨0,flight (Reach (g D)) s t x y,
        (flight_iff hd hb ha hl x y _ _).mpr (by rw [sub_zero])⟩
    · exact ⟨0,0,(vertical_iff hd hb x s 0 0).mpr le_rfl⟩

theorem FiberMatch.ordered (h : FiberMatch S D E P W) (hn : S.Nonempty)
    (hd : Continuous D) (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (he : Continuous E) (hc : WholeBeam C E) (hf : ∀ a b, ¬ Conjugate E a b) :
    ∃ (φ : ℝ ≃o ℝ) (A : ↥S → ℝ → ℝ ≃o ℝ),
      (∀ x s, P x s = φ s) ∧ (∀ x s v, W x s v = A x s v) ∧
      ∀ (x y : ↥S) (s t v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
        Reach (g E) (co (φ s) (A x s v) x) (co (φ t) (A y t w) y) := by
  have hw (x : ↥S) (s v w : ℝ) : W x s v ≤ W x s w ↔ v ≤ w := by
    rw [← vertical_iff he hc x (P x s),← vertical_iff hd hb x s]
    exact (h x x s s v w).symm
  have ht (x y : ↥S) (s t : ℝ) :
      (s < t ∨ (x = y ∧ s = t)) ↔
      P x s < P y t ∨ (x = y ∧ P x s = P y t) := by
    rw [← fibers_connect hd hb ha x y s t,← fibers_connect he hc hf x y (P x s) (P y t)]
    constructor
    · rintro ⟨v,w,hr⟩
      exact ⟨_,_,(h x y s t v w).mp hr⟩
    · rintro ⟨v,w,hr⟩
      obtain ⟨v,rfl⟩ := (W x s).surjective v
      obtain ⟨w,rfl⟩ := (W y t).surjective w
      exact ⟨v,w,(h x y s t v w).mpr hr⟩
  have hu (x : ↥S) (s t : ℝ) : P x s ≤ P x t ↔ s ≤ t := by
    simpa only [eq_self,true_and,← le_iff_lt_or_eq] using (ht x x s t).symm
  have hy (x y : ↥S) (s : ℝ) : P x s ≤ P y s := by
    by_cases hxy : y = x
    · rw [hxy]
    · exact le_of_not_gt fun hr => ((ht y x s s).mpr (Or.inl hr)).elim
        (lt_irrefl _) (fun hh => hxy hh.1)
  obtain ⟨z,hz⟩ := hn
  let z' : ↥S := ⟨z,hz⟩
  let φ : ℝ ≃o ℝ := ⟨P z',fun {s t} => hu z' s t⟩
  let A (x : ↥S) (s : ℝ) : ℝ ≃o ℝ := ⟨W x s,fun {v w} => hw x s v w⟩
  have hp (x : ↥S) (s : ℝ) : P x s = φ s := le_antisymm (hy x z' s) (hy z' x s)
  refine ⟨φ,A,hp,fun _ _ _ => rfl,?_⟩
  intro x y s t v w
  rw [← hp x s,← hp y t]
  exact h x y s t v w

end Gravity.Plane
