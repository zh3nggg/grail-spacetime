import Gpt.GravityLineVelocity
import Gpt.GravityPointAffine

/-!
Sharp lower bound. If any two sender phases differ, a Jacobi
trajectory runs through both senders. At its terminal point, two
terminal velocities coincide. Thus n+1 senders cannot suffice.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {Y : ℝ → FieldVec n} {L : Set (Sender n)}

theorem FullSites.card_gt (hf : FullSites S) : (n : ENat) < S.encard := by
  by_contra! h
  exact too_few_sites h ((flat_past_injective_iff S).mpr hf)

theorem FullSites.image_injOn {ι : Type*} {A : Set ι} {f : ι → FieldVec n}
    (hf : FullSites (f '' A)) (h : A.encard ≤ ((n+1 : ℕ) : ENat)) : InjOn f A := by
  have he := hf.card_gt
  have hi := encard_image_le f A
  obtain ⟨_,i,hi',ha⟩ := encard_le_coe_iff.mp (hi.trans h)
  obtain ⟨hA,j,hj,hb⟩ := encard_le_coe_iff.mp h
  rw [hi',hj] at hi
  rw [hi'] at he
  have he' : n < i := by exact_mod_cast he
  have hi'' : i ≤ j := by exact_mod_cast hi
  exact hA.injOn_of_encard_image_eq (by rw [hi',hj,show i=j by omega])

theorem Resolving.card_gt (h : Resolving D L b)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hu : BeforePhase L b) : (n : ENat) < L.encard :=
  (((resolving_iff_velocities hd hs ha hu).mp h 0).card_gt).trans_le (encard_image_le _ _)

theorem Resolving.one_time (h : Resolving D L b)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hu : BeforePhase L b) (hc : L.encard ≤ ((n+1 : ℕ) : ENat)) :
    ∃ a < b, ∀ l ∈ L, l.1 = a := by
  have hi (x : FieldVec n) : InjOn (terminalVelocity D b x) L :=
    ((resolving_iff_velocities hd hs ha hu).mp h x).image_injOn hc
  have hn {l r : Sender n} (hl : l ∈ L) (hr : r ∈ L) : ¬ l.1 < r.1 := by
    intro he
    obtain ⟨Y,hy,h₁,h₂⟩ := field_endpoints hd he (ha _ _) l.2 r.2
    have hh : terminalVelocity D b (Y b) l = terminalVelocity D b (Y b) r :=
      (terminal_eq hd ha (hu l hl) hy h₁ rfl).trans
        (terminal_eq hd ha (hu r hr) hy h₂ rfl).symm
    exact he.ne (congrArg Prod.fst (hi _ hl hr hh))
  have hl : L.Nonempty := by
    by_contra! he
    exact zero_ne_one (h 0 0 0 1 (by simp [Reads,he])).2
  obtain ⟨l,hl⟩ := hl
  exact ⟨_,hu l hl,fun r hr => le_antisymm (le_of_not_gt (hn hl hr)) (le_of_not_gt (hn hr hl))⟩

end Gravity.Plane
