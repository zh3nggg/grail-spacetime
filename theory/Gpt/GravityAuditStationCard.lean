import Gpt.GravityFlightTransport
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.SetTheory.Cardinal.NatCard

/-!
The transverse markers are the origin and the n coordinate vectors,
with the topology induced from their real coordinate space.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel

variable {n : ℕ}

theorem station_cases (x : Station n) : x = origin n ∨ ∃ i, x = marker i := by
  rcases x.property with h|⟨i,h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨i,Subtype.ext h⟩

theorem marker_ne_origin (i : Fin n) : marker i ≠ origin n := by
  intro h
  have he : basis i = 0 := congrArg Subtype.val h
  have hi := congrFun he i
  simp [basis] at hi

theorem marker_injective (n : ℕ) : Function.Injective (marker (n := n)) := by
  intro i j h
  have he : basis i = basis j := congrArg Subtype.val h
  by_contra hn
  have hi := congrFun he i
  simp [basis,hn] at hi

def station_equiv (n : ℕ) : Option (Fin n) ≃ Station n :=
  Equiv.ofBijective (fun z => Option.elim z (origin n) marker) (by
    constructor
    · intro a b h
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some i => exact (marker_ne_origin i h.symm).elim
      | some i =>
        cases b with
        | none => exact (marker_ne_origin i h).elim
        | some j => exact congrArg some (marker_injective n h)
    · intro x
      rcases station_cases x with rfl|⟨i,rfl⟩
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩)

theorem station_card (n : ℕ) : Nat.card (Station n) = n + 1 := by
  rw [← Nat.card_congr (station_equiv n),Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_fin]

theorem station_discrete (n : ℕ) : DiscreteTopology (Station n) := by
  let : Finite (Station n) := Finite.of_equiv _ (station_equiv n)
  infer_instance

theorem station_disconnected (n : ℕ) : TotallyDisconnectedSpace (Station n) := by
  let := station_discrete n
  infer_instance

theorem station_one_dist (x : Station n) (i : Fin n) :
    ∃ y : Station n, (y.val - x.val) ⬝ᵥ (y.val - x.val) = 1 := by
  rcases station_cases x with rfl|⟨j,rfl⟩
  · refine ⟨marker i,?_⟩
    change (basis i - 0) ⬝ᵥ (basis i - 0) = 1
    rw [sub_zero,basis_dot]
    simp [basis]
  · refine ⟨origin n,?_⟩
    change (0 - basis j) ⬝ᵥ (0 - basis j) = 1
    rw [zero_sub,neg_dotProduct,dotProduct_neg,neg_neg,basis_dot]
    simp [basis]

end Gravity.Plane
