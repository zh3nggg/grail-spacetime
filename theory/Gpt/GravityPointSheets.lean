import Gpt.GravityPointTopology
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
When the two sets of transverse sites are totally disconnected,
the sheets are exactly the connected components of the observations.
Their permutation is inferred from the relation. This covers finite,
countable totally disconnected, and Cantor sets alike.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {S : Set (FieldVec n)} {T : Set (FieldVec m)}
  {D : ℝ → Mat n} {E : ℝ → Mat m} {F : Record S ≃ Record T}

def imageStation (F : Record S ≃ Record T) (x : ↥S) : ↥T := (F (x,(0,0))).1

theorem same_station [TotallyDisconnectedSpace T] (hf : Continuous F)
    (x : ↥S) (p : Label) : (F (x,p)).1 = imageStation F x := by
  let f (z : Label) := (F (x,z)).1
  have hc : Continuous f := (hf.comp (continuous_const.prodMk continuous_id)).fst
  exact (isPreconnected_range hc).subsingleton (mem_range_self p) (mem_range_self (0,0))

theorem imageStation_left [TotallyDisconnectedSpace S] (hf : Continuous F.symm) (x : ↥S) :
    imageStation F.symm (imageStation F x) = x := by
  have hh := same_station hf (F (x,(0,0))).1 (F (x,(0,0))).2
  rw [Prod.mk.eta,F.symm_apply_apply] at hh
  exact hh.symm

def Permuted (D : ℝ → Mat n) (E : ℝ → Mat m) (σ : ↥S ≃ ↥T) (A : ↥S → Label ≃ₜ Label) : Prop :=
  ∀ (x y : ↥S) (p q : Label), Reach (g D) (atLabel x p) (atLabel y q) ↔
    Reach (g E) (atLabel (σ x) (A x p)) (atLabel (σ y) (A y q))

theorem OrderMatch.sheets [TotallyDisconnectedSpace S] [TotallyDisconnectedSpace T]
    (h : OrderMatch D E F) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ (σ : ↥S ≃ ↥T) (A : ↥S → Label ≃ₜ Label),
      (∀ x p, F (x,p) = (σ x,A x p)) ∧ Permuted D E σ A := by
  have hf := h.continuous hd hs he ht
  have hg := h.symm.continuous he ht hd hs
  let σ : ↥S ≃ ↥T := ⟨imageStation F,imageStation F.symm,imageStation_left hg,
    imageStation_left (F := F.symm) hf⟩
  let f (x : ↥S) (p : Label) := (F (x,p)).2
  let g (x : ↥S) (p : Label) := (F.symm (σ x,p)).2
  have h₁ (x : ↥S) (p : Label) : F (x,p) = (σ x,f x p) :=
    Prod.ext (same_station hf _ _) rfl
  have h₂ (x : ↥S) (p : Label) : F.symm (σ x,p) = (x,g x p) :=
    Prod.ext ((same_station hg _ _).trans (σ.symm_apply_apply _)) rfl
  have hi (x : ↥S) : Function.LeftInverse (g x) (f x) := by
    intro p
    have hh := F.symm_apply_apply (x,p)
    rw [h₁,h₂] at hh
    exact congrArg Prod.snd hh
  have hj (x : ↥S) : Function.RightInverse (g x) (f x) := by
    intro p
    have hh := F.apply_symm_apply (σ x,p)
    rw [h₂,h₁] at hh
    exact congrArg Prod.snd hh
  let A (x : ↥S) : Label ≃ₜ Label := {
    toEquiv := ⟨f x,g x,hi x,hj x⟩
    continuous_toFun := (hf.comp (continuous_const.prodMk continuous_id)).snd
    continuous_invFun := (hg.comp (continuous_const.prodMk continuous_id)).snd }
  refine ⟨σ,A,h₁,?_⟩
  intro x y p q
  have hh := h (x,p) (y,q)
  rw [h₁,h₁] at hh
  exact hh

end Gravity.Plane
