import Gpt.GravityPointExtension
import Gpt.GravityPointPast

/-!
The extension is unique even against arbitrary functions tested
only on the future of each sampled source. No continuity, injectivity
or preservation of the order on pairs of unsampled events has to be
imposed on a competing function.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n m : ℕ} {S : Set (FieldVec n)} {T : Set (FieldVec m)}
  {D : ℝ → Mat n} {E : ℝ → Mat m} {F : Record S ≃ Record T}

def SourceMatch (D : ℝ → Mat n) (E : ℝ → Mat m) (F : Record S ≃ Record T)
    (I : Point n → Point m) : Prop :=
  ∀ x p, Reach (g D) (event x) p ↔ Reach (g E) (event (F x)) (I p)

theorem SourceMatch.unique {I J : Point n → Point m} (h : SourceMatch D E F I)
    (k : SourceMatch D E F J) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : FullSites T) :
    I = J := by
  funext p
  apply past_separates he ht hf
  ext y
  obtain ⟨x,rfl⟩ := F.surjective y
  exact (h x p).symm.trans (k x p)

variable {H : ℝ → Mat n} {U : Record (stations n) ≃ Record (stations n)}
  {I : Point n ≃ Point n} {L : Point n →L[ℝ] Point n}

theorem ExtendsOrder.source (h : ExtendsOrder D H U I L) :
    SourceMatch D H U I := by
  intro x p
  rw [h.2.2.2.2.2,h.1]

theorem ExtendsOrder.unique (h : ExtendsOrder D H U I L)
    (he : Continuous H) (ht : ∀ t, (H t).IsSymm) {J : Point n → Point n}
    (hj : SourceMatch D H U J) : J = I :=
  hj.unique h.source he ht (standard_full n)

theorem unique_order_extension (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous H) (ht : ∀ t, (H t).IsSymm) :
    OrderMatch D H U ↔ ∃ (I : Point n ≃ Point n) (L : Point n →L[ℝ] Point n),
      ExtendsOrder D H U I L ∧ SourceMatch D H U I ∧
        ∀ J : Point n → Point n, SourceMatch D H U J → J = I := by
  constructor
  · intro h
    obtain ⟨I,L,hi⟩ := (order_extension_iff i hd hs he ht).mp h
    exact ⟨I,L,hi,hi.source,fun _ hj => hi.unique he ht hj⟩
  · rintro ⟨I,L,hi,_⟩
    exact (order_extension_iff i hd hs he ht).mpr ⟨I,L,hi⟩

theorem unlabelled_classification (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous H) (ht : ∀ t, (H t).IsSymm) :
    OrderMatch D H U ↔
      (∃ (σ : Station n ≃ Station n) (Q : Mat n) (a : FieldVec n) (c d b : ℝ),
        Qᵀ * Q = 1 ∧ SitePlacement σ Q a ∧ (∀ t, H t *ᵥ a = 0) ∧ 0 < c ∧
        ((D = changeClock c d (inFrame Q H) ∧
          ∀ x s v, U (x,s,v) = (σ x,c*s+d,c⁻¹*v+b)) ∨
         (D = 0 ∧ H = 0 ∧ ∀ x s v, U (x,s,v) = (σ x,c*v+d,c⁻¹*s+b)))) ∧
      (∃ (I : Point n ≃ Point n) (L : Point n →L[ℝ] Point n),
        ExtendsOrder D H U I L ∧ SourceMatch D H U I ∧
          ∀ J : Point n → Point n, SourceMatch D H U J → J = I) := by
  rw [← order_rigidity i hd hs he ht,← unique_order_extension i hd hs he ht,and_self]

end Gravity.Plane
