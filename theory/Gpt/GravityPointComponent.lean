import Gpt.GravityPointSheets

/-!
The transverse sampling space is itself recoverable up to a
homeomorphism when the sites are totally disconnected. Even for
infinite sets, continuity of the site permutation follows from
the event order. Its value and all within-sheet maps are forced.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {S : Set (FieldVec n)} {T : Set (FieldVec m)}
  {D : ℝ → Mat n} {E : ℝ → Mat m} {F : Record S ≃ Record T}

theorem imageStation_cont (hf : Continuous F) : Continuous (imageStation F) :=
  (hf.comp (continuous_id.prodMk continuous_const)).fst

theorem imageStation_eq {σ : ↥S → ↥T} {A : ↥S → Label → Label}
    (h : ∀ x p, F (x,p) = (σ x,A x p)) : imageStation F = σ := by
  funext x
  exact congrArg Prod.fst (h x (0,0))

theorem stations_forced {σ τ : ↥S → ↥T} {A B : ↥S → Label → Label}
    (h : ∀ x p, F (x,p) = (σ x,A x p)) (k : ∀ x p, F (x,p) = (τ x,B x p)) :
    σ = τ ∧ A = B := by
  refine ⟨(imageStation_eq h).symm.trans (imageStation_eq k),?_⟩
  funext x p
  exact congrArg Prod.snd ((h x p).symm.trans (k x p))

theorem OrderMatch.sites [TotallyDisconnectedSpace S] [TotallyDisconnectedSpace T]
    (h : OrderMatch D E F) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ (σ : ↥S ≃ₜ ↥T) (A : ↥S → Label ≃ₜ Label),
      (∀ x p, F (x,p) = (σ x,A x p)) ∧ Permuted D E σ.toEquiv A := by
  obtain ⟨σ,A,hr,hp⟩ := h.sheets hd hs he ht
  have hc : Continuous σ := by
    have hh := imageStation_cont (h.continuous hd hs he ht)
    rwa [imageStation_eq (σ := σ) (A := fun x => A x) hr] at hh
  have hr' (x : ↥T) (p : Label) : F.symm (x,p) = (σ.symm x,(A (σ.symm x)).symm p) := by
    apply F.symm_apply_eq.mpr
    rw [hr,σ.apply_symm_apply,Homeomorph.apply_symm_apply]
  have hc' : Continuous σ.symm := by
    have hh := imageStation_cont (h.symm.continuous he ht hd hs)
    rwa [imageStation_eq (σ := σ.symm) (A := fun x => (A (σ.symm x)).symm) hr'] at hh
  exact ⟨⟨σ,hc,hc'⟩,A,hr,hp⟩

end Gravity.Plane
