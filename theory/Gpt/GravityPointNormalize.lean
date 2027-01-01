import Gpt.GravityPointGram
import Gpt.GravityPointFrame
import Gpt.GravityPointCommon
import Gpt.GravityPointComponent
import Gpt.GravitySheetExtension

/-!
Normalize the unknown permutation of sample sheets. The image
of the origin is in every tidal kernel. After its translation
to zero the measured marker positions are orthonormal, including
the branch in which the source coordinates were interchanged.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {φ ψ : ℝ ≃o ℝ}
  {V : Station n → FieldVec m} {A : SheetMap n}

theorem Alignment.placed (h : Alignment D E (fun x : Station n => x.val) V A)
    (hv : V (origin n) = 0) (hj : Function.Injective V) (hu : ∃ x, V x ⬝ᵥ V x = 1)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    (placedFrame V)ᵀ * placedFrame V = 1 := by
  obtain ⟨φ,ψ,hp|hp⟩ := (h.anchor (o := origin n) rfl hv).origin_law hd hs he ht
  · have hh := h.phase rfl hv Subtype.val_injective hj hp hd he
    exact h.orthogonal hh hv hd hs he ht hu
  · have hk := (h.reverse_kernels (o := origin n) rfl hv hp hd hs he ht).1
    have hz : D = 0 := by
      funext t
      ext i j
      have hh : D t *ᵥ Pi.single j 1 = 0 := hk (marker j) t
      simpa [Matrix.mulVec_single] using congrFun hh i
    subst D
    have h' : Alignment 0 E (fun x : Station n => x.val) V (switchInputs A) := by
      intro x y p q
      exact (swapNull_reach (atLabel x.val p) (atLabel y.val q)).trans
        (h x y (p.2,p.1) (q.2,q.1))
    have hi (a b : ℝ) : switchInputs A (origin n) (a,b) = (φ a,ψ b) := hp b a
    have hh := h'.phase rfl hv Subtype.val_injective hj hi hd he
    exact h'.orthogonal hh hv hd hs he ht hu

theorem standard_sheets {F : Record (stations n) ≃ Record (stations m)}
    (h : OrderMatch D E F) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ (σ : Station n ≃ Station m) (A : Station n → Label ≃ₜ Label),
      (∀ x p, F (x,p) = (σ x,A x p)) ∧ Permuted D E σ A := by
  let : TotallyDisconnectedSpace (Station n) := station_disconnected n
  let : TotallyDisconnectedSpace (Station m) := station_disconnected m
  exact h.sheets hd hs he ht

theorem OrderMatch.dimension {F : Record (stations n) ≃ Record (stations m)}
    (h : OrderMatch D E F) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : n = m := by
  obtain ⟨σ,_⟩ := standard_sheets h hd hs he ht
  have hh := Nat.card_congr σ
  rw [station_card,station_card] at hh
  exact Nat.succ.inj hh

variable {H : ℝ → Mat n} {σ : Station n ≃ Station n}
  {L : Station n → Label ≃ₜ Label} {Q : Mat n} {a : FieldVec n}

theorem Permuted.orthogonal (h : Permuted D H σ L) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous H) (ht : ∀ t, (H t).IsSymm) :
    ∃ Q : Mat n, ∃ a : FieldVec n, Qᵀ * Q = 1 ∧ (∀ t, H t *ᵥ a = 0) ∧
      ∀ x, (σ x).val = Q *ᵥ x.val + a := by
  let a := (σ (origin n)).val
  let V (x : Station n) := (σ x).val - a
  have ha : ∀ t, H t *ᵥ a = 0 :=
    image_of_origin hd hs he ht (L (origin n)) (h (origin n) (origin n))
  have hv : V (origin n) = 0 := sub_self _
  have hj : Function.Injective V := fun x y h' => σ.injective
    (Subtype.ext (sub_left_inj.mp h'))
  have hu : ∃ x, V x ⬝ᵥ V x = 1 := by
    obtain ⟨y,hy⟩ := station_one_dist (σ (origin n)) i
    obtain ⟨x,rfl⟩ := σ.surjective y
    exact ⟨x,hy⟩
  have h₀ : Alignment D H (fun x : Station n => x.val) V (fun x => (L x).toEquiv) := by
    intro x y p q
    exact (h x y p q).trans (shift_reach ht ha _ _ _ _)
  refine ⟨placedFrame V,a,h₀.placed hv hj hu hd hs he ht,ha,?_⟩
  intro x
  rw [placedFrame_apply hv]
  exact (sub_add_cancel _ _).symm

def SitePlacement (σ : Station n ≃ Station n) (Q : Mat n) (a : FieldVec n) : Prop :=
  ∀ x, (σ x).val = Q *ᵥ x.val + a

theorem SitePlacement.label (hp : SitePlacement σ Q a) (x : Station n) (p : Label) :
    spatial Q a (atLabel x p) = atLabel (σ x) p := by
  rw [spatial_eq,atLabel,atLabel,trans_co,hp x]
  rfl

theorem SitePlacement.match_iff (hp : SitePlacement σ Q a) (ht : ∀ t, (H t).IsSymm)
    (hQ : Qᵀ * Q = 1) (ha : ∀ t, H t *ᵥ a = 0) :
    (∀ x y p q, Reach (g D) (atLabel x.val p) (atLabel y.val q) ↔
      Reach (g H) (atLabel (σ x) (A x p)) (atLabel (σ y) (A y q))) ↔
    SheetMatch D (inFrame Q H) A := by
  unfold SheetMatch
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun p => forall_congr' fun q =>
    iff_congr Iff.rfl (by rw [spatial_reach ht hQ ha,hp.label,hp.label])

variable {F : Record (stations n) ≃ Record (stations n)}

theorem OrderMatch.normalize (h : OrderMatch D H F) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous H) (ht : ∀ t, (H t).IsSymm) :
    ∃ (σ : Station n ≃ Station n) (A : SheetMap n) (Q : Mat n) (a : FieldVec n),
      (∀ x p, F (x,p) = (σ x,A x p)) ∧ Qᵀ * Q = 1 ∧ (∀ t, H t *ᵥ a = 0) ∧
        SitePlacement σ Q a ∧ SheetMatch D (inFrame Q H) A := by
  obtain ⟨σ,L,hr,hp⟩ := standard_sheets h hd hs he ht
  obtain ⟨Q,a,hQ,ha,h₀⟩ := hp.orthogonal i hd hs he ht
  have hl : SitePlacement σ Q a := h₀
  exact ⟨σ,fun x => (L x).toEquiv,Q,a,hr,hQ,ha,hl,(hl.match_iff ht hQ ha).mp hp⟩

end Gravity.Plane
