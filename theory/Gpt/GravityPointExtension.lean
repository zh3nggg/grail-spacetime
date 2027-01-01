import Gpt.GravityPointRigidity

/-!
Every isomorphism of the two bare event orders extends to a
smooth isometry of the complete coordinate charts. The extension
is affine. The next step tests uniqueness against arbitrary
functions using only causal observations from the sampled sheets.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {F : Record (stations n) ≃ Record (stations n)}
  {σ : Station n ≃ Station n} {A : SheetMap n} {Q : Mat n} {a : FieldVec n}

def spatialEquiv (hQ : Qᵀ * Q = 1) (a : FieldVec n) : Point n ≃ Point n where
  toFun := spatial Q a
  invFun := spatial Qᵀ (-(Qᵀ *ᵥ a))
  left_inv := spatial_left hQ a
  right_inv := spatial_right hQ a

def ExtendsOrder (D E : ℝ → Mat n) (F : Record (stations n) ≃ Record (stations n))
    (I : Point n ≃ Point n) (L : Point n →L[ℝ] Point n) : Prop :=
  (∀ x, I (event x) = event (F x)) ∧
  ContDiff ℝ ∞ I ∧ ContDiff ℝ ∞ I.symm ∧
  (∀ p, HasFDerivAt I L p) ∧
  (∀ p x y, pair (g E) (I p) (L x) (L y) = pair (g D) p x y) ∧
  ∀ p q, Reach (g D) p q ↔ Reach (g E) (I p) (I q)

theorem SitePlacement.extend {I : Point n ≃ Point n} {L : Point n →L[ℝ] Point n}
    (hp : SitePlacement σ Q a) (ht : ∀ t, (E t).IsSymm) (hQ : Qᵀ * Q = 1)
    (ha : ∀ t, E t *ᵥ a = 0) (hh : ∀ x p, F (x,p) = (σ x,A x p))
    (hi : ChartExtension D (inFrame Q E) A I L) :
    ExtendsOrder D E F (I.trans (spatialEquiv hQ a)) ((spatialLinear Q).comp L) := by
  obtain ⟨hl,hm,hn,hd,hg,hr⟩ := hi
  refine ⟨?_,(spatial_smooth Q a).comp hm,hn.comp (spatial_smooth Qᵀ (-(Qᵀ *ᵥ a))),?_,?_,?_⟩
  · rintro ⟨x,p⟩
    rw [hh]
    change spatial Q a (I (atLabel x.val p)) = atLabel (σ x) (A x p)
    rw [hl,hp.label]
  · intro p
    exact (spatial_deriv Q a (I p)).comp p (hd p)
  · intro p x y
    exact (spatial_pair ht hQ ha (I p) (L x) (L y)).trans (hg p x y)
  · intro p q
    exact (hr p q).trans (spatial_reach ht hQ ha _ _)

theorem order_extension_iff (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    OrderMatch D E F ↔ ∃ I L, ExtendsOrder D E F I L := by
  constructor
  · intro h
    obtain ⟨σ,A,Q,a,hh,hQ,ha,hp,h₀⟩ := h.normalize i hd hs he ht
    obtain ⟨I,L,hi⟩ := (sheet_extension_iff i hd hs (inFrame_cont he Q)
      (inFrame_symm ht Q)).mp h₀
    exact ⟨_,_,hp.extend ht hQ ha hh hi⟩
  · rintro ⟨I,L,h₁,_,_,_,_,hr⟩ x y
    unfold observedOrder
    rw [hr,h₁,h₁]

end Gravity.Plane
