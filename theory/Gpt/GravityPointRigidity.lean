import Gpt.GravityPointNormalize

/-!
Sharp unlabelled rigidity. All the data given to the forward
implication are the two continuous symmetric wave models and an
arbitrary bijection of their sampled event sets preserving and
reflecting reachability. Which events belong to the same sheet is
not supplied. Neither is the transverse permutation, the phase
clock, the vertical calibration or an orientation for the null axes.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {F : Record (stations n) ≃ Record (stations n)}
  {σ : Station n ≃ Station n} {Q : Mat n} {a : FieldVec n} {c d b : ℝ}

theorem inFrame_zero (Q : Mat n) : inFrame Q 0 = 0 := by
  funext t
  simp [inFrame]

theorem inFrame_zero_iff (hQ : Qᵀ * Q = 1) : inFrame Q E = 0 ↔ E = 0 := by
  constructor
  · intro h
    rw [← inFrame_inverse hQ E,h,inFrame_zero]
  · rintro rfl
    exact inFrame_zero _

theorem order_rigidity (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    OrderMatch D E F ↔
      ∃ (σ : Station n ≃ Station n) (Q : Mat n) (a : FieldVec n) (c d b : ℝ),
        Qᵀ * Q = 1 ∧ SitePlacement σ Q a ∧ (∀ t, E t *ᵥ a = 0) ∧ 0 < c ∧
        ((D = changeClock c d (inFrame Q E) ∧
          ∀ x s v, F (x,s,v) = (σ x,c*s+d,c⁻¹*v+b)) ∨
         (D = 0 ∧ E = 0 ∧ ∀ x s v, F (x,s,v) = (σ x,c*v+d,c⁻¹*s+b))) := by
  constructor
  · intro h
    obtain ⟨σ,A,Q,a,hr,hQ,ha,hp,h₀⟩ := h.normalize i hd hs he ht
    obtain ⟨c,d,b,hc,h₁⟩ := (sheet_rigidity i hd hs (inFrame_cont he Q)
      (inFrame_symm ht Q)).mp h₀
    refine ⟨σ,Q,a,c,d,b,hQ,hp,ha,hc,?_⟩
    rcases h₁ with ⟨heq,hA⟩|⟨heq,hz,hA⟩
    · exact Or.inl ⟨heq,fun x s v => by rw [hr,hA]⟩
    · exact Or.inr ⟨heq,(inFrame_zero_iff hQ).mp hz,fun x s v => by rw [hr,hA]⟩
  · rintro ⟨σ,Q,a,c,d,b,hQ,hp,ha,hc,⟨heq,hF⟩|⟨rfl,rfl,hF⟩⟩
    · rintro ⟨x,s,v⟩ ⟨y,t,w⟩
      rw [hF,hF]
      let p := atLabel x.val (s,v)
      let q := atLabel y.val (t,w)
      have hh := (clockEvent_reach hc heq b p q).trans (spatial_reach ht hQ ha _ _)
      change Reach (g D) p q ↔ Reach (g E) (spatial Q a (atLabel x.val (c*s+d,c⁻¹*v+b)))
        (spatial Q a (atLabel y.val (c*t+d,c⁻¹*w+b))) at hh
      rw [hp.label,hp.label] at hh
      exact hh
    · rintro ⟨x,s,v⟩ ⟨y,t,w⟩
      rw [hF,hF]
      let p := atLabel x.val (s,v)
      let q := atLabel y.val (t,w)
      have hz : (0 : ℝ → Mat n) = changeClock c d (inFrame Q 0) := by
        funext t
        simp [inFrame_zero,changeClock]
      have hh := ((swapNull_reach p q).trans (clockEvent_reach hc hz b _ _)).trans
        (spatial_reach ht hQ ha _ _)
      change Reach (g 0) p q ↔ Reach (g 0) (spatial Q a (atLabel x.val (c*v+d,c⁻¹*s+b)))
        (spatial Q a (atLabel y.val (c*w+d,c⁻¹*t+b))) at hh
      rw [hp.label,hp.label] at hh
      exact hh

theorem OrderMatch.wave (h : OrderMatch D E F) (i : Fin n) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ (Q : Mat n) (c d : ℝ), Qᵀ * Q = 1 ∧ 0 < c ∧
      ∀ t, D t = c^2 • (Qᵀ * E (c*t+d) * Q) := by
  obtain ⟨σ,A,Q,a,_,hQ,_,_,hp⟩ := h.normalize i hd hs he ht
  obtain ⟨c,d,hc,heq⟩ := hp.profile i hd hs (inFrame_cont he Q) (inFrame_symm ht Q)
  exact ⟨Q,c,d,hQ,hc,fun t => congrFun heq t⟩

end Gravity.Plane
