import Gpt.GravityGlobalBeam
import Gpt.GravityLimit
import Gpt.GravityGap

/-!
For disconjugate systems the projected signed primitive has a
canonical extended limit along the product of the two affine endpoint
filters. Its value, the negative directional energy, is independent
of the chosen global symmetric Riccati chart.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B B' : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

def formAlong (D : ℝ → Mat n) (x : Vec n) (t : ℝ) :=
  x ⬝ᵥ (D t *ᵥ x)

theorem formAlong_cont (hD : Continuous D) (x : Vec n) : Continuous (formAlong D x) :=
  (formLin x).continuous_of_finiteDimensional.comp hD

theorem formAlong_integral (hD : Continuous D) (x : Vec n) (u v : ℝ) :
    cut (formAlong D x) u v = x ⬝ᵥ (mCut D u v *ᵥ x) :=
  (formLin x).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (hD.intervalIntegrable (-u) v)

theorem WholeBeam.optical (h : WholeBeam B D) (hD : Continuous D) (x : Vec n) :
    Optical (x ⬝ᵥ x + 1) (formAlong B x) (directional B x) (formAlong D x) := by
  refine ⟨add_pos_of_nonneg_of_pos (self_nonneg x) one_pos,
    formAlong_cont (h.cont.mul h.cont) x, formAlong_cont hD x, ?_, ?_⟩
  · intro t
    rw [directional_eq (h t).1]
    have he : (x ⬝ᵥ (B t *ᵥ x)) ^ 2 ≤
        (x ⬝ᵥ x) * ((B t *ᵥ x) ⬝ᵥ (B t *ᵥ x)) := by
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (B t *ᵥ x)
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (self_nonneg _))
  · intro t
    apply (quad_deriv (h t).2 x).congr_deriv
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add,
      add_comm, formAlong, directional]

def projectedCut (D : ℝ → Mat n) (x : Vec n) (p : ℝ × ℝ) : EReal :=
  (x ⬝ᵥ (mCut D p.1 p.2 *ᵥ x) : ℝ)

def canonical (D : ℝ → Mat n) (x : Vec n) : EReal :=
  liminf (projectedCut D x) (affineEnd ×ˢ affineEnd)

theorem WholeBeam.direction_limit (h : WholeBeam B D) (hD : Continuous D) (x : Vec n) :
    Tendsto (projectedCut D x) (affineEnd ×ˢ affineEnd) (𝓝 (deficit (directional B x))) := by
  unfold projectedCut
  simpa only [formAlong_integral hD] using (h.optical hD x).affine_limit

theorem WholeBeam.canonical_eq (h : WholeBeam B D) (hD : Continuous D) (x : Vec n) :
    canonical D x = deficit (directional B x) :=
  (h.direction_limit hD x).liminf_eq

theorem WholeBeam.direction_independent (h : WholeBeam B D) (h' : WholeBeam B' D)
    (hD : Continuous D) (x : Vec n) :
    deficit (directional B x) = deficit (directional B' x) :=
  (h.optical hD x).same_deficit (h'.optical hD x)

theorem WholeBeam.canonical_kernel (h : WholeBeam B D) (hD : Continuous D) (x : Vec n) :
    canonical D x = 0 ↔ x ∈ common D := by
  constructor
  · intro hz
    rw [h.canonical_eq hD x, (h.optical hD x).deficit_zero] at hz
    have hu : ∀ t, B t *ᵥ x = 0 := by
      intro t
      apply dotProduct_self_eq_zero.mp
      rw [← directional_eq (h t).1]
      exact hz t
    intro t
    ext i
    have hh := action_deriv (h t).2 x i
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hu,
      Matrix.mulVec_zero, zero_add] at hh
    have he : (fun s => (B s *ᵥ x) i) = fun _ => 0 := by funext s; rw [hu]; rfl
    rw [he] at hh
    simpa using hh.unique (hasDerivAt_const t (0:ℝ))
  · intro hx
    have he : projectedCut D x = fun _ => 0 := by
      funext p
      simp only [projectedCut,common_action hD hx,dotProduct_zero,EReal.coe_zero]
    unfold canonical
    rw [he,liminf_const]

theorem disconjugate_limit (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    (∃ B, WholeBeam B D) ∧
    (∀ x, Tendsto (projectedCut D x) (affineEnd ×ˢ affineEnd) (𝓝 (canonical D x))) ∧
    (∀ x, canonical D x ≤ 0 ∧ (canonical D x = 0 ↔ x ∈ common D)) ∧
    (∀ B, WholeBeam B D → ∀ x, canonical D x = deficit (directional B x)) := by
  obtain ⟨B,h⟩ := (whole_iff_disconjugate hD hs).mpr ha
  refine ⟨⟨B,h⟩,fun x => ?_,fun x => ⟨?_,h.canonical_kernel hD x⟩,
    fun _ hb => hb.canonical_eq hD⟩
  · rw [h.canonical_eq hD x]
    exact h.direction_limit hD x
  · rw [h.canonical_eq hD x]
    exact deficit_nonpos _

theorem projected_sampling (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (x : Vec n) :
    NeBot (cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd)) ∧
    Tendsto (projectedCut D x) (cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd)) (𝓝 (canonical D x)) :=
  ⟨(cut_affineEnd_neBot_iff Γ).mpr hΓ,
    ((disconjugate_limit hD hs ha).2.1 x).mono_left inf_le_right⟩

end Gravity.Parallel
