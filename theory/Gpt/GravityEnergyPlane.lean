import Gpt.GravityDirectionLimit
import Mathlib.LinearAlgebra.Projection

/-!
The domain of finite directional energy is a linear space canonical
to the tidal field. It may be strictly between the common kernel and
the entire parallel screen.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B B' : ℝ → Mat n} {a b : ℝ}

theorem WholeBeam.energy_hermitian (h : WholeBeam B D) (a : ℝ) :
    (mEnergy B a).IsHermitian := by
  apply mCut_hermitian (h.cont.mul h.cont) _ a a
  intro t
  change (B t * B t)ᵀ = B t * B t
  rw [Matrix.transpose_mul, (h t).1.eq]

theorem WholeBeam.energy_nonneg (h : WholeBeam B D) (ha : 0 ≤ a) (x : Vec n) :
    0 ≤ x ⬝ᵥ (mEnergy B a *ᵥ x) := by
  rw [← (h.beam a).directional_integral ha le_rfl]
  refine intervalIntegral.integral_nonneg (by linarith : -a ≤ a) ?_
  intro t _
  rw [directional_eq (h t).1]
  exact self_nonneg _

theorem WholeBeam.energy_antitone (h : WholeBeam B D) :
    ∀ a ≥ 0, ∀ b ≥ a, ∀ x : Vec n,
      x ⬝ᵥ ((-mEnergy B b) *ᵥ x) ≤ x ⬝ᵥ ((-mEnergy B a) *ᵥ x) := by
  intro a ha b hb x
  rw [Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg, neg_le_neg_iff]
  exact (h.beam b).energy_mono ha hb le_rfl x

def energyPlane (h : WholeBeam B D) : Plane n where
  carrier := {x | ∃ C : ℝ, ∀ a ≥ 0, x ⬝ᵥ (mEnergy B a *ᵥ x) ≤ C}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨2*(c+d),fun a ha => ?_⟩
    have hh := h.energy_nonneg ha (x-y)
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hh
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    linarith [hc a ha,hd a ha]
  smul_mem' := by
    rintro r x ⟨c,hc⟩
    refine ⟨r^2*c, fun a ha => ?_⟩
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (hc a ha) (sq_nonneg _)

theorem mem_energyPlane (h : WholeBeam B D) (hD : Continuous D) (x : Vec n) :
    x ∈ energyPlane h ↔ ⊥ < canonical D x := by
  rw [h.canonical_eq hD x]
  constructor
  · rintro ⟨C,hC⟩
    refine lt_of_lt_of_le (EReal.bot_lt_coe (-C)) (le_iInf ?_)
    rintro ⟨a,ha⟩
    apply EReal.coe_le_coe
    apply neg_le_neg
    rw [(h.beam a).directional_integral ha le_rfl]
    exact hC a ha
  · intro hn
    obtain ⟨c,_,hc⟩ := EReal.exists_between_coe_real hn
    refine ⟨-c,fun a ha => ?_⟩
    have he : c ≤ -cost (directional B x) a :=
      EReal.coe_le_coe_iff.mp (hc.le.trans (deficit_le _ ha))
    rw [← (h.beam a).directional_integral ha le_rfl]
    linarith

theorem common_le_energyPlane (h : WholeBeam B D) (hD : Continuous D) :
    common D ≤ energyPlane h := by
  intro x hx
  rw [mem_energyPlane h hD, (h.canonical_kernel hD x).mpr hx]
  exact EReal.bot_lt_zero

theorem energyPlane_unique (h : WholeBeam B D) (h' : WholeBeam B' D) (hD : Continuous D) :
    energyPlane h = energyPlane h' := by
  ext x
  rw [mem_energyPlane h hD,mem_energyPlane h' hD]

theorem plane_projection (S : Plane n) :
    ∃ P : Mat n, (∀ x ∈ S, P *ᵥ x = x) ∧ ∀ j, P.col j ∈ S := by
  obtain ⟨T, hp⟩ := S.exists_isCompl
  let P := LinearMap.toMatrix' (S.projection T hp)
  refine ⟨P,?_,?_⟩
  · intro x hx
    unfold P
    rw [LinearMap.toMatrix'_mulVec,Submodule.projection_apply_of_mem_left hp hx]
  · intro j
    have hh : P *ᵥ (Pi.single j 1) ∈ S := by
      unfold P
      rw [LinearMap.toMatrix'_mulVec]
      exact Submodule.projection_apply_mem hp _
    simpa [Matrix.mulVec_single] using hh

theorem energy_congruence (P M : Mat n) (i j : Fin n) :
    (Pᵀ * M * P) i j = P.col i ⬝ᵥ (M *ᵥ P.col j) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

theorem plane_uniform (h : WholeBeam B D) :
    ∃ C : ℝ, ∀ a ≥ 0, ∀ x ∈ energyPlane h,
      (-C) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-mEnergy B a) *ᵥ x) := by
  obtain ⟨P,hP,hc⟩ := plane_projection (energyPlane h)
  have hh : ∀ i, ∃ C : ℝ, ∀ a ≥ 0, P.col i ⬝ᵥ (mEnergy B a *ᵥ P.col i) ≤ C := hc
  choose C hC using hh
  refine ⟨∑ i, ∑ j, (C i+C j)/2,?_⟩
  intro a ha x hx
  let M := mEnergy B a
  have he : amplitude (Pᵀ * M * P) ≤ ∑ i, ∑ j, (C i+C j)/2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hf : P.col j ⬝ᵥ (M *ᵥ P.col i) = P.col i ⬝ᵥ (M *ᵥ P.col j) := by
      rw [Matrix.dotProduct_mulVec (P.col j) M, ← Matrix.mulVec_transpose,
        (h.energy_hermitian a).isSymm.eq, dotProduct_comm]
    have hp := h.energy_nonneg ha (P.col i + P.col j)
    have hm := h.energy_nonneg ha (P.col i - P.col j)
    rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add] at hp
    rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub] at hm
    rw [energy_congruence, abs_le]
    unfold M at *
    constructor <;> linarith [hC i a ha,hC j a ha]
  have hw := (le_abs_self _).trans ((form_bound (Pᵀ*M*P) x).trans
    (mul_le_mul_of_nonneg_right he (self_nonneg x)))
  rw [← Matrix.mulVec_mulVec, hP x hx, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Pᵀ, Matrix.vecMul_transpose,hP x hx] at hw
  rw [Matrix.neg_mulVec,dotProduct_neg,neg_mul]
  exact neg_le_neg hw

end Gravity.Parallel
