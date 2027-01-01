import Gpt.GravityLagrange
import Gpt.GravitySegment
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Conjugacy in a parallel screen. The witness is a nonzero vector
Jacobi field on the actual finite segment, continuous to both endpoints.
The definition does not postulate fundamental matrices or their existence.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b s : ℝ} {D J V : ℝ → Mat n}

def Field (D : ℝ → Mat n) (y : Fin n → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ i, ContinuousOn (y i) (Icc a b) ∧ ∀ t ∈ Ioo a b,
    DifferentiableAt ℝ (y i) t ∧
    HasDerivAt (deriv (y i)) (-((D t *ᵥ fun j => y j t) i)) t

def Conjugate (D : ℝ → Mat n) (a b : ℝ) : Prop :=
  a < b ∧ ∃ y, Field D y a b ∧ (∀ i, y i a = 0) ∧ (∀ i, y i b = 0) ∧
    ∃ i t, t ∈ Icc a b ∧ y i t ≠ 0

def action (v : Fin n → ℝ) (i : Fin n) : Mat n →ₗ[ℝ] ℝ where
  toFun M := (M *ᵥ v) i
  map_add' _ _ := by simp [Matrix.add_mulVec]
  map_smul' _ _ := by simp [Matrix.smul_mulVec]

theorem action_deriv {M : Mat n} {t : ℝ} (hd : HasDerivAt J M t)
    (v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun z => (J z *ᵥ v) i) ((M *ᵥ v) i) t :=
  (action v i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

theorem FromVertex.field (h : FromVertex D J V a b) (hs : s ≤ b) (v : Fin n → ℝ) :
    Field D (fun i z => (J z *ᵥ v) i) a s := by
  intro i
  have hd : ∀ t ∈ Icc a s, HasDerivAt (fun z => (J z *ᵥ v) i) ((V t *ᵥ v) i) t :=
    fun t ht => action_deriv (h.2.2 t (Icc_subset_Icc_right hs ht)).1 v i
  refine ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt, ?_⟩
  intro t ht
  have hh := action_deriv (h.2.2 t (Icc_subset_Icc_right hs (Ioo_subset_Icc_self ht))).2 v i
  rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec] at hh
  refine ⟨(hd t (Ioo_subset_Icc_self ht)).differentiableAt,
    hh.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact (hd z (Ioo_subset_Icc_self hz)).deriv

theorem FromVertex.conjugate (h : FromVertex D J V a b) (ha : a < s) (hs : s ≤ b)
    (he : (J s).det = 0) : Conjugate D a s := by
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  refine ⟨ha, _, h.field hs v, fun i => by simp [h.1], fun i => by simp [hz], ?_⟩
  by_contra! hzero
  apply hv
  funext i
  have h₀ : a ∈ Icc a s := left_mem_Icc.mpr ha.le
  have d := action_deriv (h.2.2 a (left_mem_Icc.mpr (ha.le.trans hs))).1 v i
  rw [h.2.1, one_mulVec] at d
  have hd : HasDerivWithinAt (fun _ => (0:ℝ)) (v i) (Icc a s) a :=
    d.hasDerivWithinAt.congr_of_mem (fun t ht => (hzero i t ht).symm) h₀
  have hu := (uniqueDiffOn_Icc ha).uniqueDiffWithinAt h₀
  exact (hd.derivWithin hu).symm.trans ((hasDerivAt_const a (0:ℝ)).hasDerivWithinAt.derivWithin hu)

end Gravity.Parallel
