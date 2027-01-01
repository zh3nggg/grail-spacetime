import Gpt.GrailQProper
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! Inertial motion and covariant rank two fields in flat null coordinates
(u,v,x,y) with line element −2 du dv + dx² + dy². The null tangent ∂u
is fixed only in the scalar input. The output tests *all* null directions. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}

abbrev Axis := Fin 4
abbrev Space := Axis → ℝ
abbrev Tensor := Space → Axis → Axis → ℝ

def flat (X Y : Space) :=
  -(X 0 * Y 1) - X 1 * Y 0 + X 2 * Y 2 + X 3 * Y 3

def FutureUnit (U : Space) : Prop := 0 < U 0 ∧ flat U U = -1

def contract (S : Tensor) (p X : Space) :=
  ∑ i : Axis, ∑ j : Axis, X i * S p i j * X j

def line (p U : Space) (τ : ℝ) : Space := fun i => p i + U i * τ

def observe (S : Tensor) (p U X : Space) (g : ℝ → ℝ) :=
  ∫ τ, contract S (line p U τ) X * (g τ)^2

def Smooth (S : Tensor) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (fun p => S p i j)

def Symmetric (S : Tensor) : Prop :=
  ∀ p i j, S p i j = S p j i

def Dominates (S : Tensor) (T : Profile) : Prop :=
  ∀ p X : Space, (X 0)^2*T (p 0) (p 1) ≤ contract S p X

/-- All inertial observers and all constant null contractions,
in proper time, with the coefficient in Fewster–Roman (III.10). -/
def NullTests (S : Tensor) : Prop :=
  ∀ p U X : Space, FutureUnit U → flat X X = 0 → ∀ g, Test g →
    -((flat X U)^2/(12*π^2))*penalty g ≤ observe S p U X g

/-- The companion energy-density tests in Fewster–Roman (III.11). -/
def EnergyTests (S : Tensor) : Prop :=
  ∀ p U : Space, FutureUnit U → ∀ g, Test g →
    -(1/(16*π^2))*penalty g ≤ observe S p U U g

def constant : ℝ := 1/(96*π^2)

lemma constant_pos : 0 < constant := by unfold constant; positivity

variable {S : Tensor} {p U X : Space}

lemma FutureUnit.product (h : FutureUnit U) : 1 ≤ 2*U 0*U 1 := by
  have hh := h.2
  unfold flat at hh
  linarith only [hh,sq_nonneg (U 2),sq_nonneg (U 3)]

lemma FutureUnit.second (h : FutureUnit U) : 0 < U 1 :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.product)
    (mul_nonneg (by norm_num) h.1.le)

lemma FutureUnit.null_identity (h : FutureUnit U) (hn : flat X X = 0) :
    -(2*U 0*X 0) * flat X U =
      (X 0)^2 + (U 0*X 2-X 0*U 2)^2 + (U 0*X 3-X 0*U 3)^2 := by
  have hh := h.2
  unfold flat at hn hh ⊢
  linarith only [congrArg (fun z : ℝ => z*(X 0)^2) hh,congrArg (fun z : ℝ => z*(U 0)^2) hn]

lemma FutureUnit.null_bound (h : FutureUnit U) (hn : flat X X = 0) :
    (X 0)^2 ≤ 4*(U 0)^2*(flat X U)^2 := by
  have hh : (X 0)^2 ≤ -(2*U 0*X 0) * flat X U := by
    rw [h.null_identity hn]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  linarith only [hh,sq_nonneg (X 0+2*U 0*flat X U)]

lemma FutureUnit.null_cost (h : FutureUnit U) (hn : flat X X = 0) :
    (X 0)^2 * (constant/((U 0)^3*U 1)) ≤ (flat X U)^2/(12*π^2) := by
  have hp := h.1
  have hq := h.second
  unfold constant
  field_simp
  linarith only [h.null_bound hn,mul_le_mul_of_nonneg_right h.product
    (show 0 ≤ (U 0)^2*(flat X U)^2 by positivity)]

lemma FutureUnit.energy_cost (h : FutureUnit U) :
    (U 0)^2 * (constant/((U 0)^3*U 1)) ≤ 1/(16*π^2) := by
  have hp := h.1
  have hq := h.second
  unfold constant
  field_simp
  linarith only [h.product]

#print axioms FutureUnit.null_cost
#print axioms FutureUnit.energy_cost

end Flat
end Gravity.QEI
