import Gpt.GravityAuditPlaneRegular

/-!
Covariant conservation of a symmetric covariant tensor in
Brinkmann coordinates. A constant v-row proportional to du
suffices for equality with its Minkowski divergence.
-/
noncomputable section
namespace Gravity.Plane
open Gravity.Parallel Axis Matrix
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {T : ℝ → ℝ} {S : MetricField n}

def tensorPartial (S : MetricField n) (p : Point n) (k i j : Axis n) :=
  dcoord k (fun z => S z i j) p

def contraction (inv S : MetricField n) (p : Point n) :=
  sumN fun k => sumN fun i => inv p k i * S p k i

def TensorSmooth (S : MetricField n) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (fun p => S p i j)

def Conserved (G inv S : MetricField n) : Prop :=
  TensorSmooth S ∧ ∀ p j, divergence G inv S p j = 0

def ConstantRow (S : MetricField n) (c : ℝ) : Prop :=
  ∀ p j, S p v j = if j = u then c else 0

def coordinateDivergence (S : MetricField n) (p : Point n) (j : Axis n) :=
  -tensorPartial S p v u j - tensorPartial S p u v j +
    ∑ i, tensorPartial S p (w i) (w i) j

theorem TensorSmooth.partial (h : TensorSmooth S) (p : Point n) (k i j : Axis n) :
    HasDerivAt (fun s => S (Function.update p k s) i j) (tensorPartial S p k i j) (p k) := by
  have hh : HasDerivAt (fun s => Function.update p k s)
      (Pi.single k (1:ℝ)) (p k) := by
    rw [hasDerivAt_pi]
    intro l
    by_cases hl : l = k
    · subst l
      simpa using hasDerivAt_id' (p k)
    simpa [Function.update_of_ne,hl] using hasDerivAt_const (p k) (p l)
  exact (((h i j).differentiable (by simp) _).comp (p k) hh.differentiableAt).hasDerivAt

theorem inverse_sum (D : ℝ → Mat n) (p : Point n) (F : Axis n → Axis n → ℝ) :
    (sumN fun k => sumN fun i => inverse D p k i * F k i) =
      -F v u - F u v - profile D p * F v v + ∑ i, F (w i) (w i) := by
  simp [sumN,inverse,ite_mul]
  ring

theorem divergence_formula {c : ℝ} (hd : Differentiable ℝ D)
    (hs : ∀ t, (D t).IsSymm) (hsym : ∀ p i j, S p i j = S p j i)
    (hr : ConstantRow S c) (p : Point n) (j : Axis n) :
    divergence (g D) (inverse D) S p j = coordinateDivergence S p j := by
  unfold ConstantRow at hr
  have hc (i : Fin n) : S p (w i) v = 0 := by rw [hsym,hr];simp
  unfold divergence coordinateDivergence
  rw [inverse_sum]
  unfold tensorPartial
  cases j <;> simp [covPartial,gamma_profile hd hs,coefficients,sumN,hr,hc,dcoord]

theorem contraction_formula {c : ℝ} (D : ℝ → Mat n) (hr : ConstantRow S c)
    (p : Point n) :
    contraction (inverse D) S p =
      -S p v u - S p u v + ∑ i, S p (w i) (w i) := by
  unfold ConstantRow at hr
  unfold contraction
  rw [inverse_sum]
  simp [hr]

theorem radiation_smooth (hT : ContDiff ℝ ∞ T) (n : ℕ) :
    TensorSmooth (radiation (n := n) T) := by
  intro i j
  cases i <;> cases j <;> simp only [radiation] <;> fun_prop

theorem radiation_regular (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hT : ContDiff ℝ ∞ T) : Conserved (g D) (inverse D) (radiation T) := by
  exact ⟨radiation_smooth hT n,radiation_conserved hd hs _⟩

theorem radiation_traceless (D : ℝ → Mat n) (T : ℝ → ℝ) (p : Point n) :
    contraction (inverse D) (radiation T) p = 0 := by
  simp [contraction,sumN,inverse,radiation]

end Gravity.Plane
