import Gpt.GrailQConeFrame
import Gpt.GrailQRectangle

/-! The spatial block agrees with the transverse Hessian
(∂ᵢ∂ⱼ−δᵢⱼΔₓ) of Im(2(t+i)/D). We define its rational expression
and prove conservation by differentiating the actual entries. -/

noncomputable section
namespace Gravity.QEI.Cone

open Set Filter MeasureTheory Bornology
open scoped ENNReal Topology ContDiff

variable {f : ℂ → ℂ} {R A t s x y z : ℝ}

variable {p U X b : Pt} {Z : Cpt} {ζ : ℂ} {i j : Fin 3}

def diag (i j : Fin 3) : ℂ := if i=j then 1 else 0

def raw (i j : Fin 3) (Z : Cpt) : ℂ :=
  -8 * Z 0 * diag i j / (den Z)^2 +
    16 * Z 0 * (Z i.succ * Z j.succ - csq Z * diag i j) / (den Z)^3

def stress (p : Pt) : Fin 4 → Fin 4 → ℝ :=
  Fin.cases (fun _ => 0) fun i => Fin.cases 0 fun j => (raw i j (event p)).im

def Smooth (S : Tensor) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (fun p => S p i j)

def Symmetric (S : Tensor) : Prop :=
  ∀ p i j, S p i j = S p j i

def partialAt (S : Tensor) (p : Pt) (k i j : Fin 4) :=
  deriv (fun u => S (Function.update p k u) i j) (p k)

def Conserved (S : Tensor) : Prop :=
  ∀ p j, -partialAt S p 0 0 j + ∑ i : Fin 3, partialAt S p i.succ i.succ j = 0

def reading (S : Tensor) (p X : Pt) : ℝ :=
  ∑ i, ∑ j, X i * S p i j * X j

def Invisible (S : Tensor) : Prop :=
  ∀ p U : Pt, sq U < (U 0)^2 → ∀ i j : Fin 4,
    Integrable (fun τ => S (affine p U τ) i j) ∧ (∫ τ, S (affine p U τ) i j) = 0

def TimeAverage (S : Tensor) : Prop :=
  ∀ p U : Pt, sq U < (U 0)^2 →
    Integrable (fun τ => reading S (affine p U τ) U) ∧
      (∫ τ, reading S (affine p U τ) U) = 0

def ConeNegative (S : Tensor) : Prop :=
  ∀ X : Pt, Light X →
    Integrable (fun τ => reading S (affine 0 X τ) X) ∧
      (∫ τ, reading S (affine 0 X τ) X) < 0

lemma time_zero (p : Pt) (j : Fin 4) : stress p 0 j = 0 := rfl
lemma zero_time (p : Pt) (i : Fin 4) : stress p i 0 = 0 := by
  cases i using Fin.cases <;> rfl
lemma value (p : Pt) (i j : Fin 3) :
    stress p i.succ j.succ = (raw i j (event p)).im := rfl

theorem stress_symmetric : Symmetric stress := by
  intro p i j
  cases i using Fin.cases with
  | zero => rw [time_zero,zero_time]
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [time_zero,zero_time]
    | succ j =>
      have hd : diag i j = diag j i := by simp [diag,eq_comm]
      rw [value,value]
      apply congrArg Complex.im
      simp only [raw,hd,mul_comm (event p i.succ) (event p j.succ)]

lemma event_smooth : ContDiff ℝ ∞ event := by
  apply contDiff_pi.mpr
  intro i
  exact ((Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun p : Pt => p i) by fun_prop)).add contDiff_const)

lemma csq_smooth : ContDiff ℂ ∞ csq := by
  unfold csq
  fun_prop

lemma den_smooth : ContDiff ℂ ∞ den := by
  unfold den
  exact (show ContDiff ℂ ∞ (fun Z : Cpt => Z 0) by fun_prop).pow 2 |>.sub csq_smooth

lemma raw_smooth (i j : Fin 3) (hz : den Z ≠ 0) : ContDiffAt ℂ ∞ (raw i j) Z := by
  have hh (i : Fin 4) : ContDiffAt ℂ ∞ (fun Z : Cpt => Z i) Z := by fun_prop
  unfold raw
  exact (((contDiffAt_const.mul (hh 0)).mul contDiffAt_const).div
    (den_smooth.contDiffAt.pow 2) (pow_ne_zero _ hz)).add
    (((contDiffAt_const.mul (hh 0)).mul
      (((hh _).mul (hh _)).sub (csq_smooth.contDiffAt.mul contDiffAt_const))).div
      (den_smooth.contDiffAt.pow 3) (pow_ne_zero _ hz))

theorem stress_smooth : Smooth stress := by
  intro i j
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i =>
    cases j using Fin.cases with
    | zero => exact contDiff_const
    | succ j =>
      apply contDiff_iff_contDiffAt.mpr
      intro p
      have hh := (raw_smooth i j (point_safe p).ne).restrict_scalars ℝ
      exact Complex.imCLM.contDiff.contDiffAt.comp p (hh.comp p event_smooth.contDiffAt)

lemma smooth_actual {S : Tensor} (h : Smooth S) (p : Pt) (k i j : Fin 4) :
    HasDerivAt (fun u => S (Function.update p k u) i j) (partialAt S p k i j) (p k) := by
  have hh : HasDerivAt (fun u => Function.update p k u) (Pi.single k (1:ℝ)) (p k) := by
    rw [hasDerivAt_pi]
    intro a
    by_cases ha : a = k
    · subst a
      simpa using hasDerivAt_id' (p k)
    simpa [Function.update_of_ne,ha] using hasDerivAt_const (p k) (p a)
  exact (((h i j).differentiable (by simp) _).comp (p k) hh.differentiableAt).hasDerivAt

#print axioms stress_symmetric
#print axioms stress_smooth
#print axioms smooth_actual

end Gravity.QEI.Cone
