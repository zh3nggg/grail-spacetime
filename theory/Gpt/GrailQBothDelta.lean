import Gpt.GrailQBothPacket
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Unit differences in time preserve every zero ray integral,
shift the first nonzero rest moment and improve the decay. -/

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

def theta : Pt := flat (1,0)

def advance (S : Tensor) : Tensor := Gap.shift S theta - S

def delayed (S : Tensor) : ℕ → Tensor
  | 0 => S
  | k+1 => advance (delayed S k)

lemma next_smooth (h : Cone.Smooth S) : Cone.Smooth (advance S) :=
  fun i j => ((h i j).comp (contDiff_const.add contDiff_id)).sub (h i j)

lemma next_symm (hs : Symmetric S) : Symmetric (advance S) := by
  intro p i j
  change S (theta+p) i j - S p i j = S (theta+p) j i - S p j i
  rw [hs _ i j,hs p i j]

lemma next_partial (h : Cone.Smooth S) (p : Pt) (k i j : Fin 4) :
    partialAt (advance S) p k i j =
      partialAt (Gap.shift S theta) p k i j - partialAt S p k i j := by
  have hh := C1.smooth h
  rw [← (C1.smooth (next_smooth h)).actual,← (shift_valid hh _).actual,← hh.actual]
  have hg := ((((shift_valid hh theta) i j).differentiable one_ne_zero p).hasFDerivAt.sub
    (((hh i j).differentiable one_ne_zero p).hasFDerivAt)).fderiv
  exact congrArg (fun f : Pt →L[ℝ] ℝ => f (Pi.single k 1)) hg

lemma next_conserved (h : Cone.Smooth S) (hc : Conserved S) : Conserved (advance S) := by
  intro p j
  simp only [next_partial h,Finset.sum_sub_distrib]
  linarith only [shift_conserved (C1.smooth h) hc theta p j,hc p j]

lemma next_value (S : Tensor) (p : Pt) : advance S p = S (theta+p) - S p := rfl

lemma next_chart (S : Tensor) (v b : Vel) (t : ℝ) :
    advance S (chart b v t) = S (chart (b-v) v (t+1)) - S (chart b v t) := by
  have he : theta + chart b v t = chart (b-v) v (t+1) := by
    funext k
    cases k using Fin.cases with
    | zero => change 1+t=t+1; ring
    | succ k => change 0+(b k+t*v k) = b k-v k+(t+1)*v k; ring
  rw [next_value,he]

def pulse (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => fun t => pulse f k (t+1) - pulse f k t

lemma theta_add (x : Vel) (t : ℝ) : theta + flat (t,x) = flat (t+1,x) := by
  funext k
  cases k using Fin.cases with
  | zero => change 1+t=t+1; ring
  | succ k => exact zero_add (x k)

lemma delayed_value (S : Tensor) (m : ℕ) (x : Vel) (i j : Fin 4) (t : ℝ) :
    delayed S m (flat (t,x)) i j = pulse (fun r => S (flat (r,x)) i j) m t := by
  induction m generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [delayed,next_value,theta_add,Pi.sub_apply,Pi.sub_apply,ih,ih,pulse]

lemma regular (h : Cone.Smooth S) (hs : Symmetric S) (hc : Conserved S) (n : ℕ) :
    Cone.Smooth (delayed S n) ∧ Symmetric (delayed S n) ∧ Conserved (delayed S n) := by
  induction n with
  | zero => exact ⟨h,hs,hc⟩
  | succ k ih => exact ⟨next_smooth ih.1,next_symm ih.2.1,next_conserved ih.1 ih.2.2⟩

end Gravity.QEI.Both

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

namespace Design
variable (Z : Design)

def model (m : ℕ) := delayed Z.tensor m

lemma regularity (m : ℕ) :
    Cone.Smooth (Z.model m) ∧ Symmetric (Z.model m) ∧ Conserved (Z.model m) :=
  regular Z.smooth Z.symmetric Z.conserved m

lemma strip_late (m : ℕ) (p : Pt) (hn : Z.model m p ≠ 0) :
    Z.inner * |p 0| ≤ norm3 (spatialPart p)+(1+Z.inner*m) ∧
    norm3 (spatialPart p) ≤ Z.top * |p 0|+(1+Z.top*m) := by
  induction m generalizing p with
  | zero => simpa using Z.strip p hn
  | succ k ih =>
    have hh : Z.model k (theta+p) ≠ 0 ∨ Z.model k p ≠ 0 := by
      by_contra! h
      exact hn (show advance (Z.model k) p = 0 by rw [next_value,h.1,h.2,sub_zero])
    push_cast
    rcases hh with hh|hh
    · obtain ⟨hl,hu⟩ := ih _ hh
      have he : spatialPart (theta+p) = spatialPart p := by
        ext i
        exact zero_add _
      rw [he,show (theta+p) 0 = 1+p 0 from rfl] at hl hu
      have hs := abs_add_le (1:ℝ) (p 0)
      have ht := abs_sub (1+p 0) 1
      rw [abs_one] at hs
      rw [add_sub_cancel_left,abs_one] at ht
      constructor
      · linarith only [hl,mul_le_mul_of_nonneg_left ht Z.hi.le]
      linarith only [hu,mul_le_mul_of_nonneg_left hs Z.tp.le]
    obtain ⟨hl,hu⟩ := ih _ hh
    constructor
    · linarith [Z.hi]
    linarith [Z.tp]

lemma outer_bound (m : ℕ) : Outer (Z.model m) Z.top (1+Z.top*m) :=
  fun p hn => (Z.strip_late m p hn).2

lemma cutoff (m : ℕ) (hv : norm3 v < Z.inner) (b : Vel) :
    ∃ B : ℝ, ∀ t : ℝ, B ≤ |t| → Z.model m (chart b v t) = 0 := by
  refine ⟨(norm3 b+(1+Z.inner*m))/(Z.inner-norm3 v)+1,fun t ht => ?_⟩
  by_contra hn
  have hh := deadline hv (b := b) (t := t) (L := 1+Z.inner*m)
    (Z.strip_late m _ hn).1
  linarith

lemma stable (m : ℕ) (hv : a2 v < 1) (hu : norm3 v < Z.inner) :
    v ∈ Stable (Z.model m) := by
  let r := (Z.inner - norm3 v)/2
  obtain ⟨D,hD⟩ := show ∃ D, 0 < D ∧ (1+Z.inner*m) ≤ D*r from by
    have hr : 0 < r := half_pos (sub_pos.mpr hu)
    have hp : 0 < 1+Z.inner*m := by have := Z.hi; positivity
    exact ⟨_,div_pos hp hr,(div_mul_cancel₀ _ hr.ne').symm.le⟩
  refine ⟨hv,r,half_pos (sub_pos.mpr hu),D,?_⟩
  intro u h t ht
  have hn := norm3_add (u-v) v
  rw [sub_add_cancel] at hn
  by_contra hh
  have he := (Z.strip_late m _ hh).1
  change Z.inner * |t| ≤ norm3 (t • u)+(1+Z.inner*m) at he
  rw [norm3_mul] at he
  have hz : norm3 u + r < Z.inner := by unfold r at *; linarith
  have hr : 0 < r := half_pos (sub_pos.mpr hu)
  linarith only [he,hD.2,mul_le_mul_of_nonneg_right ht hr.le,mul_lt_mul_of_pos_left hz (hD.1.trans_le ht)]

lemma compact (m : ℕ) (hv : norm3 v < Z.inner) (b : Vel) (i j : Fin 4) :
    HasCompactSupport (fun t => Z.model m (chart b v t) i j) := by
  obtain ⟨B,hB⟩ := Z.cutoff m hv b
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -B) (b := B)) ?_
  intro t ht
  exact abs_le.mp (le_of_not_gt fun h => ht (by simp [hB t h.le]))

lemma int (m : ℕ) (hv : norm3 v < Z.inner) (b : Vel) (i j : Fin 4) :
    Integrable (fun t => Z.model m (chart b v t) i j) :=
  (((Z.regularity m).1 i j).continuous.comp
    (Shell.chart_cont ..)).integrable_of_hasCompactSupport (Z.compact m hv b i j)

theorem entries (m : ℕ) (hv : norm3 v < Z.inner) (b : Vel) (i j : Fin 4) :
    (∫ t, Z.model m (chart b v t) i j) = 0 := by
  induction m generalizing b with
  | zero => exact Z.rays hv b i j
  | succ k ih =>
    change (∫ t, advance (Z.model k) (chart b v t) i j) = 0
    simp_rw [next_chart,Pi.sub_apply]
    have hi := (Z.int k hv (b-v) i j).comp_add_right (1:ℝ)
    rw [integral_sub hi (Z.int k hv b i j),
      integral_add_right_eq_self (fun t => Z.model k (chart (b-v) v t) i j) 1,
      ih,ih,sub_zero]

end Design

end Gravity.QEI.Both
