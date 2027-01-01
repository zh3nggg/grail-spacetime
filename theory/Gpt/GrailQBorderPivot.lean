import Gpt.GrailQBandTheorem
import Mathlib.Topology.ContinuousMap.Compact

/-! A bounded signed moment sequence cannot realize the nonconstant
polynomial solution of the borderline recurrence. No positivity is needed. -/

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β y : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def pivot (n : ℕ) : ℝ := (2*(n:ℝ)+2)*(2*n+1)

lemma pivot_pos (n : ℕ) : 0 < pivot n := by unfold pivot; positivity

def Steps (A : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (pivot n * pivot (n+1)) * A (n+2) -
    2 * pivot (n+2) * pivot n * A (n+1) +
      (pivot (n+2) * pivot (n+1)) * A n = 0

variable {M : ℕ → ℝ}

lemma Steps.affine (h : Steps M) (n : ℕ) :
    M n = pivot n * (M 0 / pivot 0 + n * (M 1 / pivot 1 - M 0 / pivot 0)) := by
  let f := fun k => M k / pivot k
  have hh (k : ℕ) : f (k+2) - f (k+1) = f (k+1) - f k := by
    have hu := (pivot_pos k).ne'
    have hv := (pivot_pos (k+1)).ne'
    have hw := (pivot_pos (k+2)).ne'
    unfold f
    field_simp
    linear_combination h k
  have hu (k : ℕ) : f (k+1)-f k = f 1-f 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hh k).trans ih
  have he (k : ℕ) : f k = f 0 + k * (f 1 - f 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ]; linarith only [hu k,ih]
  exact ((div_eq_iff (pivot_pos n).ne').mp (he n)).trans (mul_comm _ _)

lemma Steps.fourth (h : Steps M) (n : ℕ) :
    M (n+4) - 4*M (n+3) + 6*M (n+2) - 4*M (n+1) + M n = 0 := by
  conv_lhs =>
    rw [h.affine (n+4),h.affine (n+3),h.affine (n+2),h.affine (n+1),h.affine n]
  simp only [pivot,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

lemma Steps.origin (h : Steps M) (ha : ∀ n, M (n+2)-2*M (n+1)+M n = 0) :
    M 0 = 0 ∧ M 1 = 0 := by
  have hh := h 0
  have hu := h 1
  have hv := ha 0
  have hw := ha 1
  norm_num [pivot] at hh hu hv hw
  constructor <;> linarith only [hh,hu,hv,hw]

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β y : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

section Functionals
variable (W : C(X,ℝ) →L[ℝ] ℝ) (g u : C(X,ℝ))

omit [CompactSpace X]

def stream (n : ℕ) := W (g*u^n)

lemma Steps.zero_four (h : Steps (stream W g u)) (n : ℕ) :
    W ((g*u^n)*(u-1)^4) = 0 := by
  have he : g*u^n*(u-1)^4 =
      g*u^(n+4) - (4:ℝ) • (g*u^(n+3)) + (6:ℝ) • (g*u^(n+2)) -
        (4:ℝ) • (g*u^(n+1)) + g*u^n := by
    ext x
    simp only [mul_apply,sub_apply,add_apply,
      pow_apply,one_apply,smul_apply,smul_eq_mul]
    ring
  rw [he]
  simpa only [map_add,map_sub,map_smul,smul_eq_mul,stream] using h.fourth n

def damp (u : C(X,ℝ)) (r : ℝ) := 1 - r • (u-1)^2

lemma Steps.damped (h : Steps (stream W g u)) (r : ℝ) (n k : ℕ) :
    W ((g*u^n)*(u-1)^4*damp u r^k) = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,mul_one]
    exact Steps.zero_four W g u h n
  | succ k ih =>
    let f := fun m => g*u^m*(u-1)^4*damp u r^k
    have he : g*u^n*(u-1)^4*damp u r^(k+1) =
        f n - r • (f (n+2) - (2:ℝ) • f (n+1) + f n) := by
      ext z
      simp only [f,damp,mul_apply,sub_apply,
        add_apply,pow_apply,one_apply,
        smul_apply,smul_eq_mul]
      ring
    rw [he]
    simp only [f,map_sub,map_add,map_smul,ih,smul_zero,sub_zero,add_zero]

lemma Steps.telescope (h : Steps (stream W g u)) (r : ℝ) (n k : ℕ) :
    W (g*u^n*damp u r^k) =
      W (g*u^n) - k * (r*W (g*u^n*(u-1)^2)) := by
  have he (m : ℕ) : W (g*u^n*(u-1)^2*damp u r^m) = W (g*u^n*(u-1)^2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hh : g*u^n*(u-1)^2*damp u r^(m+1) =
          g*u^n*(u-1)^2*damp u r^m - r • (g*u^n*(u-1)^4*damp u r^m) := by
        ext z
        simp [damp]
        ring
      rw [hh,map_sub,map_smul,Steps.damped W g u h,smul_zero,sub_zero,ih]
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : g*u^n*damp u r^(k+1) = g*u^n*damp u r^k - r •
        (g*u^n*(u-1)^2*damp u r^k) := by
      ext z
      simp [damp]
      ring
    rw [hh,map_sub,map_smul,he,ih,smul_eq_mul,Nat.cast_succ]
    ring

end Functionals

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β y : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

section Functionals
variable (W : C(X,ℝ) →L[ℝ] ℝ) (g u : C(X,ℝ))

lemma damp_small (u : C(X,ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ‖damp u r‖ ≤ 1 := by
  let C := ‖u-1‖^2+1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C⁻¹,inv_pos.mpr hc,(ContinuousMap.norm_le _ zero_le_one).mpr ?_⟩
  intro z
  have he := ContinuousMap.norm_coe_le_norm (u-1) z
  simp only [sub_apply,one_apply,Real.norm_eq_abs] at he
  have hh : C⁻¹*(u z-1)^2 ≤ 1 := by
    rw [inv_mul_le_iff₀ hc,mul_one]
    have hn := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  change ‖1-C⁻¹*(u z-1)^2‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

lemma Steps.second (h : Steps (stream W g u)) (n : ℕ) :
    stream W g u (n+2) - 2*stream W g u (n+1) + stream W g u n = 0 := by
  obtain ⟨r,hr,hd⟩ := damp_small u
  have hh : W (g*u^n*(u-1)^2) = 0 := by
    let x := W (g*u^n)
    let y := r*W (g*u^n*(u-1)^2)
    let C := ‖W‖ * ‖g*u^n‖
    have hu (k : ℕ) : |x - k*y| ≤ C := by
      unfold x y
      rw [←Steps.telescope W g u h,←Real.norm_eq_abs]
      refine (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      apply (norm_mul_le ..).trans
      apply mul_le_of_le_one_right (norm_nonneg _)
      apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro z
      rw [pow_apply,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm _ z).trans hd)
    by_contra hn
    have hp : 0 < |y| := abs_pos.mpr (mul_ne_zero hr.ne' hn)
    obtain ⟨k,hk⟩ := exists_nat_gt ((|x|+C)/|y|)
    rw [div_lt_iff₀ hp] at hk
    have ht := abs_sub (x) (x-k*y)
    rw [sub_sub_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)] at ht
    exact hk.not_ge (ht.trans (add_le_add le_rfl (hu k)))
  have he : g*u^n*(u-1)^2 = g*u^(n+2)-(2:ℝ) • (g*u^(n+1))+g*u^n := by
    ext z
    simp only [mul_apply,sub_apply,add_apply,
      pow_apply,one_apply,smul_apply,smul_eq_mul]
    ring
  rw [he,map_add,map_sub,map_smul] at hh
  exact hh

theorem collapse (h : Steps (stream W g u)) :
    W g = 0 ∧ W (g*u) = 0 := by
  simpa only [stream,pow_zero,pow_one,mul_one] using h.origin (Steps.second W g u h)

end Functionals

end Gravity.QEI.Border
