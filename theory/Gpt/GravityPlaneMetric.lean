import Gpt.GravityPicone
import Mathlib.Tactic.DeriveFintype

/-!
Brinkmann coordinates on R^(n+2), without restricting the smooth
transverse profile to be isotropic. The sign of D is chosen for
the screen Jacobi equation y'' = -D y.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel
open scoped Matrix.Norms.Operator ContDiff

inductive Axis (n : ℕ) where
  | u | v | w (i : Fin n)
  deriving DecidableEq, Fintype
open Axis

abbrev Point (n : ℕ) := Axis n → ℝ
abbrev MetricField (n : ℕ) := Point n → Axis n → Axis n → ℝ
abbrev RayField (n : ℕ) := Axis n → ℝ → ℝ

variable {n : ℕ} {D : ℝ → Mat n}

def co (a b : ℝ) (x : Fin n → ℝ) : Point n
  | u => a
  | v => b
  | w i => x i

def trans (p : Point n) : Fin n → ℝ := fun i => p (w i)

theorem trans_co (a b : ℝ) (x : Fin n → ℝ) : trans (co a b x) = x := rfl

def axis (n : ℕ) (s : ℝ) : Point n := co s 0 0
def tangent (n : ℕ) : Point n := co 1 0 0

def sumN (f : Axis n → ℝ) := f u + f v + ∑ i, f (w i)

theorem sumN_eq_sum (f : Axis n → ℝ) : sumN f = ∑ i, f i := by
  have he : (Finset.univ : Finset (Axis n)) =
      insert u (insert v (Finset.univ.image w)) := by
    ext x
    cases x <;> simp
  rw [he,Finset.sum_insert (by simp),Finset.sum_insert (by simp),
    Finset.sum_image (by intro i _ j _ h; exact Axis.w.inj h)]
  exact add_assoc _ _ _

def profile (D : ℝ → Mat n) (p : Point n) := -(trans p ⬝ᵥ (D (p u) *ᵥ trans p))

def g (D : ℝ → Mat n) (p : Point n) : Axis n → Axis n → ℝ
  | u,u => profile D p
  | u,v | v,u => -1
  | w i,w j => if i = j then 1 else 0
  | _,_ => 0

def inverse (D : ℝ → Mat n) (p : Point n) : Axis n → Axis n → ℝ
  | v,v => -profile D p
  | u,v | v,u => -1
  | w i,w j => if i = j then 1 else 0
  | _,_ => 0

def pair (G : MetricField n) (p a b : Point n) :=
  sumN fun i => sumN fun j => G p i j * a i * b j

def frame (D : ℝ → Mat n) (p : Point n) : Point n ≃ₗ[ℝ] Point n where
  toFun z := co (z u + z v) ((z u - z v + profile D p * (z u + z v)) / 2) (trans z)
  invFun z := co (z v + (1 - profile D p) * z u / 2)
    ((1 + profile D p) * z u / 2 - z v) (trans z)
  left_inv z := by funext i; cases i <;> simp [co,trans] <;> ring
  right_inv z := by funext i; cases i <;> simp [co,trans] <;> ring
  map_add' a b := by funext i; cases i <;> simp [co,trans] <;> ring
  map_smul' c z := by funext i; cases i <;> simp [co,trans] <;> ring

theorem pair_formula (D : ℝ → Mat n) (p a b : Point n) :
    pair (g D) p a b = profile D p * a u * b u - a u * b v - a v * b u +
      trans a ⬝ᵥ trans b := by
  simp [pair,sumN,g,trans,dotProduct,ite_mul]
  ring

theorem signature (D : ℝ → Mat n) (p a b : Point n) :
    pair (g D) p (frame D p a) (frame D p b) =
      -(a u * b u) + a v * b v + trans a ⬝ᵥ trans b := by
  rw [pair_formula]
  simp [frame,co,trans_co]
  ring

theorem symmetric (D : ℝ → Mat n) (p : Point n) (i j : Axis n) :
    g D p i j = g D p j i := by
  cases i <;> cases j <;> simp [g,eq_comm]

theorem inverse_symmetric (D : ℝ → Mat n) (p : Point n) (i j : Axis n) :
    inverse D p i j = inverse D p j i := by
  cases i <;> cases j <;> simp [inverse,eq_comm]

theorem inverse_check (D : ℝ → Mat n) (p : Point n) (i j : Axis n) :
    (∑ l, g D p i l * inverse D p l j) = if i = j then 1 else 0 := by
  rw [← sumN_eq_sum]
  cases i <;> cases j <;> simp [sumN,g,inverse,mul_ite]

set_option maxHeartbeats 600000 in
theorem profile_smooth (hd : ContDiff ℝ ∞ D) : ContDiff ℝ ∞ (profile D) := by
  have he (i j : Fin n) : ContDiff ℝ ∞ (fun p : Point n => D (p u) i j) :=
    (eval i j).toContinuousLinearMap.contDiff.comp (hd.comp (show ContDiff ℝ ∞ (fun p : Point n => p u) by fun_prop))
  unfold profile
  simp only [trans,Matrix.mulVec,dotProduct]
  refine (ContDiff.neg (ContDiff.sum (fun i _ => ContDiff.mul ?_ (ContDiff.sum (fun j _ => (he i j).mul ?_)))))
  all_goals exact contDiff_apply ℝ (fun _ : Axis n => ℝ) _

theorem metric_smooth (hd : ContDiff ℝ ∞ D) (i j : Axis n) :
    ContDiff ℝ ∞ (fun p => g D p i j) := by
  cases i <;> cases j <;> simp only [g] <;> first | exact profile_smooth hd | exact contDiff_const

theorem inverse_smooth (hd : ContDiff ℝ ∞ D) (i j : Axis n) :
    ContDiff ℝ ∞ (fun p => inverse D p i j) := by
  cases i <;> cases j <;> simp only [inverse] <;>
    first | exact (profile_smooth hd).neg | exact contDiff_const

theorem trans_axis (n : ℕ) (t : ℝ) : trans (axis n t) = 0 := rfl

theorem null_tangent (D : ℝ → Mat n) (t : ℝ) :
    pair (g D) (axis n t) (tangent n) (tangent n) = 0 := by
  simp [pair_formula,profile,trans_axis,tangent,co,trans_co]

theorem tangent_ne_zero (n : ℕ) : tangent n ≠ 0 := by
  intro h
  have he := congrFun h u
  simp [tangent,co] at he

theorem along_axis (t : ℝ) (i : Axis n) :
    HasDerivAt (fun s => axis n s i) (tangent n i) t := by
  cases i
  · exact hasDerivAt_id' t
  all_goals exact hasDerivAt_const _ _

end Gravity.Plane
