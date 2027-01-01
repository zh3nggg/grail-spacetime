import Gpt.GravityJacobi
import Mathlib.Tactic.DeriveFintype

/-!
A global coordinate model for the four-dimensional Brinkmann metric
    ds² = -2 du dv + dx² + dy² + k(u) (x²+y²) du².
The central light ray is λ ↦ (λ,0,0,0).  The explicit frame gives a
pointwise linear isometry from (-+++) and checks the Lorentz signature.
-/

noncomputable section
namespace Gravity.Wave
open scoped ContDiff

inductive Axis where
  | u | v | x | y
  deriving DecidableEq, Fintype
open Axis

abbrev Point := Axis → ℝ
abbrev MetricField := Point → Axis → Axis → ℝ

def coord (u' v' x' y' : ℝ) : Point
  | u => u'
  | v => v'
  | x => x'
  | y => y'

def axis (t : ℝ) := coord t 0 0 0
def tangent := coord 1 0 0 0

def sum4 (f : Axis → ℝ) : ℝ := f u + f v + f x + f y

theorem sum4_eq_sum (f : Axis → ℝ) : sum4 f = ∑ i, f i := by
  have he : (Finset.univ : Finset Axis) = {u,v,x,y} := by decide
  rw [he]
  simp [sum4, add_assoc]

def profile (k : ℝ → ℝ) (p : Point) := k (p u) * (p x ^ 2 + p y ^ 2)

def g (k : ℝ → ℝ) (p : Point) : Axis → Axis → ℝ
  | u,u => profile k p
  | u,v | v,u => -1
  | x,x | y,y => 1
  | _,_ => 0

def inverse (k : ℝ → ℝ) (p : Point) : Axis → Axis → ℝ
  | v,v => -profile k p
  | u,v | v,u => -1
  | x,x | y,y => 1
  | _,_ => 0

def pair (g' : MetricField) (p a b : Point) :=
  sum4 fun i => sum4 fun j => g' p i j * a i * b j

def frame (k : ℝ → ℝ) (p : Point) : Point ≃ₗ[ℝ] Point where
  toFun w := coord (w u + w v) ((w u - w v + profile k p * (w u + w v)) / 2) (w x) (w y)
  invFun z := coord (z v + (1 - profile k p) * z u / 2)
    ((1 + profile k p) * z u / 2 - z v) (z x) (z y)
  left_inv w := by funext i; cases i <;> simp [coord] <;> ring
  right_inv w := by funext i; cases i <;> simp [coord] <;> ring
  map_add' a b := by funext i; cases i <;> simp [coord] <;> ring
  map_smul' c w := by funext i; cases i <;> simp [coord] <;> ring

theorem pair_formula (k : ℝ → ℝ) (p a b : Point) :
    pair (g k) p a b = profile k p * a u * b u - a u * b v - a v * b u + a x * b x + a y * b y := by
  simp [pair, sum4, g]
  ring

theorem signature (k : ℝ → ℝ) (p a b : Point) :
    pair (g k) p (frame k p a) (frame k p b) =
      -(a u * b u) + a v * b v + a x * b x + a y * b y := by
  rw [pair_formula]
  simp [frame, coord]
  ring

theorem symmetric (k : ℝ → ℝ) (p : Point) (i j : Axis) : g k p i j = g k p j i := by
  cases i <;> cases j <;> rfl

theorem inverse_symmetric (k : ℝ → ℝ) (p : Point) (i j : Axis) :
    inverse k p i j = inverse k p j i := by
  cases i <;> cases j <;> rfl

theorem inverse_check (k : ℝ → ℝ) (p : Point) (i j : Axis) :
    (∑ l, g k p i l * inverse k p l j) = if i = j then 1 else 0 := by
  rw [← sum4_eq_sum]
  cases i <;> cases j <;> simp [g, inverse, sum4]

theorem profile_smooth {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (profile k) := by
  unfold profile
  fun_prop

theorem metric_smooth {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (i j : Axis) :
    ContDiff ℝ ∞ (fun p => g k p i j) := by
  cases i <;> cases j <;> simp only [g] <;> first | exact profile_smooth hk | exact contDiff_const

theorem inverse_smooth {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (i j : Axis) :
    ContDiff ℝ ∞ (fun p => inverse k p i j) := by
  cases i <;> cases j <;> simp only [inverse] <;>
    first | exact (profile_smooth hk).neg | exact contDiff_const

theorem null_tangent (k : ℝ → ℝ) (t : ℝ) : pair (g k) (axis t) tangent tangent = 0 := by
  simp [pair_formula, profile, axis, tangent, coord]

theorem tangent_ne_zero : tangent ≠ 0 := by
  intro h
  have he := congrFun h u
  simp [tangent, coord] at he

theorem along_axis (t : ℝ) (i : Axis) :
    HasDerivAt (fun s => axis s i) (tangent i) t := by
  cases i
  · exact hasDerivAt_id' t
  all_goals exact hasDerivAt_const _ _

end Gravity.Wave
