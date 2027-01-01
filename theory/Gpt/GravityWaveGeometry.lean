import Gpt.GravityWaveCurvature
import Gpt.GravitySegment

/-!
Geodesic equation, generic tensor, and full four-component Jacobi fields
on a segment of the central ray. The vector field is only required to be
continuous at the endpoints. All derivatives there are avoided.
-/
noncomputable section
namespace Gravity.Wave
open Axis Set

abbrev Field := Axis → ℝ → ℝ

def along (G inv : MetricField) (J : Field) (i : Axis) (t : ℝ) :=
  sum4 fun j => gamma G inv (axis t) i u j * J j t

def covD (G inv : MetricField) (J : Field) (i : Axis) (t : ℝ) :=
  deriv (J i) t + along G inv J i t

/-- Curvature term in D²J/dλ² + R(J,T)T = 0 for T = ∂u. -/
def force (G inv : MetricField) (J : Field) (i : Axis) (t : ℝ) :=
  sum4 fun j => riemann G inv (axis t) i u j u * J j t

def nullAffineAxis (G inv : MetricField) : Prop :=
  tangent ≠ 0 ∧ ∀ t : ℝ, pair G (axis t) tangent tangent = 0 ∧
    ∀ i : Axis, HasDerivAt (fun s => axis s i) (tangent i) t ∧
      HasDerivAt (fun _ => tangent i) (-along G inv (fun j _ => tangent j) i t) t

def jacobiOn (G inv : MetricField) (J : Field) (s r : ℝ) : Prop :=
  (∀ i, ContinuousOn (J i) (Icc s r)) ∧ ∀ i, ∀ t ∈ Ioo s r,
    DifferentiableAt ℝ (J i) t ∧
    HasDerivAt (covD G inv J i) (-(along G inv (covD G inv J) i t + force G inv J i t)) t

def hasConjugates (G inv : MetricField) : Prop :=
  ∃ (s r : ℝ) (J : Field), s < r ∧ jacobiOn G inv J s r ∧
    (∀ i, J i s = 0 ∧ J i r = 0) ∧ ∃ i, ∃ t ∈ Icc s r, J i t ≠ 0

def alongRic (G inv : MetricField) (t : ℝ) := ricci G inv (axis t) u u

/-- Four times T_[a R_{b] c d [e} T_{f]} T^c T^d, with T = ∂u. -/
def genericComponent (G inv : MetricField) (t : ℝ) (a b e f : Axis) :=
  let p := axis t
  let T (i : Axis) := G p i u
  T a * covRiemann G inv p b u u e * T f -
  T b * covRiemann G inv p a u u e * T f -
  T a * covRiemann G inv p b u u f * T e +
  T b * covRiemann G inv p a u u f * T e

def generic (G inv : MetricField) : Prop :=
  ∃ t a b e f, genericComponent G inv t a b e f ≠ 0

variable {k : ℝ → ℝ}

theorem axis_along_zero (hk : Differentiable ℝ k) (J : Field) (i : Axis) (t : ℝ) :
    along (g k) (inverse k) J i t = 0 := by
  simp [along, sum4, gamma_axis hk]

theorem axis_covD (hk : Differentiable ℝ k) (J : Field) (i : Axis) :
    covD (g k) (inverse k) J i = deriv (J i) := by
  funext t
  simp [covD, axis_along_zero hk]

theorem axis_geodesic (hk : Differentiable ℝ k) : nullAffineAxis (g k) (inverse k) := by
  refine ⟨tangent_ne_zero, fun t => ⟨null_tangent k t, fun i => ⟨along_axis t i, ?_⟩⟩⟩
  rw [axis_along_zero hk, neg_zero]
  exact hasDerivAt_const _ _

theorem axis_generic (hk : Differentiable ℝ k) {t : ℝ} (ht : k t ≠ 0) :
    generic (g k) (inverse k) := by
  have he : riemann (g k) (inverse k) (axis t) x u u x = k t := by
    unfold riemann
    rw [dcoord_u_gamma_axis hk]
    simp only [sum4, gamma_axis hk, mul_zero, sub_zero, add_zero, gamma_uu hk]
    rw [dcoord_acceleration]
    simp [transverse]
  refine ⟨t, v, x, x, v, ?_⟩
  simpa [genericComponent, covRiemann, sum4, g, he] using ht

def componentK (k : ℝ → ℝ) : Axis → ℝ → ℝ
  | u | v => fun _ => 0
  | x | y => k

theorem jacobi_components (hk : Differentiable ℝ k) {J : Field} {s r : ℝ}
    (h : jacobiOn (g k) (inverse k) J s r) (i : Axis) :
    SegmentSolution (componentK k i) (J i) s r := by
  refine ⟨h.1 i, ?_⟩
  intro t ht
  obtain ⟨hd, hh⟩ := h.2 i t ht
  refine ⟨hd, ?_⟩
  rw [axis_along_zero hk, axis_covD hk] at hh
  cases i <;> simpa [force, sum4, ray_curvature hk, transverse, componentK] using hh

theorem axis_no_conjugates (hk : Differentiable ℝ k) (hj : NoSegmentZeros k) :
    ¬ hasConjugates (g k) (inverse k) := by
  rintro ⟨s, r, J, hsr, h, h0, i, t, ht, hne⟩
  have hi : NoSegmentZeros (componentK k i) := by
    cases i
    · exact free_no_segment_zeros
    · exact free_no_segment_zeros
    · exact hj
    · exact hj
  exact hne (hi _ s r hsr (jacobi_components hk h i) (h0 i).1 (h0 i).2 t ht)

end Gravity.Wave
