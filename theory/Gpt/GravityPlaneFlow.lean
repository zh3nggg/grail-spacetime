import Gpt.GravityPlaneJacobi
import Gpt.GravityAuditPlaneSource

/-!
Coordinate geodesic equation with arbitrary affine velocity. All
components use the actual Christoffel symbols of the metric. No
normalization is imposed and the u-velocity is allowed to be zero.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {t : ℝ}

def connection (G inv : MetricField n) (p X Y : Point n) : Point n :=
  fun i => sumN fun j => sumN fun k => gamma G inv p i j k * X j * Y k

def GeodesicAt (G inv : MetricField n) (P V : ℝ → Point n) (t : ℝ) : Prop :=
  HasDerivAt P (V t) t ∧ HasDerivAt V (-connection G inv (P t) (V t) (V t)) t

def drift (D : ℝ → Mat n) (z c : ℝ) (x y : FieldVec n) : ℝ :=
  -(x ⬝ᵥ (deriv D z *ᵥ x) / 2 * c * c +
    ((D z *ᵥ x) ⬝ᵥ y) * c + ((D z *ᵥ x) ⬝ᵥ y) * c)

theorem connection_u (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p X Y : Point n) :
    connection (g D) (inverse D) p X Y u = 0 := by
  simp [connection,sumN,gamma_profile hd hs,coefficients]

theorem connection_v (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p X Y : Point n) :
    connection (g D) (inverse D) p X Y v =
      (trans p ⬝ᵥ (deriv D (p u) *ᵥ trans p)) / 2 * X u * Y u +
      ((D (p u) *ᵥ trans p) ⬝ᵥ trans Y) * X u +
      ((D (p u) *ᵥ trans p) ⬝ᵥ trans X) * Y u := by
  simp [connection,sumN,gamma_profile hd hs,coefficients,profile,trans,dotProduct,
    Finset.sum_mul,mul_right_comm]

theorem connection_w (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p X Y : Point n) (i : Fin n) :
    connection (g D) (inverse D) p X Y (w i) =
      (D (p u) *ᵥ trans p) i * X u * Y u := by
  simp [connection,sumN,gamma_profile hd hs,coefficients]

theorem co_trans (p : Point n) : co (p u) (p v) (trans p) = p := by
  ext i
  cases i <;> rfl

theorem point_rate_iff {p : Point n} : HasDerivAt P p t ↔
    HasDerivAt (fun s => P s u) (p u) t ∧ HasDerivAt (fun s => P s v) (p v) t ∧
    HasDerivAt (fun s => trans (P s)) (trans p) t := by
  simp only [hasDerivAt_pi]
  exact ⟨fun h => ⟨h u,h v,fun i => h (w i)⟩,fun h i => by
    cases i with
    | u => exact h.1
    | v => exact h.2.1
    | w i => exact h.2.2 i⟩

theorem geodesic_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    GeodesicAt (g D) (inverse D) P V t ↔
      HasDerivAt P (V t) t ∧
      HasDerivAt (fun s => V s u) 0 t ∧
      HasDerivAt (fun s => V s v)
        (drift D (P t u) (V t u) (trans (P t)) (trans (V t))) t ∧
      HasDerivAt (fun s => trans (V s))
        (-(((V t u)^2 • D (P t u)) *ᵥ trans (P t))) t := by
  unfold GeodesicAt
  rw [point_rate_iff (P := V)]
  have he : trans (-connection (g D) (inverse D) (P t) (V t) (V t)) =
      -(((V t u)^2 • D (P t u)) *ᵥ trans (P t)) := by
    ext i
    simp [trans,connection_w hd hs,smul_mulVec]
    ring
  rw [he,Pi.neg_apply,connection_u hd hs,neg_zero,Pi.neg_apply,connection_v hd hs]
  rfl

end Gravity.Plane
