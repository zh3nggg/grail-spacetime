import Gpt.GravityCausalPotential

/-!
Straight vertical null generators and null/timelike lifts of
transverse Jacobi solutions. These are actual absolutely continuous
curves in the full coordinate metric.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {y : ℝ → FieldVec n}
  {p q : Point n} {a b c m : ℝ}

theorem c1_co {U V : ℝ → ℝ} (hu : ContDiff ℝ 1 U) (hv : ContDiff ℝ 1 V)
    (hy : ContDiff ℝ 1 y) : ContDiff ℝ 1 (fun t => co (U t) (V t) (y t)) := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | u => exact hu
  | v => exact hv
  | w i => exact contDiff_pi.mp hy i

theorem reach_vertical (D : ℝ → Mat n) (hu : p u = q u) (hx : trans p = trans q)
    (hv : p v ≤ q v) : Reach (g D) p q := by
  let P (t : ℝ) := co (p u) t (trans p)
  have he : P (q v) = q := by unfold P; rw [hu,hx,co_trans]
  have hh : ContDiff ℝ 1 P := c1_co contDiff_const contDiff_id contDiff_const
  have hp : P (p v) = p := co_trans p
  have hc : ∀ t, ∃ k, HasDerivAt P k t ∧ future (g D) (P t) k := by
    intro t
    refine ⟨co 0 1 0,point_rate_iff.mpr ⟨hasDerivAt_const t (p u),hasDerivAt_id' _,hasDerivAt_const t (trans p)⟩,?_⟩
    simp [future,pair_formula,co,trans_co]
  have hr := reach_of_curve hv hh hc
  rwa [hp,he] at hr

def arc (y : ℝ → FieldVec n) (c m : ℝ) (t : ℝ) : Point n :=
  co t (y t ⬝ᵥ deriv y t / 2 + c + m * t) (y t)

def arcSpeed (D : ℝ → Mat n) (y : ℝ → FieldVec n) (m t : ℝ) : Point n :=
  co 1 ((deriv y t ⬝ᵥ deriv y t - y t ⬝ᵥ (D t *ᵥ y t))/2 + m) (deriv y t)

theorem arc_C1 (hy : GlobalField D y) (c m : ℝ) : ContDiff ℝ 1 (arc y c m) :=
  c1_co contDiff_id (((c1_dot hy.C1 hy.velocity_C1).div_const 2).add contDiff_const |>.add
    (contDiff_const.mul contDiff_id)) hy.C1

theorem arc_rate (hy : GlobalField D y) (c m t : ℝ) :
    HasDerivAt (arc y c m) (arcSpeed D y m t) t := by
  have h := (hy.1.differentiable (by norm_num) t).hasDerivAt
  refine point_rate_iff.mpr ⟨hasDerivAt_id' t,?_,h⟩
  apply ((((dot_deriv h (hy.2 t)).div_const 2).add_const c).fun_add
    ((hasDerivAt_id' t).const_mul m)).congr_deriv
  simp [arcSpeed,co,dotProduct_neg,sub_eq_add_neg]

theorem arc_norm (D : ℝ → Mat n) (y : ℝ → FieldVec n) (c m t : ℝ) :
    pair (g D) (arc y c m t) (arcSpeed D y m t) (arcSpeed D y m t) = -2*m := by
  simp only [pair_formula,profile,arc,arcSpeed,co,trans_co]
  ring

theorem reach_arc (hy : GlobalField D y) (c : ℝ) (hm : 0 ≤ m) (hab : a ≤ b) :
    Reach (g D) (arc y c m a) (arc y c m b) := by
  apply reach_of_curve hab (arc_C1 hy c m)
  intro t
  refine ⟨_,arc_rate hy c m t,?_,?_,?_⟩
  · exact zero_le_one
  · rw [arc_norm]
    linarith
  · simp [arcSpeed,co]

def offset (y : ℝ → FieldVec n) (p : Point n) :=
  p v - trans p ⬝ᵥ deriv y (p u) / 2

theorem arc_endpoint (hy : y (p u) = trans p) (he : c + m * p u = offset y p) :
    arc y c m (p u) = p := by
  rw [arc,hy,add_assoc,he,offset]
  convert co_trans p using 2
  ring

theorem reach_between (hy : GlobalField D y) (hu : p u < q u)
    (hp : y (p u) = trans p) (hq : y (q u) = trans q) (hl : offset y p ≤ offset y q) :
    Reach (g D) p q := by
  let m := (offset y q - offset y p)/(q u - p u)
  let c := offset y p - m * p u
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have h₀ : c + m * p u = offset y p := sub_add_cancel _ _
  have h₁ : c + m * q u = offset y q := by
    have hh : m * (q u - p u) = offset y q - offset y p :=
      div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    unfold c
    linarith
  have hr := reach_arc hy c hm hu.le
  rwa [arc_endpoint hp h₀,arc_endpoint hq h₁] at hr

end Gravity.Plane
