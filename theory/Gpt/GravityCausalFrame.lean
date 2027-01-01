import Gpt.GravityFlight

/-!
Regular Jacobi tensors exist locally at every phase, including
points conjugate to a distant vertex. Initial displacement is the
identity and initial velocity vanishes. No comparison hypothesis.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n}

def columns (n : ℕ) : (Fin n → FieldVec n) →ₗ[ℝ] Mat n where
  toFun := fun x => Matrix.of fun i j => x j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem neutral_jacobi (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ J V : ℝ → Mat n, J r = 1 ∧ V r = 0 ∧
      ∀ t, HasDerivAt J (V t) t ∧ HasDerivAt V (-(D t * J t)) t ∧
        (J t)ᵀ * V t = (V t)ᵀ * J t := by
  choose Y hy hx hv using fun j : Fin n => field_initial hd r (fun i => (1 : Mat n) i j) 0
  let J (t : ℝ) := columns n (fun i => Y i t)
  let V (t : ℝ) := columns n (fun i => deriv (Y i) t)
  refine ⟨J,V,?_,?_,fun t => ⟨?_,?_,?_⟩⟩
  · ext i j
    exact congrFun (hx j) i
  · ext i j
    exact congrFun (hv j) i
  · exact (columns n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun j => ((hy j).1.differentiable (by norm_num) t).hasDerivAt)
  · have hh : HasDerivAt (fun s j => deriv (Y j) s)
        (fun j => -(D t *ᵥ Y j t)) t := hasDerivAt_pi.mpr fun j => (hy j).2 t
    exact (columns n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh
  · ext i j
    have hh := flight_wronskian hs (hy i) (hy j) t r
    rw [hv,hv,dotProduct_zero,dotProduct_zero,sub_zero,sub_eq_zero] at hh
    exact hh.trans (dotProduct_comm _ _)

theorem local_riccati (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ B : ℝ → Mat n, ∀ᶠ t in 𝓝 r,
      (B t).IsSymm ∧ HasDerivAt B (-(B t * B t + D t)) t := by
  obtain ⟨J,V,hJ,_,h⟩ := neutral_jacobi hd hs r
  have hj : Continuous J := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
  have h₀ : (J r).det ≠ 0 := by simp [hJ]
  refine ⟨radius J V,?_⟩
  filter_upwards [hj.matrix_det.continuousAt.eventually_ne h₀] with t ht
  obtain ⟨dj,dv,hw⟩ := h t
  have hu := isUnit_iff_ne_zero.mpr ht
  refine ⟨radius_symm hw hu,?_⟩
  have di := inv_deriv dj ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  have he := dv.fun_mul di
  have eq : -(D t * J t) * (J t)⁻¹ + V t * -((J t)⁻¹ * V t * (J t)⁻¹) =
      -(radius J V t * radius J V t + D t) := by
    rw [neg_mul,mul_nonsing_inv_cancel_right _ _ hu]
    unfold radius
    noncomm_ring
  rw [eq] at he
  exact he

end Gravity.Plane
