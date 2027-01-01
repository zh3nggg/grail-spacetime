import Gpt.GravityAuditGlobal

/-! Scalar Jacobi initial data at an arbitrary real time. -/
noncomputable section
namespace Gravity
open Matrix Parallel
open scoped Matrix.Norms.Operator

theorem scalar_ivp {f : ℝ → ℝ} (hf : Continuous f) (s a b : ℝ) :
    ∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧ y s = a ∧ deriv y s = b ∧
      ∀ t, HasDerivAt (deriv y) (-(f t * y t)) t := by
  let D : ℝ → Mat 1 := fun t => f t • (1 : Mat 1)
  have hc : Continuous D := hf.smul continuous_const
  obtain ⟨z,hz,hz'⟩ := Parallel.exists_global_state hc s (fun _ => a,fun _ => b)
  let y (t : ℝ) := (z t).1 0
  let v (t : ℝ) := (z t).2 0
  have dy (t : ℝ) : HasDerivAt y (v t) t := hasDerivAt_pi.mp
    ((ContinuousLinearMap.fst ℝ (Parallel.FieldVec 1) (Parallel.FieldVec 1)).hasFDerivAt.comp_hasDerivAt t (hz' t)) 0
  have dv (t : ℝ) : HasDerivAt v (-(f t * y t)) t := by
    have hh := hasDerivAt_pi.mp
      ((ContinuousLinearMap.snd ℝ (Parallel.FieldVec 1) (Parallel.FieldVec 1)).hasFDerivAt.comp_hasDerivAt t (hz' t)) 0
    change HasDerivAt v ((-(D t *ᵥ (z t).1)) 0) t at hh
    rw [show D t = f t • (1 : Mat 1) from rfl,Matrix.smul_mulVec,Matrix.one_mulVec] at hh
    exact hh
  have he : deriv y = v := funext (fun t => (dy t).deriv)
  refine ⟨y,?_,by simp [y,hz],by simp [he,v,hz],?_⟩
  · exact contDiff_pi.mp (Parallel.globalField_of_state hc hz').1 0
  · rwa [he]

end Gravity
