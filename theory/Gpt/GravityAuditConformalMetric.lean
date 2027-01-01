import Gpt.GravityAuditConformalChart

/-! The same causal identification has the explicit metric conformal factor ρ². -/
noncomputable section
namespace Gravity.Plane.Conformal
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {U ρ b : ℝ → ℝ} {n : ℕ}

def speed (ρ b : ℝ → ℝ) (p k : Point n) : Point n :=
  co (ρ (p u)^2 * k u)
    (k v - (deriv b (p u) * k u * (trans p ⬝ᵥ trans p) / 2 +
      b (p u) * (trans p ⬝ᵥ trans k)))
    ((-b (p u) * ρ (p u) * k u) • trans p + ρ (p u) • trans k)

theorem Chart.smooth (h : Chart U ρ b) :
    ContDiff ℝ ∞ (mapPoint U ρ b (n := n)) := by
  have hc : ContDiff ℝ ∞ (fun p : Point n => p u) := by fun_prop
  have hs : ContDiff ℝ ∞ (fun p : Point n => trans p ⬝ᵥ trans p) := by
    unfold dotProduct trans
    exact ContDiff.sum fun _ _ => by fun_prop
  apply contDiff_pi.mpr
  intro i
  cases i with
  | u => exact h.smoothU.comp hc
  | v =>
    exact (contDiff_apply ℝ (fun _ : Axis n => ℝ) v).sub
      (((h.smoothb.comp hc).mul hs).div_const 2)
  | w i => exact (h.smoothρ.comp hc).mul (contDiff_apply ℝ (fun _ : Axis n => ℝ) (w i))

theorem Chart.speed (h : Chart U ρ b) {P : ℝ → Point n} {t : ℝ} {k : Point n}
    (hp : HasDerivAt P k t) :
    HasDerivAt (fun s => mapPoint U ρ b (P s))
      (Conformal.speed ρ b (P t) k) t := by
  obtain ⟨hu,hv,hx⟩ := point_rate_iff.mp hp
  have hb := ((h.smoothb.differentiable (by simp) _).hasDerivAt).comp t hu
  refine point_rate_iff.mpr ⟨(h.clock _).comp t hu,?_,?_⟩
  · apply (hv.sub ((hb.mul (dot_deriv hx hx)).div_const 2)).congr_deriv
    simp only [Function.comp_apply,Conformal.speed,co,dotProduct_comm (trans k) (trans (P t))]
    ring
  · apply (((h.scale _).comp t hu).smul hx).congr_deriv
    simp only [Function.comp_apply,Conformal.speed,trans_co,neg_mul]
    abel

theorem metric_pair (U ρ b : ℝ → ℝ) (p k l : Point n) :
    pair (g 0) (mapPoint U ρ b p) (speed ρ b p k) (speed ρ b p l) =
      ρ (p u)^2 * pair (g (tide n b)) p k l := by
  simp only [pair_formula,speed,co,trans_co,profile,Pi.zero_apply,
    Matrix.zero_mulVec,dotProduct_zero,tide,isoR,isoQ,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_dotProduct,dotProduct_smul,
    add_dotProduct,dotProduct_add,smul_eq_mul,dotProduct_comm (trans k) (trans p)]
  ring

end Gravity.Plane.Conformal
