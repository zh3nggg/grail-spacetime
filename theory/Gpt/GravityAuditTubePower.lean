import Gpt.GravityAuditTubeWidth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
For the smooth family (1+t²)^(-p/2) the exact critical decay
exponent is two. Equality lies on the counterexample side.
-/
noncomputable section
namespace Gravity.Tube
open Real Set Filter

variable {p : ℝ}

def taper (p t : ℝ) : ℝ := 1 / (1 + t^2) ^ (p/2)

theorem taper_pos (p t : ℝ) : 0 < taper p t := by unfold taper; positivity

theorem taper_continuous (p : ℝ) : Continuous (taper p) := by
  apply continuous_const.div
  · exact (continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun t => Or.inl (by change 1 + t^2 ≠ 0; positivity))
  · intro t
    change (1+t^2)^(p/2) ≠ 0
    positivity

theorem taper_rate (hp : 0 ≤ p) : Wide (taper p) ↔ p < 2 := by
  have he (t : ℝ) : taper p (-t) = taper p t := by simp [taper]
  have hm (r : ℝ) (_hr : 1 ≤ r) (t : ℝ) (ht : t ∈ Icc (-r) r) :
      taper p r ≤ taper p t := by
    have hh : t^2 ≤ r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
    unfold taper
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  rw [wide_iff_symmetric he hm]
  constructor
  · intro h
    obtain ⟨R,_,hk⟩ := h 2 (by norm_num)
    by_contra! h'
    have hh := Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ 1+R^2 by linarith [sq_nonneg R]) (show 1 ≤ p/2 by linarith)
    rw [Real.rpow_one] at hh
    unfold taper at hk
    rw [one_div,inv_mul_eq_div] at hk
    have hc := (le_div_iff₀ (by positivity : 0 < (1+R^2)^(p/2))).mp hk
    linarith [sq_nonneg R]
  · intro hp' K _hK
    have hd : 0 < 1-p/2 := by linarith
    obtain ⟨R,hr,hk⟩ := ((eventually_ge_atTop (1:ℝ)).and
      ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2*K)))).exists
    have hh : 2*K ≤ (1+R^2)^(1-p/2) := hk.trans
      (Real.rpow_le_rpow (by linarith) (by nlinarith) hd.le)
    rw [Real.rpow_sub (by positivity),Real.rpow_one] at hh
    refine ⟨R,hr,?_⟩
    unfold taper
    rw [one_div,inv_mul_eq_div]
    have hc : 0 < (1+R^2)^(p/2) := by positivity
    apply (le_div_iff₀ hc).mpr
    nlinarith [(le_div_iff₀ hc).mp hh]

end Gravity.Tube
