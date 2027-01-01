import Gpt.GravityAuditOriginWindows
import Gpt.GravityWitness
import Mathlib.MeasureTheory.Group.Integral

/-! A compactly supported correction calibrates the total action while
preserving both tails of the selector. -/
noncomputable section
namespace Gravity.Origin
open MeasureTheory Set Filter Function
open scoped ContDiff Topology

variable {S : Set ℝ} {a b : ℝ}

theorem calibrated (hS : NullFsigma S) (ha : 0 < a) (hb : b < 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Integrable (isoQ 1 θ) ∧ (∫ t, isoQ 1 θ t) = -b ∧
      θ (-1) = a-b ∧ (∀ t ≥ 2, θ t = 0) ∧ (∀ t ≥ 0, 0 ≤ θ (-t)) ∧ ∀ x : ℝ,
      (x ∈ S → ∀ᶠ n in atTop, θ (-(center n - x)) = a-b) ∧
      (x ∉ S → ∃ᶠ n in atTop, θ (-(center n - x)) = 0) := by
  let d := a-b
  have hd : 0 < d := sub_pos.mpr (hb.trans ha)
  have he : 0 < -b/d^2 := div_pos (neg_pos.mpr hb) (pow_pos hd _)
  obtain ⟨f,fd,fi,ft,fr,fz,fo,fw⟩ := selective_plateau hS he
  let g := fun t => f t * f (2-t)
  have gd : ContDiff ℝ ∞ g := fd.mul (fd.comp (contDiff_const.sub contDiff_id))
  have g0 (t : ℝ) (ht : t ≤ 0) : g t = 0 := by simp [g,fz t ht]
  have g2 (t : ℝ) (ht : 2 ≤ t) : g t = 0 := by simp [g,fz (2-t) (by linarith)]
  have gi : Integrable (fun t => g t ^ 2) := by
    refine fi.mono' (gd.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold g
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [(fr (2-t)).1,(fr (2-t)).2])
  let J := ∫ t, g t ^ 2
  have hj : 0 < J :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1) (gd.continuous.pow 2) gi
      (fun _ => sq_nonneg _) (by norm_num [g,fo])
  let L := ∫ t, f t ^ 2
  have hl : 0 < -b - d^2 * L := by
    have hh : L * d^2 < -b := (lt_div_iff₀ (pow_pos hd _)).mp ft
    linarith
  let p := Real.sqrt ((-b - d^2 * L)/J)
  have hp : p^2 * J = -b - d^2 * L := by
    rw [show p^2 = _ from Real.sq_sqrt (div_pos hl hj).le,div_mul_cancel₀ _ hj.ne']
  let θ := fun t => d * f (-t) + p * g t
  have ht : ContDiff ℝ ∞ θ :=
    (contDiff_const.mul (fd.comp contDiff_id.neg)).add (contDiff_const.mul gd)
  have hs : isoQ 1 θ = fun t => d^2 * f (-t)^2 + p^2 * g t ^ 2 := by
    funext t
    rcases le_total t 0 with h | h
    · simp [isoQ,θ,g0 t h,mul_pow]
    · simp [isoQ,θ,fz (-t) (neg_nonpos.mpr h),mul_pow]
  have hf : Integrable (fun t => d^2 * f (-t)^2) := fi.comp_neg.const_mul _
  have hg : Integrable (fun t => p^2 * g t ^ 2) := gi.const_mul _
  have hleft (t : ℝ) (ht' : 0 ≤ t) : θ (-t) = d * f t := by
    simp [θ,g0 (-t) (neg_nonpos.mpr ht')]
  refine ⟨θ,ht,by rw [hs]; exact hf.add hg,?_,?_,?_,?_,?_⟩
  · rw [hs,integral_add hf hg,integral_const_mul,integral_const_mul,
        integral_neg_eq_self (fun t => f t ^ 2) volume]
    change d^2 * L + p^2 * J = -b
    linarith
  · rw [hleft 1 zero_le_one,fo,mul_one]
  · intro t h
    simp [θ,g2 t h,fz (-t) (by linarith)]
  · intro t h
    rw [hleft t h]
    exact mul_nonneg hd.le (fr t).1
  · intro x
    obtain ⟨k,hk⟩ := exists_nat_ge x
    have hx : ∀ᶠ n in atTop, 0 ≤ center n - x := by
      filter_upwards [eventually_ge_atTop k] with n hn
      exact sub_nonneg.mpr (hk.trans ((by exact_mod_cast hn : (k:ℝ) ≤ n).trans (center_large n)))
    constructor
    · intro hm
      filter_upwards [(fw x).1 hm,hx] with n hn hn'
      rw [hleft _ hn',hn,mul_one]
    · intro hm
      exact (((fw x).2 hm).and_eventually hx).mono fun n ⟨hn,hn'⟩ => by
        rw [hleft _ hn',hn,mul_zero]

end Gravity.Origin
