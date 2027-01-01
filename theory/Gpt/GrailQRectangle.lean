import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! A rational function holomorphic in the upper half-plane and
O(|z|⁻²) at infinity has zero absolutely convergent real integral.
We need only the boundary formula on a finite rectangle. -/

noncomputable section
namespace Gravity.QEI.Cone

open Set Filter MeasureTheory Bornology
open scoped ENNReal Topology ContDiff

variable {f : ℂ → ℂ} {R A t s x y z : ℝ}

def Upper (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ f z

def Fast (f : ℂ → ℂ) : Prop :=
  ∃ r : ℝ, 1 ≤ r ∧ ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖^2 * ‖f z‖ ≤ M

lemma fast {a : ℂ} (h : Tendsto (fun z : ℂ => z^2*f z) (cobounded ℂ) (𝓝 a)) :
    Fast f := by
  have he : ∀ᶠ z : ℂ in cobounded ℂ, ‖z^2*f z‖ < ‖a‖+1 :=
    h.norm.eventually (gt_mem_nhds (by linarith : ‖a‖ < ‖a‖+1))
  obtain ⟨r,_,hr⟩ := hasBasis_cobounded_norm.eventually_iff.mp he
  refine ⟨max 1 r,le_max_left _ _,‖a‖+1,by positivity,?_⟩
  intro z hz
  have hh := hr (show r ≤ ‖z‖ from (le_max_right _ _).trans hz)
  rw [norm_mul,norm_pow] at hh
  exact hh.le

lemma Upper.cont (h : Upper f) : Continuous (fun t : ℝ => f t) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro t
  exact (h (t:ℂ) (by simp)).continuousAt.comp
    (Complex.continuous_ofReal.continuousAt (x := t))

lemma regular (h : Upper f) (hf : Fast f) : Integrable (fun t : ℝ => f t) := by
  obtain ⟨r,hr,M,_,hd⟩ := hf
  have hc : Continuous (fun t : ℝ => (1+t^2)*‖f t‖) :=
    (continuous_const.add (continuous_id.pow 2)).mul h.cont.norm
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    hc.continuousOn
  refine (integrable_inv_one_add_sq.const_mul (max (2*M) C)).mono'
    h.cont.aestronglyMeasurable ?_
  filter_upwards with t
  change ‖f t‖ ≤ max (2*M) C * (1+t^2)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  rcases le_total |t| r with ht|ht
  · have hh := hC t (abs_le.mp ht)
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans (le_max_right _ _))
  have hh := hd (t:ℂ) (by simpa using ht)
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  have hx : 1 ≤ t^2 := by
    simpa using pow_le_pow_left₀ zero_le_one (hr.trans ht) 2
  exact le_trans (by linarith only [hh,mul_le_mul_of_nonneg_right hx (norm_nonneg (f t))] :
    (1+t^2) * ‖f t‖ ≤ 2*M) (le_max_left _ _)

lemma rectangle (h : Upper f) (hr : 0 < R) :
    (∫ x in -R..R, f (x:ℂ)) =
      (∫ x in -R..R, f ((x:ℂ)+R*Complex.I)) -
      Complex.I * (∫ y in (0:ℝ)..R, f ((R:ℂ)+y*Complex.I)) +
      Complex.I * (∫ y in (0:ℝ)..R, f (((-R:ℝ):ℂ)+y*Complex.I)) := by
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ⟨-R,0⟩ ⟨R,R⟩ (by
      intro z hz
      have hy : z.im ∈ Set.uIcc (0:ℝ) R := hz.2
      rw [uIcc_of_le hr.le] at hy
      exact (h _ hy.1).differentiableWithinAt)
  simp only [Complex.ofReal_zero,zero_mul,add_zero,smul_eq_mul] at hh
  linear_combination hh

lemma side_estimate {M : ℝ} (h : Upper f) (hr : 0 < R)
    (hb : ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖^2 * ‖f z‖ ≤ M) :
    ‖∫ x in -R..R, f (x:ℂ)‖ ≤ 4*M/R := by
  have he (z : ℂ) (hz : R ≤ ‖z‖) : ‖f z‖ ≤ M/R^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hz _) (norm_nonneg _)).trans
      (hb z hz)
  have ht : ‖∫ x in -R..R, f ((x:ℂ)+R*Complex.I)‖ ≤ M/R^2 * |R - -R| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    apply he
    exact le_trans (by simp [abs_of_pos hr]) (Complex.abs_im_le_norm _)
  have hv (r : ℝ) (hh : |r| = R) :
      ‖Complex.I * (∫ y in (0:ℝ)..R, f ((r:ℂ)+y*Complex.I))‖ ≤ M/R^2 * |R-0| := by
    rw [norm_mul,Complex.norm_I,one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y _
    apply he
    exact le_trans (by simp [hh]) (Complex.abs_re_le_norm _)
  rw [rectangle h hr]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ht (hv R (abs_of_pos hr))))
      (hv (-R) (by simp [abs_of_pos hr]))).trans_eq ?_)
  rw [sub_zero,abs_of_pos hr,abs_of_pos (by linarith : 0 < R - -R)]
  field_simp
  ring

theorem upper_cancel (h : Upper f) (hf : Fast f) :
    Integrable (fun t : ℝ => f t) ∧ (∫ x : ℝ, f x) = 0 := by
  have hi := regular h hf
  refine ⟨hi,?_⟩
  have he := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨r,hr,M,_,hd⟩ := hf
  have ht : Tendsto (fun R : ℝ => (4*M)/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4*M)
  refine tendsto_nhds_unique he ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop r] with R hR
  exact side_estimate h (zero_lt_one.trans_le (hr.trans hR)) (fun z hz => hd z (hR.trans hz))

#print axioms regular
#print axioms upper_cancel

end Gravity.QEI.Cone
