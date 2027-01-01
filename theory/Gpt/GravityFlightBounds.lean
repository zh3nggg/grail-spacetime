import Gpt.GravityCausalJacobi
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Quantitative estimates for a short segment with two prescribed
endpoints. Only the operator norm of D on that segment is needed.
All transverse norms here are the sup norm on Fin n → ℝ.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {Y : ℝ → FieldVec n}
  {a b K M t : ℝ}

theorem secant_velocity (hy : GlobalField D Y) (hab : a < b)
    (hM : 0 ≤ M) (h : ∀ s ∈ Icc a b, ‖D s *ᵥ Y s‖ ≤ M)
    (ht : t ∈ Icc a b) (i : Fin n) :
    |deriv Y t i - (Y b i - Y a i)/(b-a)| ≤ M * (b-a) := by
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun s => Y s i) (fun s => deriv Y s i)
    hab ((continuous_pi_iff.mp hy.1.continuous i).continuousOn)
    (fun s _ => hasDerivAt_pi.mp (hy.1.differentiable (by norm_num) s).hasDerivAt i)
  rw [← he]
  have hv : ‖deriv Y t - deriv Y r‖ ≤ M * ‖t-r‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hy.2 s).differentiableAt)
      (fun s hs => by rw [(hy.2 s).deriv,norm_neg]; exact h s hs)
      (Ioo_subset_Icc_self hr) ht
  have hh : ‖t-r‖ ≤ b-a := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hr.1,hr.2,ht.1,ht.2]
  exact (norm_le_pi_norm (deriv Y t - deriv Y r) i).trans
    (hv.trans (mul_le_mul_of_nonneg_left hh hM))

theorem endpoint_bound (hy : GlobalField D Y) (hab : a < b)
    (ha : ‖Y a‖ ≤ 1) (hb : ‖Y b‖ ≤ 1) (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc a b, ‖D s *ᵥ Y s‖ ≤ M) (ht : t ∈ Icc a b) :
    ‖Y t‖ ≤ 3 + M * (b-a)^2 := by
  have hd := sub_pos.mpr hab
  have hv : ∀ s ∈ Icc a b, ‖deriv Y s‖ ≤ M * (b-a) + 2/(b-a) := by
    intro s hs
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh : |(Y b i - Y a i)/(b-a)| ≤ 2/(b-a) := by
      rw [abs_div,abs_of_pos hd]
      exact div_le_div_of_nonneg_right ((norm_le_pi_norm (Y b - Y a) i).trans
        ((norm_sub_le _ _).trans (by linarith))) hd.le
    rw [Real.norm_eq_abs]
    have he := (abs_sub_abs_le_abs_sub _ _).trans (secant_velocity hy hab hM h hs i)
    linarith
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hy.1.differentiable (by norm_num) s) hv (left_mem_Icc.mpr hab.le) ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at he
  have hi := he.trans (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a)) (by positivity))
  rw [add_mul,div_mul_cancel₀ _ hd.ne'] at hi
  linarith [norm_sub_norm_le (Y t) (Y a)]

theorem short_velocity (hy : GlobalField D Y) (hab : a < b)
    (ha : ‖Y a‖ ≤ 1) (hb : ‖Y b‖ ≤ 1) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K * (b-a)^2 ≤ 1/2)
    (ht : t ∈ Icc a b) (i : Fin n) :
    |deriv Y t i - (Y b i - Y a i)/(b-a)| ≤ 6*K * (b-a) := by
  obtain ⟨r,hr,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    hy.1.continuous.norm.continuousOn
  have hw (s : ℝ) (hs : s ∈ Icc a b) : ‖D s *ᵥ Y s‖ ≤ K * ‖Y r‖ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul (h s hs) (hh hs) (norm_nonneg _) hk)
  have hp := endpoint_bound hy hab ha hb (mul_nonneg hk (norm_nonneg _)) hw hr
  have hh' : ‖Y r‖ ≤ 6 := by
    linarith [mul_le_mul_of_nonneg_right hm (norm_nonneg (Y r))]
  exact secant_velocity (M := 6*K) hy hab (by positivity)
    (fun s hs => (hw s hs).trans (by rw [mul_comm 6]; gcongr)) ht i

theorem return_bounds (hy : GlobalField D Y) (hab : a < b)
    (ha : ‖Y a‖ ≤ 1) (he : Y b = Y a) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K * (b-a)^2 ≤ 1/2) (ht : t ∈ Icc a b) :
    ‖deriv Y t‖ ≤ 6*K * (b-a) ∧ ‖Y t - Y a‖ ≤ 6*K * (b-a)^2 := by
  have hd := sub_pos.mpr hab
  have hv : ∀ s ∈ Icc a b, ‖deriv Y s‖ ≤ 6*K * (b-a) := by
    intro s hs
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simpa [he] using short_velocity hy hab ha (by rw [he]; exact ha) hk h hm hs i
  refine ⟨hv t ht,?_⟩
  have hl := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hy.1.differentiable (by norm_num) s) hv (left_mem_Icc.mpr hab.le) ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hl
  rw [sq,← mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a)) (by positivity))

end Gravity.Plane
