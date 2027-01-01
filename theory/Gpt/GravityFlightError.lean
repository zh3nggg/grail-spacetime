import Gpt.GravityFlightRelay
import Gpt.GravityFlightBounds

/-!
Short-leg errors for the order reconstruction. The tick error is
at most 12 K h³. A transverse velocity jump in one component has
error at most 6 K² h³. No derivatives of D or of its eigenvalues
appear in either estimate.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y : ℝ → FieldVec n}
  {a b K : ℝ}

theorem tick_algebra {F h : ℝ} (hh : 0 < h) (hk : 0 ≤ K) (hm : K*h^2 ≤ 1/12)
    (he : |F + 1/h| ≤ 6*K*h) :
    0 < -F⁻¹ ∧ |-F⁻¹ - h| ≤ 12*K * h^3 := by
  have hw := mul_le_mul_of_nonneg_right he hh.le
  have hx : |F + 1/h| * h = |F*h+1| := by
    calc
      _ = |F + 1/h| * |h| := by rw [abs_of_pos hh]
      _ = _ := by rw [← abs_mul,add_mul,div_mul_cancel₀ _ hh.ne']
  rw [hx] at hw
  have h₀ : F*h ≤ -1/2 := by linarith [(le_abs_self (F*h+1)).trans hw]
  have hn : F < 0 := neg_of_mul_neg_left (by linarith : F*h < 0) hh.le
  refine ⟨neg_pos.mpr (inv_lt_zero.mpr hn),?_⟩
  have hd : 1/2 ≤ |F*h| := by linarith [neg_le_abs (F*h)]
  have heq : -F⁻¹ - h = -(F*h+1)*h/(F*h) := by
    rw [eq_div_iff (mul_ne_zero hn.ne hh.ne')]
    rw [sub_mul,neg_mul,← mul_assoc,inv_mul_cancel₀ hn.ne]
    ring
  rw [heq,abs_div,abs_mul,abs_neg,abs_of_pos hh,div_le_iff₀ (by linarith : 0 < |F*h|)]
  apply le_trans (mul_le_mul_of_nonneg_right hw hh.le)
  calc
    _ = 12*K*h^3 * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem tick_short (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K * (b-a)^2 ≤ 1/12) (i : Fin n) :
    0 < tick (flight (Reach (g D))) (basis i) a b ∧
    |tick (flight (Reach (g D))) (basis i) a b - (b-a)| ≤ 12*K * (b-a)^3 := by
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) (basis i) 0
  unfold tick
  apply tick_algebra (sub_pos.mpr hab) hk hm
  rw [cross_velocity hd hs hb ha hy hab h₀ h₁,basis_dot]
  have hh := short_velocity hy hab (by rw [h₀]; exact basis_norm i)
    (by rw [h₁]; simp) hk h (by linarith) (right_mem_Icc.mpr hab.le) i
  simpa [h₀,h₁,basis,neg_div,sub_eq_add_neg] using hh

def tidalEntry (D : ℝ → Mat n) (i j : Fin n) (a b : ℝ) : ℝ :=
  ∫ t in a..b, D t i j

theorem entry_cont (hd : Continuous D) (i j : Fin n) : Continuous (fun t => D t i j) :=
  (eval i j).toContinuousLinearMap.continuous.comp hd

theorem entry_rate (hd : Continuous D) (i j : Fin n) (a t : ℝ) :
    HasDerivAt (tidalEntry D i j a) (D t i j) t :=
  intervalIntegral.integral_hasDerivAt_right ((entry_cont hd i j).intervalIntegrable _ _)
    ((entry_cont hd i j).stronglyMeasurableAtFilter _ _) (entry_cont hd i j).continuousAt

theorem entry_split (hd : Continuous D) (i j : Fin n) (a b c : ℝ) :
    tidalEntry D i j a b + tidalEntry D i j b c = tidalEntry D i j a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((entry_cont hd i j).intervalIntegrable _ _) ((entry_cont hd i j).intervalIntegrable _ _)

theorem return_entry (hd : Continuous D) (hy : GlobalField D Y) (hab : a < b)
    (hk : 0 ≤ K) (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K * (b-a)^2 ≤ 1/2)
    (i j : Fin n) (h₀ : Y a = basis j) (h₁ : Y b = basis j) :
    |deriv Y a i - deriv Y b i - tidalEntry D i j a b| ≤ 6*K^2 * (b-a)^3 := by
  let f (t : ℝ) := deriv Y t i + tidalEntry D i j a t
  have hf (t : ℝ) : HasDerivAt f (-((D t *ᵥ (Y t - basis j)) i)) t := by
    apply ((hasDerivAt_pi.mp (hy.2 t) i).fun_add (entry_rate hd i j a t)).congr_deriv
    simp [Matrix.mulVec_sub,basis,Matrix.mulVec_single]
    ring
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : ‖deriv f t‖ ≤ 6*K^2 * (b-a)^2 := by
    have hh := (return_bounds hy hab (by rw [h₀]; exact basis_norm j)
      (h₁.trans h₀.symm) hk h hm ht).2
    rw [h₀] at hh
    rw [(hf t).deriv,norm_neg]
    apply (norm_le_pi_norm _ i).trans
    apply (Matrix.linfty_opNorm_mulVec _ _).trans
    exact (mul_le_mul (h t ht) hh (norm_nonneg _) hk).trans_eq (by ring)
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hf s).differentiableAt) hbound (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr hab.le)
  rw [norm_sub_rev a b,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)] at he
  have heq : f a - f b = deriv Y a i - deriv Y b i - tidalEntry D i j a b := by
    simp [f,tidalEntry]
    ring
  rw [heq] at he
  exact he.trans_eq (by ring)

end Gravity.Plane
