import Grail.Order.Action

/-!
# Quadratic thresholds, broken paths and recovery of their mixed coefficients
-/

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y Z : ℝ → FieldVec n}
  {a b : ℝ} {x z : FieldVec n}

abbrev Times (n : ℕ) := ℝ → ℝ → FieldVec n → FieldVec n → ℝ

def flight (R : Point n → Point n → Prop) : Times n :=
  fun a b x z => sInf {c | R (co a 0 x) (co b c z)}

theorem reach_threshold (hd : Continuous D) (hb : WholeBeam B D)
    (hy : GlobalField D Y) (hab : a < b) (hx : Y a = x) (hz : Y b = z) (v w : ℝ) :
    Reach (g D) (co a v x) (co b w z) ↔
      (z ⬝ᵥ deriv Y b - x ⬝ᵥ deriv Y a)/2 ≤ w - v := by
  rw [reach_unequal_u hd hb hy hab hx hz]
  simp only [offset,trans_co,co]
  constructor <;> intro h <;> linarith

theorem flight_action (hd : Continuous D) (hb : WholeBeam B D)
    (hy : GlobalField D Y) (hab : a < b) (hx : Y a = x) (hz : Y b = z) :
    flight (Reach (g D)) a b x z = (z ⬝ᵥ deriv Y b - x ⬝ᵥ deriv Y a)/2 := by
  unfold flight
  simp only [reach_threshold hd hb hy hab hx hz,sub_zero]
  exact csInf_Ici

theorem flight_iff (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b)
    (x z : FieldVec n) (v w : ℝ) :
    Reach (g D) (co a v x) (co b w z) ↔ flight (Reach (g D)) a b x z ≤ w - v := by
  obtain ⟨Y,hy,hx,hz⟩ := field_endpoints hd hab (ha _ _) x z
  rw [flight_action hd hb hy hab hx hz,reach_threshold hd hb hy hab hx hz]

theorem flight_wronskian (hs : ∀ t, (D t).IsSymm) (hy : GlobalField D Y)
    (hz : GlobalField D Z) (a b : ℝ) :
    Y a ⬝ᵥ deriv Z a - Z a ⬝ᵥ deriv Y a =
      Y b ⬝ᵥ deriv Z b - Z b ⬝ᵥ deriv Y b := by
  let W (t : ℝ) := Y t ⬝ᵥ deriv Z t - Z t ⬝ᵥ deriv Y t
  have he (t : ℝ) : HasDerivAt W 0 t := by
    have d₁ := (hy.1.differentiable (by norm_num) t).hasDerivAt
    have d₂ := (hz.1.differentiable (by norm_num) t).hasDerivAt
    apply ((dot_deriv d₁ (hz.2 t)).fun_sub (dot_deriv d₂ (hy.2 t))).congr_deriv
    rw [dotProduct_neg,dotProduct_neg,symm_dot (hs t) (Y t) (Z t),
        dotProduct_comm (deriv Y t),dotProduct_comm (_ *ᵥ _),sub_self]
  exact is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) a b

theorem flight_polarization (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (hy : GlobalField D Y) (hz : GlobalField D Z) (hab : a < b) :
    flight (Reach (g D)) a b (Y a + Z a) (Y b + Z b) -
      flight (Reach (g D)) a b (Y a - Z a) (Y b - Z b) =
      2 * (Z b ⬝ᵥ deriv Y b - Z a ⬝ᵥ deriv Y a) := by
  have hm : GlobalField D (fun t => Y t - Z t) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using hy.add (hz.smul (-1))
  have hp := hy.add hz
  have he := flight_wronskian hs hy hz a b
  rw [flight_action hd hb hp hab rfl rfl,flight_action hd hb hm hab rfl rfl]
  have dp (t : ℝ) : deriv (fun s => Y s + Z s) t = deriv Y t + deriv Z t :=
    (((hy.1.differentiable (by norm_num) t).hasDerivAt).fun_add
      (hz.1.differentiable (by norm_num) t).hasDerivAt).deriv
  have dm (t : ℝ) : deriv (fun s => Y s - Z s) t = deriv Y t - deriv Z t :=
    (((hy.1.differentiable (by norm_num) t).hasDerivAt).fun_sub
      (hz.1.differentiable (by norm_num) t).hasDerivAt).deriv
  simp only [dp,dm,add_dotProduct,sub_dotProduct,dotProduct_sub,dotProduct_add]
  linarith

theorem flight_difference (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hy : GlobalField D Y) (hab : a < b) (x z : FieldVec n) :
    flight (Reach (g D)) a b (Y a + x) (Y b + z) -
      flight (Reach (g D)) a b (Y a - x) (Y b - z) =
      2 * (z ⬝ᵥ deriv Y b - x ⬝ᵥ deriv Y a) := by
  obtain ⟨Z,hz,hx,he⟩ := field_endpoints hd hab (ha _ _) x z
  simpa only [hx,he] using flight_polarization hd hs hb hy hz hab

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y Z : ℝ → FieldVec n}
  {a b c : ℝ} {x z : FieldVec n}

def splitDelay (F : Times n) (x z : FieldVec n) (a b c : ℝ) :=
  ((F a b x (x-z) + F b c (x-z) x) - (F a b x (x+z) + F b c (x+z) x))/2

def crossDelay (F : Times n) (x z : FieldVec n) (a b : ℝ) :=
  F a b x z - F a b x 0 - F a b 0 z + F a b 0 0

def tick (F : Times n) (x : FieldVec n) (a b : ℝ) :=
  -(crossDelay F x x a b)⁻¹

theorem split_velocity (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D Y) (hz : GlobalField D Z)
    (hab : a < b) (hbc : b < c) (h₀ : Y a = x) (h₁ : Y b = x)
    (h₂ : Z b = x) (h₃ : Z c = x) (z : FieldVec n) :
    splitDelay (flight (Reach (g D))) x z a b c = z ⬝ᵥ deriv Z b - z ⬝ᵥ deriv Y b := by
  have he := flight_difference hd hs hb ha hy hab 0 z
  have hf := flight_difference hd hs hb ha hz hbc z 0
  simp only [h₀,h₁,h₂,h₃,zero_dotProduct,add_zero,sub_zero] at he hf
  unfold splitDelay
  linarith

theorem cross_velocity (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D Y)
    (hab : a < b) (h₀ : Y a = x) (h₁ : Y b = 0) (z : FieldVec n) :
    crossDelay (flight (Reach (g D))) x z a b = z ⬝ᵥ deriv Y b := by
  obtain ⟨Z,hz,ha',hb'⟩ := field_endpoints hd hab (ha _ _) 0 z
  have hj : GlobalField D (fun _ => 0) := by simpa using hy.smul 0
  have hm := hy.add hz
  have hp : (fun t => Y t + Z t) a = x := by simp [h₀,ha']
  have hq : (fun t => Y t + Z t) b = z := by simp [h₁,hb']
  have dp (t : ℝ) : deriv (fun s => Y s + Z s) t = deriv Y t + deriv Z t :=
    (((hy.1.differentiable (by norm_num) t).hasDerivAt).fun_add
      (hz.1.differentiable (by norm_num) t).hasDerivAt).deriv
  have he := flight_wronskian hs hy hz a b
  rw [crossDelay,flight_action hd hb hm hab hp hq,flight_action hd hb hy hab h₀ h₁,
    flight_action hd hb hz hab ha' hb',flight_action hd hb hj hab rfl rfl]
  simp only [h₀,h₁,ha',hb',dp,zero_dotProduct,dotProduct_add] at he ⊢
  linarith

def basis (i : Fin n) : FieldVec n := Pi.single i 1

theorem basis_dot (i : Fin n) (z : FieldVec n) : basis i ⬝ᵥ z = z i := by
  simp [basis,single_dotProduct]

theorem basis_norm (i : Fin n) : ‖basis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j = i <;> simp [basis,h]

end Gravity.Plane
end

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
end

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
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Finset
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {a b d K : ℝ} {P : Grid}

def elapsed (F : Times n) (i : Fin n) (P : Grid) :=
  ∑ k ∈ range (P.n+1), tick F (basis i) (P.mark k) (P.mark (k+1))

def relay (F : Times n) (i j : Fin n) (P : Grid) :=
  ∑ k ∈ range P.n, splitDelay F (basis j) (basis i)
    (P.mark k) (P.mark (k+1)) (P.mark (k+2))

theorem Fine.cell (h : Fine a b d P) (hk : 0 ≤ K) (hm : K*d^2 ≤ 1/12)
    {k : ℕ} (hi : k ≤ P.n) : K*(P.mark (k+1)-P.mark k)^2 ≤ 1/12 := by
  obtain ⟨hl,hu⟩ := h.2.2 k hi
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hl).le hu 2) hk).trans hm

theorem Fine.sum_control (h : Fine a b d P) (g T : ℕ → ℝ)
    (C : ℝ) (hc : 0 ≤ C)
    (he : ∀ k ≤ P.n, |g k - (T (k+1) - T k)| ≤ C * (P.mark (k+1) - P.mark k)^3) :
    |(∑ k ∈ range (P.n+1), g k) - (T (P.n+1)-T 0)| ≤ C*d^2*(b-a) := by
  rw [← sum_range_sub T,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ k ∈ range (P.n+1), C*d^2*(P.mark (k+1)-P.mark k) := by
      refine sum_le_sum fun k hk => ?_
      have hi := Nat.le_of_lt_succ (mem_range.mp hk)
      obtain ⟨hl,hu⟩ := h.2.2 k hi
      apply (he k hi).trans
      rw [pow_succ _ 2,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hl).le hu 2) hc)
        (sub_pos.mpr hl).le
    _ = _ := by rw [← mul_sum,sum_range_sub,h.1,h.2.1]

theorem relay_telescope (N : ℕ) (g L R : ℕ → ℝ) (h : ∀ k < N, g k = L (k+1) - R k) :
    (∑ k ∈ range N, g k) = (∑ k ∈ range (N+1), (L k - R k)) - L 0 + R N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ _ (N+1),h N (by omega),ih (fun k hk => h k (by omega))]
    ring

theorem elapsed_error (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K*d^2 ≤ 1/12)
    (hp : Fine a b d P) (i : Fin n) :
    |elapsed (flight (Reach (g D))) i P - (b-a)| ≤ 12*K * d^2 * (b-a) := by
  have he := hp.sum_control
    (fun k => tick (flight (Reach (g D))) (basis i) (P.mark k) (P.mark (k+1)))
    P.mark (12*K) (by positivity) (fun k hi =>
      (tick_short hd hs hb ha (hp.2.2 k hi).1 hk (fun s ht => h s (hp.sub hi ht))
        (hp.cell hk hm hi) i).2)
  rwa [hp.1,hp.2.1] at he

theorem relay_error (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K*d^2 ≤ 1/12)
    (hp : Fine a b d P) (i j : Fin n) :
    |relay (flight (Reach (g D))) i j P - tidalEntry D i j a b| ≤
      6*K^2 * d^2 * (b-a) + 12*K*d := by
  have hx (k : ℕ) (hi : k ≤ P.n) :=
    field_endpoints hd (hp.2.2 k hi).1 (ha _ _) (basis j) (basis j)
  choose! Y hY hY₀ hY₁ using hx
  let L (k : ℕ) := deriv (Y k) (P.mark k) i
  let R (k : ℕ) := deriv (Y k) (P.mark (k+1)) i
  let T (k : ℕ) := tidalEntry D i j a (P.mark k)
  have he (k : ℕ) (hi : k ≤ P.n) :
      |L k - R k - (T (k+1) - T k)| ≤ 6*K^2 * (P.mark (k+1) - P.mark k)^3 := by
    have hh : T k + tidalEntry D i j (P.mark k) (P.mark (k+1)) = T (k+1) :=
      entry_split hd i j _ _ _
    rw [← hh,add_sub_cancel_left]
    exact return_entry hd (hY k hi) (hp.2.2 k hi).1 hk
      (fun s ht => h s (hp.sub hi ht)) ((hp.cell hk hm hi).trans (by norm_num))
      i j (hY₀ k hi) (hY₁ k hi)
  have hw (k : ℕ) (hi : k ≤ P.n) (s : ℝ) (ht : s ∈ Icc (P.mark k) (P.mark (k+1))) :
      |deriv (Y k) s i| ≤ 6*K*d := by
    have hl := (return_bounds (hY k hi) (hp.2.2 k hi).1
      (by rw [hY₀ k hi]; exact basis_norm j) ((hY₁ k hi).trans (hY₀ k hi).symm)
      hk (fun t hr => h t (hp.sub hi hr)) ((hp.cell hk hm hi).trans (by norm_num)) ht).1
    exact (norm_le_pi_norm (deriv (Y k) s) i).trans
      (hl.trans (mul_le_mul_of_nonneg_left (hp.2.2 k hi).2 (by positivity)))
  have hL : |L 0| ≤ 6*K*d := hw 0 (Nat.zero_le _) _
    (left_mem_Icc.mpr (hp.2.2 0 (Nat.zero_le _)).1.le)
  have hR : |R P.n| ≤ 6*K*d := hw P.n le_rfl _ (right_mem_Icc.mpr (hp.2.2 _ le_rfl).1.le)
  have hh := hp.sum_control (fun k => L k - R k) T (6*K^2) (by positivity) he
  have h₀ : T 0 = 0 := by simp [T,tidalEntry,hp.1]
  have h₁ : T (P.n+1) = tidalEntry D i j a b := by simp only [T,hp.2.1]
  rw [h₀,h₁,sub_zero] at hh
  unfold relay
  rw [relay_telescope P.n _ L R]
  · rw [abs_le] at hh hL hR ⊢
    constructor <;> linarith
  · intro k hi
    have h₁ : k ≤ P.n := by omega
    have h₂ : k+1 ≤ P.n := by omega
    simpa only [basis_dot,L,R] using split_velocity hd hs hb ha (hY k h₁) (hY (k+1) h₂)
      (hp.2.2 k h₁).1 (hp.2.2 (k+1) h₂).1 (hY₀ k h₁) (hY₁ k h₁)
      (hY₀ (k+1) h₂) (hY₁ (k+1) h₂) (basis i)

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y Z : ℝ → FieldVec n}
  {a b c : ℝ} {x z : FieldVec n}

def coupler (F : Times n) (a b : ℝ) : Mat n :=
  Matrix.of fun i j => crossDelay F (basis i) (basis j) a b

def advance (F : Times n) (a b c : ℝ) (x : FieldVec n) :=
  (coupler F a c)⁻¹ *ᵥ (coupler F a b *ᵥ x)

theorem sub_global (hy : GlobalField D Y) (hz : GlobalField D Z) :
    GlobalField D (fun t => Y t - Z t) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hy.add (hz.smul (-1))

theorem sub_velocity (hy : GlobalField D Y) (hz : GlobalField D Z) (t : ℝ) :
    deriv (fun s => Y s - Z s) t = deriv Y t - deriv Z t :=
  (((hy.1.differentiable (by norm_num) t).hasDerivAt).fun_sub
    (hz.1.differentiable (by norm_num) t).hasDerivAt).deriv

theorem coupler_apply (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (i : Fin n) (x : FieldVec n) :
    (coupler (flight (Reach (g D))) a b *ᵥ x) i =
      crossDelay (flight (Reach (g D))) (basis i) x a b := by
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) (basis i) 0
  simp only [coupler,Matrix.mulVec,Matrix.of_apply,
    cross_velocity hd hs hb ha hy hab h₀ h₁,basis_dot]
  exact dotProduct_comm _ _

theorem cross_initial (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D Y)
    (hab : a < b) (h₀ : Y a = 0) (h₁ : Y b = x) (z : FieldVec n) :
    crossDelay (flight (Reach (g D))) z x a b = -(z ⬝ᵥ deriv Y a) := by
  obtain ⟨Z,hz,ha',hb'⟩ := field_endpoints hd hab (ha _ _) z 0
  rw [cross_velocity hd hs hb ha hz hab ha' hb']
  have he := flight_wronskian hs hy hz a b
  simp only [h₀,h₁,ha',hb',zero_dotProduct] at he
  linarith

theorem coupler_initial (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hy : GlobalField D Y) (hab : a < b) (h₀ : Y a = 0) (h₁ : Y b = x) :
    coupler (flight (Reach (g D))) a b *ᵥ x = -deriv Y a := by
  ext i
  rw [coupler_apply hd hs hb ha hab,cross_initial hd hs hb ha hy hab h₀ h₁,basis_dot]
  rfl

theorem coupler_injective (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) :
    Function.Injective (fun w => coupler (flight (Reach (g D))) a b *ᵥ w) := by
  intro x z hh
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) 0 x
  obtain ⟨Z,hz,h₂,h₃⟩ := field_endpoints hd hab (ha _ _) 0 z
  dsimp only at hh
  rw [coupler_initial hd hs hb ha hy hab h₀ h₁,coupler_initial hd hs hb ha hz hab h₂ h₃,
    neg_inj] at hh
  have he := (sub_global hy hz).vanish (s := a) hd (by rw [h₀,h₂,sub_self])
    (by rw [sub_velocity hy hz,hh,sub_self])
  simpa only [h₁,h₃,Pi.zero_apply,sub_eq_zero] using congrFun he b

theorem coupler_regular (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) :
    IsUnit (coupler (flight (Reach (g D))) a b).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hh
  obtain ⟨x,hx,h₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hh
  exact hx (coupler_injective hd hs hb ha hab (h₀.trans (Matrix.mulVec_zero _).symm))

theorem advance_eq (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D Y) (hab : a < b) (hbc : b < c)
    (h₀ : Y a = 0) (h₁ : Y b = x) :
    advance (flight (Reach (g D))) a b c x = Y c := by
  have hac := hab.trans hbc
  rw [advance,coupler_initial hd hs hb ha hy hab h₀ h₁,
    ← coupler_initial hd hs hb ha hy hac h₀ rfl]
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (coupler_regular hd hs hb ha hac),
    Matrix.one_mulVec]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {a b d K : ℝ}

theorem mesh_tendsto {f : Grid → ℝ} {x : ℝ} (E : ℝ → ℝ)
    (hc : Continuous E) (he : E 0 = 0)
    (h : ∀ d, K*d^2 ≤ 1/12 → ∀ P, Fine a b d P → |f P - x| ≤ E d) :
    Tendsto f (meshes a b) (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ : ∀ᶠ d : ℝ in 𝓝[>] 0, E d < ε :=
    (hc.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by rw [he]; exact hε))
  have hk : Continuous (fun d : ℝ => K*d^2) := by fun_prop
  have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, K*d^2 < 1/12 :=
    (hk.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by norm_num))
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hk',he'⟩ := (hp.and (h₁.and h₀)).exists
  refine meshes_eventually.mpr ⟨d,hd,fun P hp => ?_⟩
  rw [Real.dist_eq]
  exact (h d hk'.le P hp).trans_lt he'

theorem flight_limits (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (i j : Fin n) :
    Tendsto (elapsed (flight (Reach (g D))) i) (meshes a b) (𝓝 (b-a)) ∧
    Tendsto (relay (flight (Reach (g D))) i j) (meshes a b) (𝓝 (tidalEntry D i j a b)) := by
  obtain ⟨r,_,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hd.norm.continuousOn
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  have hh : ∀ s ∈ Icc a b, ‖D s‖ ≤ ‖D r‖ := fun _ h' => h h'
  constructor
  · exact mesh_tendsto (K := ‖D r‖) (fun d => 12 * ‖D r‖ * d^2 * (b-a))
      (by fun_prop) (by simp) fun _ hm _ hp =>
        elapsed_error hd hs hb ha (norm_nonneg _) hh hm hp i
  · exact mesh_tendsto (K := ‖D r‖) (fun d => 6 * ‖D r‖^2 * d^2 * (b-a) + 12 * ‖D r‖ * d)
      (by fun_prop) (by simp) fun _ hm _ hp =>
        relay_error hd hs hb ha (norm_nonneg _) hh hm hp i j

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {a b c d : ℝ} {P : Grid}

def networkSplit (F : Times n) (i j : Fin n) (a b c : ℝ) :=
  -((coupler F b c *ᵥ (basis j - advance F a b c (basis j))) i) -
    coupler F a b j i

def network (F : Times n) (i j : Fin n) (P : Grid) :=
  ∑ k ∈ range P.n, networkSplit F i j (P.mark k) (P.mark (k+1)) (P.mark (k+2))

theorem networkSplit_eq (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hbc : b < c) (i j : Fin n) :
    networkSplit (flight (Reach (g D))) i j a b c =
      splitDelay (flight (Reach (g D))) (basis j) (basis i) a b c := by
  obtain ⟨U,hu,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) 0 (basis j)
  obtain ⟨Y,hy,h₂,h₃⟩ := field_endpoints hd hab (ha _ _) (basis j) (basis j)
  obtain ⟨Z,hz,h₄,h₅⟩ := field_endpoints hd hbc (ha _ _) (basis j) (basis j)
  have he : coupler (flight (Reach (g D))) a b j i =
      deriv Y b i - deriv U b i := by
    simp only [coupler,Matrix.of_apply]
    rw [cross_velocity hd hs hb ha (sub_global hy hu) hab
      (by rw [h₂,h₀,sub_zero]) (by rw [h₃,h₁,sub_self]),
      basis_dot,sub_velocity hy hu,Pi.sub_apply]
  rw [networkSplit,advance_eq hd hs hb ha hu hab hbc h₀ h₁,he,
    coupler_apply hd hs hb ha hbc,
    cross_initial hd hs hb ha (sub_global hz hu) hbc
      (by rw [h₄,h₁,sub_self]) (by rw [h₅]),
    split_velocity hd hs hb ha hy hz hab hbc h₂ h₃ h₄ h₅,
    sub_velocity hz hu,basis_dot,basis_dot,basis_dot,Pi.sub_apply]
  ring

theorem network_eq (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hp : Fine a b d P) (i j : Fin n) :
    network (flight (Reach (g D))) i j P = relay (flight (Reach (g D))) i j P := by
  apply sum_congr rfl
  intro k hk
  have he := mem_range.mp hk
  exact networkSplit_eq hd hs hb ha (hp.2.2 k (by omega)).1
    (hp.2.2 (k+1) (by omega)).1 i j

theorem network_limits (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (i j : Fin n) :
    Tendsto (elapsed (flight (Reach (g D))) i) (meshes a b) (𝓝 (b-a)) ∧
    Tendsto (network (flight (Reach (g D))) i j) (meshes a b) (𝓝 (tidalEntry D i j a b)) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  obtain ⟨h₀,h₁⟩ := flight_limits hd hs ha hab i j
  refine ⟨h₀,h₁.congr' ?_⟩
  exact meshes_eventually.mpr ⟨1,one_pos,fun _ hp => (network_eq hd hs hb ha hp i j).symm⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {φ : ℝ → ℝ} {H F : Times n}
  {a b c d A : ℝ} {P : Grid}

def Rescaled (H F : Times n) (φ : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ a b, a < b → coupler H a b = A • coupler F (φ a) (φ b)

theorem Rescaled.tick_eq (h : Rescaled H F φ A) (hab : a < b) (i : Fin n) :
    tick H (basis i) a b = A⁻¹ * tick F (basis i) (φ a) (φ b) := by
  change -((coupler H a b i i)⁻¹) = A⁻¹ * -((coupler F (φ a) (φ b) i i)⁻¹)
  rw [h a b hab,Matrix.smul_apply,smul_eq_mul,mul_inv,mul_neg]

theorem Rescaled.advance_eq (h : Rescaled H F φ A) (hA : 0 < A) (hab : a < b)
    (hbc : b < c) (hu : IsUnit (coupler F (φ a) (φ c)).det) (x : FieldVec n) :
    advance H a b c x = advance F (φ a) (φ b) (φ c) x := by
  let _ : Invertible A := invertibleOfNonzero hA.ne'
  rw [advance,advance,h a c (hab.trans hbc),h a b hab,Matrix.inv_smul _ A hu,
    Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,invOf_mul_self,one_smul]

theorem Rescaled.split_eq (h : Rescaled H F φ A) (hA : 0 < A) (hab : a < b)
    (hbc : b < c) (hu : IsUnit (coupler F (φ a) (φ c)).det) (i j : Fin n) :
    networkSplit H i j a b c = A * networkSplit F i j (φ a) (φ b) (φ c) := by
  rw [networkSplit,networkSplit,h.advance_eq hA hab hbc hu,
    h b c hbc,h a b hab,Matrix.smul_mulVec,Pi.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul]
  ring

theorem Rescaled.elapsed_eq (h : Rescaled H F φ A) (hp : Fine a b d P) (i : Fin n) :
    elapsed H i P = A⁻¹ * elapsed F i (relabel φ P) := by
  unfold elapsed
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  exact h.tick_eq (hp.2.2 k (Nat.le_of_lt_succ (mem_range.mp hk))).1 i

theorem Rescaled.network_eq (h : Rescaled H F φ A) (hA : 0 < A)
    (hs : StrictMono φ) (hu : ∀ a b, a < b → IsUnit (coupler F a b).det)
    (hp : Fine a b d P) (i j : Fin n) :
    network H i j P = A * network F i j (relabel φ P) := by
  unfold network
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have he := mem_range.mp hk
  have h₀ := (hp.2.2 k (by omega)).1
  have h₁ := (hp.2.2 (k+1) (by omega)).1
  exact h.split_eq hA h₀ h₁ (hu _ _ (hs (h₀.trans h₁))) i j

theorem Rescaled.readings (h : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hc : Continuous φ) (ht : StrictMono φ)
    (hab : a < b) (i j : Fin n) :
    Tendsto (elapsed H i) (meshes a b) (𝓝 (A⁻¹ * (φ b - φ a))) ∧
    Tendsto (network H i j) (meshes a b) (𝓝 (A * tidalEntry D i j (φ a) (φ b))) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  have hu := fun a b hab => coupler_regular hd hs hb ha (a := a) (b := b) hab
  obtain ⟨h₀,h₁⟩ := network_limits hd hs ha (ht hab) i j
  have hp : ∀ᶠ P in meshes a b, Fine a b 1 P :=
    meshes_eventually.mpr ⟨1,one_pos,fun _ h => h⟩
  have he := meshes_relabel hc ht a b
  exact ⟨((h₀.comp he).const_mul A⁻¹).congr' (hp.mono fun _ hr => (h.elapsed_eq hr i).symm),
    ((h₁.comp he).const_mul A).congr' (hp.mono fun _ hr =>
      (h.network_eq hA ht hu hr i j).symm)⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Parallel
open Matrix Filter MeasureTheory Set Module
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {c : ℝ}

def changeClock (c d : ℝ) (D : ℝ → Mat n) (t : ℝ) : Mat n :=
  c^2 • D (c*t+d)

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {a b : ℝ} {ψ : ℝ → FieldVec n → ℝ} {H : Times n}

def spanRead (H : Times n) (i : Fin n) (a b : ℝ) :=
  limUnder (meshes a b) (elapsed H i)

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {a b A : ℝ} {H F : Times n}

def networkBlock (H : Times n) (a b : ℝ) : Mat n :=
  Matrix.of fun i j => limUnder (meshes a b) (network H i j)

theorem Rescaled.span_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (hab : a < b) :
    spanRead H i a b = A⁻¹ * (φ b - φ a) := by
  have := meshes_neBot hab
  exact (hf.readings hA hd hs ha φ.continuous φ.strictMono hab i i).1.limUnder_eq

theorem Rescaled.block_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) :
    networkBlock H a b = A • ∫ s in φ a..φ b, D s := by
  have := meshes_neBot hab
  ext i j
  have he : tidalEntry D i j (φ a) (φ b) = (∫ s in φ a..φ b, D s) i j :=
    (eval i j).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      (hd.intervalIntegrable (φ a) (φ b))
  exact (hf.readings hA hd hs ha φ.continuous φ.strictMono hab i j).2.limUnder_eq.trans
    (congrArg (A * ·) he)

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {a b : ℝ} {W : ℝ ≃o ℝ}

def Shift (W : ℝ ≃o ℝ) (r : ℝ) : Prop :=
  ∀ x, W (x+r) = W x + W r - W 0

theorem Shift.sub (ha : Shift W a) (hb : Shift W b) : Shift W (a-b) := by
  intro x
  have he := hb (x+(a-b))
  have hf := hb (a-b)
  rw [show x+(a-b)+b = x+a by ring,ha] at he
  rw [sub_add_cancel] at hf
  linarith

theorem shift_closed (W : ℝ ≃o ℝ) : IsClosed {r | Shift W r} := by
  have he : {r | Shift W r} = ⋂ x : ℝ, {r | W (x+r) = W x + W r - W 0} := by
    ext r
    simp [Shift]
  rw [he]
  refine isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact W.continuous.comp (continuous_const.add continuous_id)
  · exact (continuous_const.add W.continuous).sub continuous_const

theorem affine_of_shifts {f : ℝ → ℝ}
    (ho : ∀ᶠ s in atTop, Shift W (f s))
    (hf : Tendsto (fun s => f s + s) atTop (𝓝 0)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, W x = A*x + W 0 := by
  have hh (r : ℝ) : Shift W r := by
    have hg : Tendsto (fun t : ℝ => t+r) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have hm : Tendsto (fun t => f t - f (t+r)) atTop (𝓝 r) := by
      have ht := (hf.sub (hf.comp hg)).add_const r
      rw [sub_zero,zero_add] at ht
      exact ht.congr (fun t => by simp only [Function.comp_apply]; ring)
    exact (shift_closed W).mem_of_tendsto hm
      ((ho.and (hg.eventually ho)).mono fun _ h => h.1.sub h.2)
  let L : ℝ →+ ℝ :=
    { toFun := fun x => W x - W 0
      map_zero' := sub_self _
      map_add' := fun a b => by rw [hh b]; ring }
  have hc : Continuous L := W.continuous.sub continuous_const
  refine ⟨W 1 - W 0,sub_pos.mpr (W.strictMono zero_lt_one),fun x => ?_⟩
  have he := map_real_smul L hc x 1
  simp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smul_eq_mul,mul_one] at he
  linarith

theorem cross_asymptotic (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (i : Fin n) :
    Tendsto (fun t : ℝ =>
      crossDelay (flight (Reach (g D))) (basis i) (basis i) 0 t⁻¹ + t) atTop (𝓝 0) := by
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hd.norm.continuousOn
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hm : Tendsto (fun t : ℝ => ‖D r‖ * (t⁻¹)^2) atTop (𝓝 0) := by
    simpa using (hi.pow 2).const_mul ‖D r‖
  have hn : Tendsto (fun t : ℝ => 6 * ‖D r‖ * t⁻¹) atTop (𝓝 0) := by
    simpa using hi.const_mul (6 * ‖D r‖)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,hi.eventually (gt_mem_nhds zero_lt_one),
    hm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hn.eventually (gt_mem_nhds hε)] with t ht ht' hM hε'
  have ht₀ := inv_pos.mpr ht
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd ht₀ (ha _ _) (basis i) 0
  have hk : ∀ s ∈ Icc 0 t⁻¹, ‖D s‖ ≤ ‖D r‖ :=
    fun s hs' => hr ⟨hs'.1,hs'.2.trans (le_of_lt ht')⟩
  have hw := short_velocity hy ht₀ (by rw [h₀]; exact basis_norm i)
    (by rw [h₁]; simp) (norm_nonneg _) hk (by rw [sub_zero]; exact le_of_lt hM)
    (right_mem_Icc.mpr ht₀.le) i
  rw [Real.dist_eq,sub_zero,cross_velocity hd hs hb ha hy ht₀ h₀ h₁,basis_dot]
  apply lt_of_le_of_lt _ hε'
  simpa [h₀,h₁,basis,neg_div,sub_eq_add_neg] using hw

end Gravity.Plane
end
