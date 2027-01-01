import Gpt.GravityAuditPulseScalar

/-!
Differentiating a curved front in a characteristic direction.

The two terms of the shell are moving profiles of t ± |x|. Freezing
their normal turns each into a plane profile, annihilated by the wave
operator after convolution. Instead of Taylor expanding the discontinuous
profile, shift the time argument of the smooth kernel separately at each
spatial point. The shift, multiplied by the observation radius, is
uniformly bounded on the kernel support.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Front
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Convolution

local instance : Measure.IsAddHaarMeasure (volume : Measure Event) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Space))
  infer_instance

variable {F G f : Event → ℝ} {a b n x y : Space} {σ r t : ℝ}

structure Kernel (G : Event → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  compact : HasCompactSupport G
  domain : ∀ q, G q ≠ 0 → |q.1| + ‖q.2‖ ≤ 1/2

def conv (G f : Event → ℝ) (p : Event) := ∫ q, G q * f (p-q)

lemma Kernel.jet (h : Kernel G) (u : Event) : Kernel (d u G) := by
  refine ⟨d_smooth h.smooth u,h.compact.fderiv_apply ℝ u,?_⟩
  have hs : tsupport G ⊆ {p : Event | |p.1| + ‖p.2‖ ≤ 1/2} :=
    closure_minimal (fun p hp => h.domain p hp)
      (isClosed_le (continuous_fst.abs.add continuous_snd.norm) continuous_const)
  intro q hv
  exact hs (tsupport_fderiv_apply_subset ℝ u (subset_closure hv))

lemma Kernel.lin (h : Kernel G) (h' : Kernel F) (c : ℝ) : Kernel (fun p => G p - c * F p) := by
  refine ⟨h.smooth.sub (contDiff_const.mul h'.smooth),?_,?_⟩
  · have hs : HasCompactSupport ((fun _ : Event => c) * F) := h'.compact.mul_left
    exact h.compact.sub hs
  intro p hp
  by_cases hh : G p = 0
  · exact h'.domain p (fun hh' => hp (by simp [hh,hh']))
  exact h.domain p hh

lemma Kernel.add (h : Kernel G) (h' : Kernel F) : Kernel (fun p => G p + F p) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using h.lin h' (-1)

lemma Kernel.laplacian (h : Kernel G) : Kernel (lap G) := by
  have hi (i : Fin 3) : Kernel (spatial (axes i) (axes i) G) := (h.jet _).jet _
  have hx : lap G = fun p => spatial (axes 0) (axes 0) G p +
      spatial (axes 1) (axes 1) G p + spatial (axes 2) (axes 2) G p := by
    funext p; rw [lap,Fin.sum_univ_three]
  rw [hx]
  exact ((hi 0).add (hi 1)).add (hi 2)

lemma Kernel.box (h : Kernel G) : Kernel (wave G) := by
  simpa only [one_mul] using! h.laplacian.lin ((h.jet clock).jet clock) 1

lemma Kernel.conv_int (h : Kernel G) (hf : LocallyIntegrable f volume) (p : Event) :
    Integrable (fun q => G q * f (p-q)) :=
  h.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) h.smooth.continuous hf p

lemma Kernel.conv_smooth (h : Kernel G) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (conv G f) :=
  h.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) h.smooth hf

lemma Kernel.conv_d (h : Kernel G) (hf : LocallyIntegrable f volume) (u : Event) :
    d u (conv G f) = conv (d u G) f := by
  funext p
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have E := h.compact.hasFDerivAt_convolution_left L
    (h.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)) hf p
  have i := (h.compact.fderiv ℝ).convolutionExists_left (L.precompL Event)
    (h.smooth.fderiv_right (m:=∞) (by simp)).continuous hf p
  change fderiv ℝ (G ⋆[L, volume] f) p u = _
  rw [E.fderiv,convolution_def,ContinuousLinearMap.integral_apply i]
  rfl

lemma Kernel.conv_d2 (h : Kernel G) (hf : LocallyIntegrable f volume) (u : Event) :
    d u (d u (conv G f)) = conv (d u (d u G)) f := by
  rw [h.conv_d hf,(h.jet u).conv_d hf]

lemma Kernel.conv_wave (h : Kernel G) (hf : LocallyIntegrable f volume) :
    wave (conv G f) = conv (wave G) f := by
  funext p
  have hi (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      Integrable (fun q => spatial (axes i) (axes i) G q * f (p-q)) :=
    ((h.jet _).jet _).conv_int hf p
  have he (i : Fin 3) : spatial (axes i) (axes i) (conv G f) =
      conv (spatial (axes i) (axes i) G) f := h.conv_d2 hf (0,axes i)
  unfold wave
  rw [h.conv_d2 hf]
  simp only [conv,lap,sub_mul,Finset.sum_mul]
  rw [integral_sub (integrable_finsetSum _ hi) (((h.jet clock).jet clock).conv_int hf p),
    integral_finsetSum _ hi]
  exact congrArg (fun z => z - conv (d clock (d clock G)) f p)
    (Finset.sum_congr rfl fun i _ => congrFun (he i) p)

def pulse (s : ℝ) := if s ∈ Ico (-1:ℝ) 1 then s else 0
def radial (σ : ℝ) (p : Event) := pulse (p.1-σ*‖p.2‖)
def plane (n : Space) (p : Event) := pulse (p.1-⟪p.2,n⟫)

lemma pulse_meas : Measurable pulse :=
  Measurable.ite measurableSet_Ico measurable_id measurable_const

lemma pulse_abs (s : ℝ) : |pulse s| ≤ 1 := by
  unfold pulse
  split_ifs with h
  · exact abs_le.mpr ⟨h.1,h.2.le⟩
  simp

lemma pulse_mul (s : ℝ) : |pulse s * s| ≤ 1 := by
  by_cases h : s ∈ Ico (-1:ℝ) 1
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pulse_abs s)).trans (abs_le.mpr ⟨h.1,h.2.le⟩)
  simp [pulse,h]

lemma radial_input (σ : ℝ) : BoundedInput (radial σ) :=
  ⟨pulse_meas.comp (show Continuous (fun p : Event => p.1-σ*‖p.2‖) by fun_prop).measurable,
    fun _ => (Real.norm_eq_abs _).le.trans ((pulse_abs _).trans (by norm_num))⟩

lemma plane_input (n : Space) : BoundedInput (plane n) :=
  ⟨pulse_meas.comp (show Continuous (fun p : Event => p.1-⟪p.2,n⟫) by fun_prop).measurable,
    fun _ => (Real.norm_eq_abs _).le.trans ((pulse_abs _).trans (by norm_num))⟩

private lemma tangent (h : Kernel G) (n b : Space) :
    d (0,b) (conv G (plane n)) =
      fun p => -⟪b,n⟫ * d clock (conv G (plane n)) p := by
  let u : Event := (⟪b,n⟫,b)
  let P := conv G (plane n)
  have hc := h.conv_smooth (plane_input n).local_int
  funext p
  have he : (fun t : ℝ => P (p+t • u)) = (fun _ => P p) := by
    funext t
    unfold P conv
    apply integral_congr_ae
    filter_upwards with q
    have hh : plane n (p+t • u-q) = plane n (p-q) := by
      unfold plane
      simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul,inner_sub_left,inner_add_left,real_inner_smul_left,u]
      congr 1
      ring
    rw [hh]
  have hz : d u P p = 0 := by
    have hd := ray_deriv hc p u 0
    change HasDerivAt (fun t : ℝ => P (p+t • u)) (d u P (p+0 • u)) 0 at hd
    rw [he,zero_smul,add_zero] at hd
    exact hd.unique (hasDerivAt_const _ _)
  have hu : u = (0,b) + ⟪b,n⟫ • clock := by simp [clock,u,Prod.mk_add_mk]
  rw [hu,d,map_add,map_smul,smul_eq_mul] at hz
  change fderiv ℝ P p (0,b) = -⟪b,n⟫ * fderiv ℝ P p clock
  linarith

theorem plane_cancel (h : Kernel G) (hn : ‖n‖ = 1) (p : Event) :
    conv (wave G) (plane n) p = 0 := by
  rw [← h.conv_wave (plane_input n).local_int]
  let P := conv G (plane n)
  have hp := h.conv_smooth (plane_input n).local_int
  have ht := (d_smooth hp clock).differentiable (by simp)
  have hh (b : Space) : spatial b b P p = ⟪b,n⟫^2 * d clock (d clock P) p := by
    change d (0,b) (d (0,b) (conv G (plane n))) p = _
    rw [tangent h n b]
    have hd (a : Event) : d a (fun x => -⟪b,n⟫ * d clock (conv G (plane n)) x) p =
        -⟪b,n⟫ * d a (d clock (conv G (plane n))) p := by
      rw [d,fderiv_const_mul (ht p)]
      rfl
    rw [hd,d_comm hp (0,b) clock,tangent h n b,hd]
    unfold P
    ring
  change (∑ i : Fin 3, spatial (axes i) (axes i) P p) - d clock (d clock P) p = 0
  simp only [hh,← Finset.sum_mul,Gravity.Flash.coord_sq hn,one_mul,sub_self]


private lemma count_split (hr : 0 ≤ r) (w t : ℝ) :
    count w t (r^2) = step w (t-r) + step w (t+r) := by
  by_cases ht : t < w
  · have hh : 0 < (w-t)^2-r^2 ↔ t+r < w := by
      rw [sub_pos,sq_lt_sq₀ hr (sub_nonneg.mpr ht.le)]
      constructor <;> intro h <;> linarith
    simp [count,step,ht,show t-r < w by linarith,hh]
  have hh : (w-t)^2-r^2 < 0 ↔ t-r < w := by
    rw [sub_neg,← neg_sq (w-t),neg_sub,sq_lt_sq₀ (by linarith : 0 ≤ t-w) hr]
    constructor <;> intro h <;> linarith
  simp [count,step,ht,show ¬ t+r < w by linarith,hh]

private lemma pulse_steps (x : ℝ) :
    (step (-1) x - step 1 x)*x = -pulse x := by
  unfold step pulse
  simp only [mem_Ico]
  split_ifs <;> grind

theorem weighted_split (p : Event) :
    weighted raw p =
      radial 1 p * (p.1+‖p.2‖) + radial (-1) p * (p.1-‖p.2‖) := by
  rw [weighted,raw,signal,count_split (norm_nonneg _),count_split (norm_nonneg _)]
  simp only [weight,radial,one_mul,neg_one_mul,sub_neg_eq_add]
  linear_combination -(p.1+‖p.2‖) * pulse_steps (p.1-‖p.2‖) -
    (p.1-‖p.2‖) * pulse_steps (p.1+‖p.2‖)

private lemma radius_step (x y : Space) : |‖x-y‖-‖x‖| ≤ ‖y‖ := by
  simpa only [sub_sub_cancel_left,norm_neg] using abs_norm_sub_norm_le (x-y) x

lemma front_error (p q : Event) (hq : ‖q.2‖ ≤ 1) :
    |weighted raw (p-q) - 2*‖p.2‖ * (radial 1 (p-q) - radial (-1) (p-q))| ≤ 6 := by
  let z := p-q
  have he (σ : ℝ) (hσ : |σ| = 1) :
      |radial σ z * (z.1+σ*‖z.2‖) - 2*‖p.2‖ * (σ * radial σ z)| ≤ 3 := by
    rw [show radial σ z * (z.1+σ*‖z.2‖) - 2*‖p.2‖ * (σ * radial σ z) =
      pulse (z.1-σ*‖z.2‖) * (z.1-σ*‖z.2‖) + 2 * (σ * pulse (z.1-σ*‖z.2‖)) *
        (‖z.2‖-‖p.2‖) by unfold radial; ring]
    have hy : |‖z.2‖-‖p.2‖| ≤ 1 := (radius_step p.2 q.2).trans hq
    refine (abs_add_le _ _).trans ((add_le_add (pulse_mul _) ?_).trans (show (1:ℝ)+2 ≤ 3 by norm_num))
    rw [abs_mul,abs_mul,abs_mul,hσ,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) hy).trans
      (mul_le_of_le_one_right (by norm_num) (pulse_abs _))
  have h₁ := he 1 abs_one
  have h₂ := he (-1) (by norm_num)
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at h₁ h₂
  rw [weighted_split]
  change |radial 1 z * (z.1+‖z.2‖) + radial (-1) z * (z.1-‖z.2‖) -
    2*‖p.2‖ * (radial 1 z - radial (-1) z)| ≤ 6
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

private lemma normal (x : Space) : ∃ n : Space, ‖n‖ = 1 ∧ x = ‖x‖ • n := by
  by_cases hx : x = 0
  · exact ⟨axes 0,by simp,by simp [hx]⟩
  refine ⟨‖x‖⁻¹ • x,?_,(smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _).symm⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

def shift (x n y : Space) (σ : ℝ) := σ * (‖x-y‖-‖x‖ + ⟪y,n⟫)

lemma shift_bound (hn : ‖n‖ = 1) (hx : x = ‖x‖ • n) (hσ : |σ| = 1) (y : Space) :
    |shift x n y σ| ≤ 2*‖y‖ ∧ ‖x‖ * |shift x n y σ| ≤ ‖y‖^2 := by
  rw [shift,abs_mul,hσ,one_mul]
  constructor
  · refine (abs_add_le _ _).trans ?_
    have hi := abs_real_inner_le_norm y n
    rw [hn,mul_one] at hi
    linarith [radius_step x y]
  have he : ⟪x,y⟫ = ‖x‖ * ⟪y,n⟫ := by
    calc
      _ = ⟪‖x‖ • n,y⟫ := congrArg (fun z : Space => ⟪z,y⟫) hx
      _ = _ := by rw [real_inner_smul_left,real_inner_comm n y]
  have hi := norm_sub_sq_real x y
  rw [he] at hi
  have hu : (‖x-y‖-‖x‖)^2 ≤ ‖y‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (radius_step x y) _
  have heq := abs_mul ‖x‖ (‖x-y‖-‖x‖+⟪y,n⟫)
  rw [abs_of_nonneg (norm_nonneg x)] at heq
  rw [← heq]
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg (‖x-y‖-‖x‖),sq_nonneg ‖y‖]

lemma shift_exact (hn : ‖n‖ = 1) (hx : x = ‖x‖ • n) (t s σ : ℝ) (y : Space) :
    radial σ ((t,x) - (s-shift x n y σ,y)) = plane (σ • n) ((t,x) - (s,y)) := by
  have he : ⟪x,n⟫ = ‖x‖ := by
    calc
      _ = ⟪‖x‖ • n,n⟫ := congrArg (fun z : Space => ⟪z,n⟫) hx
      _ = _ := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  simp only [radial,plane,shift,Prod.fst_sub,Prod.snd_sub,real_inner_smul_right,
    inner_sub_left,he]
  congr 1
  ring


private def envelope (M : ℝ) :=
  (Metric.closedBall (0:Event) 2).indicator (fun _ => M)

private lemma envelope_int (M : ℝ) : Integrable (envelope M) := by
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne

private lemma Kernel.modulus (h : Kernel G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖G y-G x‖ ≤ M*‖y-x‖ := by
  have hd := h.smooth.fderiv_right (m:=∞) (by simp)
  obtain ⟨L,hL⟩ := (h.compact.fderiv ℝ).exists_bound_of_continuousOn hd.continuous.continuousOn
  have hh (q : Event) (_ : q ∈ univ) : ‖fderiv ℝ G q‖ ≤ max L 0 := by
    by_cases hz : fderiv ℝ G q = 0
    · simp [hz]
    exact (hL q (subset_closure hz)).trans (le_max_left _ _)
  exact ⟨max L 0,le_max_right _ _,fun x y =>
    (convex_univ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h.smooth.differentiable (by simp) z) hh (mem_univ x) (mem_univ y)⟩

private lemma locate (h : Kernel G) (hn : ‖n‖ = 1) (hx : x = ‖x‖ • n)
    (hσ : |σ| = 1) {s : ℝ} (hd : G (s-shift x n y σ,y) ≠ G (s,y)) :
    (s,y) ∈ Metric.closedBall (0:Event) 2 ∧ ‖y‖ ≤ 1 := by
  have hh : |s| ≤ 2 ∧ ‖y‖ ≤ 1 := by
    by_cases hs : G (s,y) = 0
    · have hq : |s-shift x n y σ| + ‖y‖ ≤ 1/2 :=
        h.domain (s-shift x n y σ,y) (by rwa [← hs])
      have hu := (shift_bound hn hx hσ y).1
      constructor
      · have hb := abs_add_le (s-shift x n y σ) (shift x n y σ)
        rw [sub_add_cancel] at hb
        linarith [abs_nonneg (s-shift x n y σ),norm_nonneg y]
      linarith [abs_nonneg (s-shift x n y σ)]
    have hq : |s| + ‖y‖ ≤ 1/2 := h.domain (s,y) hs
    constructor <;> linarith [abs_nonneg s,norm_nonneg y]
  refine ⟨?_,hh.2⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le ((Real.norm_eq_abs s).le.trans hh.1) (hh.2.trans (by norm_num))

private lemma shift_majorant (h : Kernel G) (hn : ‖n‖ = 1) (hx : x = ‖x‖ • n)
    (hσ : |σ| = 1) {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ x y, ‖G y-G x‖ ≤ M*‖y-x‖) (t s : ℝ) (y : Space) :
    ‖‖x‖ * (G (s-shift x n y σ,y) * radial σ ((t,x) - (s-shift x n y σ,y)) -
        G (s,y) * plane (σ • n) ((t,x) - (s,y)))‖ ≤ envelope M (s,y) := by
  rw [shift_exact hn hx,← sub_mul]
  by_cases hd : G (s-shift x n y σ,y) = G (s,y)
  · rw [hd,sub_self,zero_mul,mul_zero,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hM) _
  obtain ⟨hp,hy⟩ := locate h hn hx hσ hd
  rw [envelope,Set.indicator_of_mem hp,norm_mul,norm_mul,Real.norm_eq_abs,abs_norm]
  have hu : ‖plane (σ • n) ((t,x) - (s,y))‖ ≤ 1 :=
    (Real.norm_eq_abs _).le.trans (pulse_abs _)
  have he := hL (s,y) (s-shift x n y σ,y)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_right_comm,sub_self,sub_self,
    zero_sub,norm_neg,norm_zero,Real.norm_eq_abs,max_eq_left (abs_nonneg _)] at he
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) hu).trans he)
    (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hM ((shift_bound hn hx hσ y).2.trans
    (by nlinarith [norm_nonneg y]))


private lemma integral_shift {f g H : Event → ℝ} (D : Space → ℝ) (R : ℝ)
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable H)
    (hb : ∀ t y, ‖R * (f (t-D y,y) - g (t,y))‖ ≤ H (t,y)) :
    ‖R * ((∫ q, f q) - ∫ q, g q)‖ ≤ ∫ q, H q := by
  let μ := (volume : Measure ℝ).prod (volume : Measure Space)
  change Integrable f μ at hf
  change Integrable g μ at hg
  change Integrable H μ at hh
  change ‖R * ((∫ q, f q ∂μ) - ∫ q, g q ∂μ)‖ ≤ ∫ q, H q ∂μ
  rw [integral_prod_symm _ hf,integral_prod_symm _ hg,integral_prod_symm _ hh,
    ← integral_sub hf.integral_prod_right hg.integral_prod_right,← integral_const_mul]
  apply norm_integral_le_of_norm_le hh.integral_prod_right
  filter_upwards [hf.prod_left_ae,hg.prod_left_ae,hh.prod_left_ae] with y hy hy' hy''
  have hs := integral_sub_right_eq_self (μ:=volume) (fun s => f (s,y)) (D y)
  rw [← hs,← integral_sub (hy.comp_sub_right (D y)) hy',← integral_const_mul]
  exact norm_integral_le_of_norm_le hy'' (Eventually.of_forall fun s => hb s y)

theorem rate (h : Kernel G) : ∃ C : ℝ, ∀ (p : Event) (σ : ℝ), |σ| = 1 →
    ‖‖p.2‖ * conv (wave G) (radial σ) p‖ ≤ C := by
  obtain ⟨M,hM,hL⟩ := h.box.modulus
  refine ⟨∫ q, envelope M q,?_⟩
  rintro ⟨t,x⟩ σ hσ
  obtain ⟨n,hn,hx⟩ := normal x
  have hn' : ‖σ • n‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,hσ,hn,mul_one]
  have hi := integral_shift (fun y => shift x n y σ) ‖x‖
    (h.box.conv_int (radial_input σ).local_int (t,x))
    (h.box.conv_int (plane_input (σ • n)).local_int (t,x))
    (envelope_int M) (shift_majorant h.box hn hx hσ hM hL t)
  change ‖‖x‖ * (conv (wave G) (radial σ) (t,x) - conv (wave G) (plane (σ • n)) (t,x))‖ ≤ _ at hi
  rwa [plane_cancel h hn',sub_zero] at hi

private lemma conv_residual (h : Kernel G) (p : Event) :
    ‖conv G (weighted raw) p - 2*‖p.2‖ * (conv G (radial 1) p - conv G (radial (-1)) p)‖ ≤
      ∫ q, ‖G q‖ * 6 := by
  have h₀ := h.conv_int (local_weight raw_input) p
  have h₁ := h.conv_int (radial_input 1).local_int p
  have h₂ := h.conv_int (radial_input (-1)).local_int p
  have h₃ : Integrable (fun q => G q * radial 1 (p-q) - G q * radial (-1) (p-q)) :=
    h₁.sub h₂
  unfold conv
  rw [← integral_sub h₁ h₂,← integral_const_mul,
    ← integral_sub h₀ (h₃.const_mul (2*‖p.2‖))]
  apply norm_integral_le_of_norm_le
    ((h.smooth.continuous.integrable_of_hasCompactSupport h.compact).norm.mul_const 6)
  filter_upwards with q
  by_cases hh : G q = 0
  · simp [hh]
  have hq : ‖q.2‖ ≤ 1 := by linarith [h.domain q hh,abs_nonneg q.1]
  rw [← mul_sub, mul_left_comm (2*‖p.2‖) (G q), ← mul_sub]
  rw [norm_mul,Real.norm_eq_abs (weighted raw (p-q) - _)]
  exact mul_le_mul_of_nonneg_left (front_error p q hq) (norm_nonneg _)

theorem wave_bound (h : Packet F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |wave F p| ≤ C := by
  obtain ⟨G,hg,hc,hd,rfl⟩ := h
  have hk : Kernel G := ⟨hg,hc,hd⟩
  obtain ⟨C,hC⟩ := rate hk
  let M := (∫ q, ‖wave G q‖ * 6) + 4*C
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro p
  apply le_trans _ (le_max_left _ _)
  change |wave (conv G (weighted raw)) p| ≤ M
  rw [hk.conv_wave (local_weight raw_input)]
  have he := conv_residual hk.box p
  have h₁ := hC p 1 abs_one
  have h₂ := hC p (-1) (by norm_num)
  rw [Real.norm_eq_abs] at he h₁ h₂
  unfold M
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]


theorem stress_bound (h : Packet F) (hs : ContDiff ℝ ∞ F) (x y : Space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |stress (wave F) x y p| ≤ C := by
  obtain ⟨A,hA,h₁⟩ := wave_bound ((h.jet (0,y)).jet (0,x))
  obtain ⟨B,hB,h₂⟩ := wave_bound h.laplacian
  refine ⟨A + |⟪x,y⟫| * B,by positivity,?_⟩
  intro p
  change |d (0,x) (d (0,y) (wave F)) p - ⟪x,y⟫ * lap (wave F) p| ≤ _
  rw [d_wave hs,d_wave (d_smooth hs _),lap_wave hs]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (h₁ p) (mul_le_mul_of_nonneg_left (h₂ p) (abs_nonneg _))

#print axioms plane_cancel
#print axioms rate
#print axioms wave_bound
#print axioms stress_bound

end Gravity.Flash.Pulse.Front
