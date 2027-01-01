import Gpt.GrailQFluxWeight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Compact annular tests are controlled by an integrable majorant
which is fixed before the propagation speed is selected. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {ψ : Vel → ℝ} {χ : ℝ → ℝ} {A B C : ℝ}

def tailSet (R : ℝ) : Set Chart := {p | R ≤ |p.1|}
def spent (S : Tensor) (o : Pt) (R : ℝ) :=
  ∫ p, (tailSet R).indicator (mask S o) p

lemma measurable_tail (R : ℝ) : MeasurableSet (tailSet R) :=
  (isClosed_le continuous_const continuous_fst.abs).measurableSet

lemma FiniteCone.small (h : FiniteCone S o) : Tendsto (spent S o) atTop (𝓝 0) := by
  let f (R : ℝ) := (tailSet R).indicator (mask S o)
  have he (R : ℝ) : Integrable (f R) := Integrable.indicator h (measurable_tail R)
  have ht (p : Chart) : Tendsto (fun R => f R p) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |p.1|] with R hR
    simp [f,tailSet,hR.not_ge]
  have hb (R : ℝ) (p : Chart) : ‖f R p‖ ≤ mask S o p := by
    have hh := mask_pos S o p
    by_cases hp : p ∈ tailSet R <;> simp [f,hp,Real.norm_eq_abs,abs_of_nonneg hh,hh]
  simpa only [spent,integral_zero] using!
    tendsto_integral_filter_of_dominated_convergence (mask S o)
      (Eventually.of_forall (fun R => (he R).aestronglyMeasurable))
      (Eventually.of_forall (fun R => Eventually.of_forall (hb R))) h
      (Eventually.of_forall ht)

lemma edge_int (h : C1 S) (o : Pt) (hc : ContDiff ℝ 1 χ)
    (hk : HasCompactSupport χ) (hp : ContDiff ℝ 1 ψ) (hδ : 0 < δ) :
    Integrable (edge S o χ ψ δ) := by
  have ha := product_support hk (show HasCompactSupport (fun v => ψ v * K δ v) from
    (K_compact hδ).mul_left)
  have he : edge S o χ ψ δ =
      (fun p : Chart => χ p.1 * (ψ p.2 * K δ p.2)) * (fun p => 2 * W S o p) := by
    funext p
    simp only [edge,Pi.mul_apply]
    ring
  rw [he]
  refine Continuous.integrable_of_hasCompactSupport ?_ ha.mul_right
  exact ((hc.continuous.comp continuous_fst).mul
    ((hp.continuous.mul (K_cont δ)).comp continuous_snd)).mul
      (continuous_const.mul (h.read_cont o))

lemma bulk_tail (S : Tensor) (o : Pt) (hp : Angular ψ A) (ht : Annulus χ R B)
    (hC : 1 ≤ C) (h : ∀ t, slope t ≤ C) (hδ : 0 < δ) (p : Chart) :
    |budget S o (test χ ψ δ) p + edge S o χ ψ δ p| ≤
      errorSize A B C * (tailSet R).indicator (mask S o) p := by
  rcases le_or_gt R |p.1| with hh|hh
  · rw [Set.indicator_of_mem (show p ∈ tailSet R from hh)]
    exact bulk_bound S o hp ht hC h hδ p
  obtain ⟨h₁,h₂⟩ := ht.vanish p.1 hh
  rw [test_decompose S o ht.smooth hp.smooth]
  simp [h₁,h₂,tailSet,hh.not_ge]

lemma integrate_tail {b g m : Chart → ℝ} (hb : Integrable b) (he : (∫ p, b p) = 0)
    (hg : Integrable g) (hm : Integrable m) (A : ℝ)
    (hh : ∀ p, |b p + g p| ≤ A * m p) : |∫ p, g p| ≤ A * ∫ p, m p := by
  have hx : (∫ p, b p + g p) = ∫ p, g p := by rw [integral_add hb hg,he,zero_add]
  rw [← hx,← integral_const_mul,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hb.add hg).norm (hm.const_mul _) (fun p => by
      simpa only [Real.norm_eq_abs] using hh p))

lemma test_closed (hp : Angular ψ A) (ht : Annulus χ R B) (hδ : 0 < δ) :
    ContDiff ℝ 1 (test χ ψ δ) ∧ HasCompactSupport (test χ ψ δ) := by
  constructor
  · unfold test
    exact (ht.smooth.comp contDiff_fst).mul ((hp.smooth.mul (H_smooth δ)).comp contDiff_snd)
  · unfold test
    exact product_support (χ := χ) (ψ := fun v => ψ v * H δ v) ht.compact
      (H_compact hδ).mul_left

theorem annular_bound (h : C1 S) (hc : Conserved S) (hm : FiniteCone S o)
    (hp : Angular ψ A) (ht : Annulus χ R B) (hC : 1 ≤ C) (hs : ∀ t, slope t ≤ C)
    (hδ : 0 < δ) :
    |∫ p, edge S o χ ψ δ p| ≤ errorSize A B C * spent S o R := by
  obtain ⟨hd,hk⟩ := test_closed hp ht hδ
  obtain ⟨hi,he⟩ := budget_zero h hc o hd hk
  have hj := edge_int h o ht.smooth ht.compact hp.smooth hδ
  have hu := Integrable.indicator hm (measurable_tail R)
  exact integrate_tail hi he hj hu _ (bulk_tail S o hp ht hC hs hδ)

#print axioms FiniteCone.small
#print axioms annular_bound

end Gravity.QEI.Flux

/-! Compact, even, monotone enlargements of a hard symmetric interval. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {N C : ℝ}

def η (R t : ℝ) := θ (2-t^2/R^2)

lemma η_smooth (R : ℝ) : ContDiff ℝ 1 (η R) :=
  θ_one.comp (contDiff_const.sub ((contDiff_id.pow 2).div_const _))

lemma η_even (R t : ℝ) : η R (-t) = η R t := by simp [η]
lemma η_pos (R t : ℝ) : 0 ≤ η R t := Real.smoothTransition.nonneg _
lemma η_le (R t : ℝ) : η R t ≤ 1 := Real.smoothTransition.le_one _

lemma η_core (hr : 0 < R) (ht : |t| ≤ R) : η R t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have he : t^2/R^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [abs_nonneg t,sq_abs t,ht]
  linarith

lemma η_off (hr : 0 < R) (ht : 2*R ≤ |t|) : η R t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have he : 2 ≤ t^2/R^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hr,sq_abs t,ht]
  linarith

lemma η_compact (hr : 0 < R) : HasCompactSupport (η R) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2*R)) (b := 2*R))
  intro t ht
  exact abs_le.mp (lt_of_not_ge (fun h => ht (η_off hr h))).le

lemma η_deriv (R t : ℝ) : deriv (η R) t = slope (2-t^2/R^2)*(-(2*t)/R^2) := by
  have hh := (θ_diff _).hasDerivAt.comp t
    ((((hasDerivAt_id' t).pow 2).div_const (R^2)).const_sub 2)
  simpa [η,Function.comp_def,Pi.pow_apply,slope,neg_div] using! hh.deriv

lemma η_down (R : ℝ) (ht : 0 ≤ t) : deriv (η R) t ≤ 0 := by
  rw [η_deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (slope_pos _)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

lemma η_flat (hr : 0 < R) (ht : |t| ≤ R) : deriv (η R) t = 0 := by
  have he : IsLocalMax (η R) t :=
    Eventually.of_forall (fun u => (η_le R u).trans_eq (η_core hr ht).symm)
  exact he.deriv_eq_zero

lemma η_rate (hc : 1 ≤ C) (h : ∀ t, slope t ≤ C) (R t : ℝ) :
    |t*deriv (η R) t| ≤ 4*C := by
  rw [η_deriv,show t*(slope (2-t^2/R^2)*(-(2*t)/R^2)) =
    -(2*(t^2/R^2)*slope (2-t^2/R^2)) by ring,abs_neg]
  rcases le_or_gt 2 (t^2/R^2) with hh|hh
  · rw [slope_left (by linarith : 2-t^2/R^2 ≤ 0),mul_zero,abs_zero]
    linarith
  have he : 0 ≤ t^2/R^2 := by positivity
  rw [abs_of_nonneg (mul_nonneg (by positivity) (slope_pos _))]
  exact mul_le_mul (by linarith) (h _) (slope_pos _) (by norm_num)

lemma gap_annulus (hc : 1 ≤ C) (h : ∀ t, slope t ≤ C) (hr : 0 < R) (hn : R ≤ N) :
    Annulus (fun t => η N t - η R t) R (8*C) := by
  have hn' := hr.trans_le hn
  have he (t : ℝ) : deriv (fun s => η N s - η R s) t = deriv (η N) t - deriv (η R) t :=
    (((η_smooth N).differentiable one_ne_zero t).hasDerivAt.sub
      ((η_smooth R).differentiable one_ne_zero t).hasDerivAt).deriv
  refine ⟨(η_smooth N).sub (η_smooth R),(η_compact hn').sub (η_compact hr),
    by linarith,?_,?_,?_⟩
  · intro t ht
    rw [he,η_flat hr ht.le,η_flat hn' (ht.le.trans hn),η_core hr ht.le,
      η_core hn' (ht.le.trans hn)]
    simp
  · intro t
    rw [abs_le]
    constructor <;> linarith [η_pos N t,η_pos R t,η_le N t,η_le R t]
  intro t
  rw [he,mul_sub]
  exact (abs_sub _ _).trans (by linarith only [η_rate hc h N t,η_rate hc h R t])

#print axioms gap_annulus

end Gravity.QEI.Flux

/-! Compare a timelike AWEC average with the same average truncated
smoothly at a large time R. The error is uniform as speed approaches 1. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {ψ : Vel → ℝ} {χ : ℝ → ℝ} {A B C : ℝ}

def full (S : Tensor) (o : Pt) (ψ : Vel → ℝ) (δ : ℝ) (p : Chart) :=
  2 * ψ p.2 * K δ p.2 * W S o p

lemma full_int (h : C1 S) (hm : FiniteCone S o) (hp : Angular ψ A)
    (hδ : 0 < δ) : Integrable (full S o ψ δ) := by
  obtain ⟨C,hC,hs⟩ := slope_cap
  have hc : Continuous (full S o ψ δ) :=
    ((continuous_const.mul (hp.smooth.continuous.comp continuous_snd)).mul
      ((K_cont δ).comp continuous_snd)).mul (h.read_cont o)
  refine (Integrable.const_mul hm (2 * 1 * (C/δ))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  by_cases hu : p ∈ inside
  · have hk : |K δ p.2| ≤ C/δ := by
      rw [abs_of_nonneg (K_nonneg hδ _)]
      exact div_le_div_of_nonneg_right (hs _) hδ.le
    rw [Real.norm_eq_abs,mask,Set.indicator_of_mem hu]
    exact polarized (polarized (polarized (show |(2:ℝ)| ≤ 2 by norm_num)
      (hp.abs_bound _)) hk) (W_bound S o (show a2 p.2 < 1 from hu).le)
  simp [mask,hu,full,K_off hδ (le_of_not_gt (show ¬ a2 p.2 < 1 from hu))]

lemma chart_integral {g : Chart → ℝ} (h : Integrable g) :
    (∫ p, g p) = ∫ v : Vel, ∫ t : ℝ, g (t,v) :=
  integral_prod_symm (μ := volume) (ν := volume) _ h

lemma full_nonneg (h : C1 S) (hm : FiniteCone S o) (ha : AWEC S o)
    (hp : Angular ψ A) (hδ : 0 < δ) : 0 ≤ ∫ p, full S o ψ δ p := by
  rw [chart_integral (full_int h hm hp hδ)]
  apply integral_nonneg_of_ae
  filter_upwards [ha] with v hv
  change 0 ≤ ∫ t : ℝ, 2 * ψ v * K δ v * W S o (t,v)
  rw [integral_const_mul]
  rcases lt_or_ge (a2 v) 1 with hq|hq
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hp.pos _)) (K_nonneg hδ _))
      (hv hq)
  rw [K_off hδ hq,mul_zero,zero_mul]

lemma edge_limit (h : C1 S) (hm : FiniteCone S o) (hp : Angular ψ A)
    (hδ : 0 < δ) :
    Tendsto (fun N => ∫ p, edge S o (η N) ψ δ p) atTop (𝓝 (∫ p, full S o ψ δ p)) := by
  have he (N : ℝ) (p : Chart) :
      edge S o (η N) ψ δ p = η N p.1 * full S o ψ δ p := by
    unfold edge full
    ring
  have ei : ∀ᶠ N in atTop, AEStronglyMeasurable (edge S o (η N) ψ δ) volume := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (edge_int h o (η_smooth N) (η_compact hN) hp.smooth hδ).aestronglyMeasurable
  have eb (N : ℝ) (p : Chart) :
      ‖edge S o (η N) ψ δ p‖ ≤ ‖full S o ψ δ p‖ := by
    rw [he,norm_mul,Real.norm_eq_abs,abs_of_nonneg (η_pos _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (η_le _ _)
  have et (p : Chart) : Tendsto (fun N => edge S o (η N) ψ δ p) atTop
      (𝓝 (full S o ψ δ p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |p.1|,eventually_gt_atTop 0] with N hN hN'
    rw [he,η_core hN' hN,one_mul]
  exact tendsto_integral_filter_of_dominated_convergence _ ei
    (Eventually.of_forall (fun N => Eventually.of_forall (eb N))) (full_int h hm hp hδ).norm
    (Eventually.of_forall et)

theorem speed_bound (h : C1 S) (hc : Conserved S) (hm : FiniteCone S o) (ha : AWEC S o)
    (hp : Angular ψ A) (hC : 1 ≤ C) (hs : ∀ t, slope t ≤ C)
    (hδ : 0 < δ) (hr : 0 < R) :
    -(errorSize A (8*C) C * spent S o R) ≤ ∫ p, edge S o (η R) ψ δ p := by
  have hr' := edge_int h o (η_smooth R) (η_compact hr) hp.smooth hδ
  have he : ∀ᶠ N in atTop, (∫ p, edge S o (η N) ψ δ p) - (∫ p, edge S o (η R) ψ δ p) ≤
      errorSize A (8*C) C * spent S o R := by
    filter_upwards [eventually_ge_atTop R] with N hn
    have hn' := edge_int h o (η_smooth N) (η_compact (hr.trans_le hn)) hp.smooth hδ
    rw [← integral_sub hn' hr']
    have hh (p : Chart) :
        edge S o (η N) ψ δ p - edge S o (η R) ψ δ p =
          edge S o (fun t => η N t - η R t) ψ δ p := by
      unfold edge
      ring
    simp_rw [hh]
    exact (le_abs_self _).trans (annular_bound h hc hm hp (gap_annulus hC hs hr hn) hC hs hδ)
  have ht := le_of_tendsto ((edge_limit h hm hp hδ).sub_const
    (∫ p, edge S o (η R) ψ δ p)) he
  linarith only [ht,full_nonneg h hm ha hp hδ]

#print axioms full_nonneg
#print axioms speed_bound

end Gravity.QEI.Flux

/-! If all late hard truncations are negative on a ray, an even
monotone taper obeys the same bound. No complete-ray L¹ assumption. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {f : ℝ → ℝ} {a : ℝ}

def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ s in -t..t, f s
def pair (f : ℝ → ℝ) (s : ℝ) := f s + f (-s)

lemma pair_cont (hf : Continuous f) : Continuous (pair f) :=
  hf.add (hf.comp continuous_neg)

lemma primitive_eq (hf : Continuous f) (t : ℝ) :
    primitive f t = ∫ s in 0..t, pair f s := by
  unfold pair primitive
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    ((show Continuous (fun t => f (-t)) from hf.comp continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,
    neg_zero,add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

lemma primitive_deriv (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (pair f t) t := by
  rw [show primitive f = (fun t => ∫ s in 0..t, pair f s) from funext (primitive_eq hf)]
  exact ((pair_cont hf).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma taper_primitive (hf : Continuous f) (hr : 0 < R) :
    (∫ t, η R t * f t) = ∫ t in 0..(2*R), η R t * pair f t := by
  let g := fun t => η R t * f t
  have hg : Continuous g := (η_smooth R).continuous.mul hf
  have hs : Function.support g ⊆ Ioc (-(2*R)) (2*R) := by
    intro t ht
    have hu : |t| < 2*R := lt_of_not_ge (fun h => ht (by simp [g,η_off hr h]))
    obtain ⟨hl,hh⟩ := abs_lt.mp hu
    exact ⟨hl,hh.le⟩
  have hq : (fun t => η R t * pair f t) = pair g := by
    funext t
    simp [pair,g,η_even,mul_add]
  rw [hq,← primitive_eq hg,primitive,intervalIntegral.integral_eq_integral_of_support_subset hs]

lemma taper_upper (hf : Continuous f) (hr : 0 < R)
    (hh : ∀ t, R ≤ t → primitive f t ≤ a) : (∫ t, η R t * f t) ≤ a := by
  have hc : Continuous (primitive f) := continuous_iff_continuousAt.mpr fun t =>
    (primitive_deriv hf t).continuousAt
  have hd : Continuous (deriv (η R)) := (η_smooth _).continuous_deriv le_rfl
  have hη (t : ℝ) := ((η_smooth R).differentiable one_ne_zero t).hasDerivAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 2*R) (u := η R) (u' := deriv (η R)) (v := primitive f) (v' := pair f)
    (η_smooth _).continuous.continuousOn hc.continuousOn (fun t _ => hη t)
    (fun t _ => primitive_deriv hf t) (hd.intervalIntegrable _ _)
    ((pair_cont hf).intervalIntegrable _ _)
  have hl : (∫ t in 0..(2*R), deriv (η R) t * a) ≤
      ∫ t in 0..(2*R), deriv (η R) t * primitive f t := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((hd.mul continuous_const).intervalIntegrable _ _) ((hd.mul hc).intervalIntegrable _ _) ?_
    intro t ht
    rcases le_or_gt R t with hu|hu
    · exact mul_le_mul_of_nonpos_left (hh t hu) (η_down _ ht.1)
    rw [η_flat hr ((abs_of_nonneg ht.1).trans_le hu.le),zero_mul,zero_mul]
  have h₀ : η R 0 = 1 := η_core hr (by simpa using hr.le)
  have h₁ : η R (2*R) = 0 := η_off hr (le_abs_self _)
  have hp : primitive f 0 = 0 := by simp [primitive]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hη t) (hd.intervalIntegrable _ _),h₁,h₀] at hl
  rw [taper_primitive hf hr,he,h₁,hp]
  linarith only [hl]

#print axioms taper_upper

end Gravity.QEI.Flux
