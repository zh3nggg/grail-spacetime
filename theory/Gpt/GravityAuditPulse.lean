import Gpt.RootFlashArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Quadratic Minkowski weight for the two-front signal. We use both roots
of each crossing, retaining the product as well as the sum from
RootFlashTwo. The signed timelike scan is independent of the intercept.
The background-subtracted light scan has degree four in the screen.
-/

noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Convolution

local instance : Measure.IsAddHaarMeasure (volume : Measure Event) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Space))
  infer_instance


def weight (p : Event) : ℝ := ‖p.2‖^2 - p.1^2
def weighted (f : Event → ℝ) (p : Event) := weight p * f p

def density (a β B t : ℝ) := B + 2*β*t - a*t^2
def primitive (a β B t : ℝ) := B*t + β*t^2 - a*t^3/3

@[fun_prop] theorem weight_cont : Continuous weight := by unfold weight; fun_prop
theorem density_cont (a β B : ℝ) : Continuous (density a β B) := by unfold density; fun_prop

theorem primitive_deriv (a β B t : ℝ) :
    HasDerivAt (primitive a β B) (density a β B t) t := by
  have hh := (((hasDerivAt_id' t).const_mul B).add (((hasDerivAt_id' t).pow 2).const_mul β)).sub
    ((((hasDerivAt_id' t).pow 3).const_mul a).div_const 3)
  convert hh using 1
  · rfl
  · unfold density; ring

theorem step_weight (a β B l h : ℝ) :
    Integrable (fun t => density a β B t * (step l t-step h t)) ∧
      (∫ t, density a β B t * (step l t-step h t)) = primitive a β B l - primitive a β B h := by
  have hc := density_cont a β B
  have up (p q : ℝ) (hp : q ≤ p) :
      Integrable (fun t => density a β B t * (step p t-step q t)) ∧
        (∫ t, density a β B t * (step p t-step q t)) = primitive a β B p - primitive a β B q := by
    have e : (fun t => density a β B t * (step p t-step q t)) =
        (Ico q p).indicator (density a β B) := by
      ext t
      simp only [step,indicator,mem_Ico]
      split_ifs <;> simp_all <;> linarith
    rw [e]
    have hi : IntegrableOn (density a β B) (Ico q p) :=
      (hc.continuousOn.integrableOn_compact (isCompact_Icc (a:=q) (b:=p))).mono_set Ico_subset_Icc_self
    refine ⟨hi.integrable_indicator measurableSet_Ico,?_⟩
    rw [integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hp]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv a β B t)
      (hc.intervalIntegrable _ _)
  rcases le_total h l with hr|hr
  · exact up _ _ hr
  obtain ⟨hi,he⟩ := up _ _ hr
  have e : (fun t => density a β B t * (step l t-step h t)) =
      fun t => -(density a β B t * (step h t-step l t)) := by ext; ring
  rw [e,integral_neg,he,neg_sub]
  exact ⟨hi.neg,rfl⟩

private theorem thresholds {m β B w : ℝ} (hm : m < 1)
    (hq : 0 ≤ square m β B w) (hz : square m β B w = 0 → β = -m*w) :
    ∃ l h : ℝ, l+h = 2*(w+β)/(1-m) ∧ l*h = (w^2-B)/(1-m) ∧
      ∀ t, count w t (square m β B t) = step l t + step h t := by
  let a := 1-m
  let c := (w+β)/a
  let d := Real.sqrt ((c-w)^2 + square m β B w/a)
  have ha : 0 < a := sub_pos.mpr hm
  have hc : a*c = w+β := mul_div_cancel₀ _ ha.ne'
  have hn := div_nonneg hq ha.le
  have hs : d^2 = (c-w)^2 + square m β B w/a := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hx : |c-w| ≤ d := by
    nlinarith [sq_abs (c-w)]
  have he : a*d^2 = a*(c-w)^2 + square m β B w := by
    rw [hs,mul_add,mul_div_cancel₀ _ ha.ne']
  refine ⟨c-d,c+d,?_,?_,fun t => pair_count ha (by linarith [(abs_le.mp hx).2])
    (by linarith [(abs_le.mp hx).1]) ?_ ?_⟩
  · unfold c a
    ring
  · apply (eq_div_iff ha.ne').mpr
    unfold square at he
    unfold a at hc he ⊢
    linear_combination 2*w*hc - he
  · intro h
    have hc' : c-w = d := by linarith
    have hl : square m β B w = 0 := by rw [hc'] at he;linarith
    have hc₀ : c = w := by
      have hw : 1-m ≠ 0 := ha.ne'
      unfold c a
      rw [hz hl,div_eq_iff hw]
      ring
    linarith
  have eq : a*(t-(c-d))*(t-(c+d)) = a*(t-w)^2 + 2*(t-w)*(a*w-a*c) +
      (a*(c-w)^2 - a*d^2) := by ring
  rw [eq,he,hc]
  unfold square a
  ring

private theorem pair_primitive {a β B w l h : ℝ} (ha : 0 < a) (hs : l+h = 2*(w+β)/a)
    (hp : l*h = (w^2-B)/a) :
    primitive a β B l + primitive a β B h =
      2*(w^3+β*B)/a + 4*(β^3-3*β*w^2-2*w^3)/(3*a^2) := by
  calc
    _ = B*(l+h)+β*((l+h)^2-2*(l*h))-a*((l+h)^3-3*(l*h)*(l+h))/3 := by
      unfold primitive; ring
    _ = _ := by rw [hs,hp]; field_simp; ring

def timeValue (a : ℝ) := -4/a + 16/(3*a^2)

theorem weighted_time {m β B : ℝ} (hm : m < 1)
    (hq : ∀ t, 0 ≤ square m β B t) (hz : ∀ t, square m β B t = 0 → β = -m*t) :
    Integrable (fun t => density (1-m) β B t * signal t (square m β B t)) ∧
      (∫ t, density (1-m) β B t * signal t (square m β B t)) = timeValue (1-m) := by
  obtain ⟨l,h,sl,pl,hl⟩ := thresholds hm (hq (-1)) (hz _)
  obtain ⟨u,v,su,pu,hu⟩ := thresholds hm (hq 1) (hz _)
  obtain ⟨g,g'⟩ := step_weight (1-m) β B l u
  obtain ⟨k,k'⟩ := step_weight (1-m) β B h v
  have e : (fun t => density (1-m) β B t * signal t (square m β B t)) = fun t =>
      density (1-m) β B t * (step l t-step u t) + density (1-m) β B t * (step h t-step v t) := by
    ext t
    unfold signal
    rw [hl,hu]
    ring
  rw [e,integral_add g k,g',k']
  refine ⟨g.add k,?_⟩
  have ha := sub_pos.mpr hm
  let J := primitive (1-m) β B
  calc
    _ = (J l+J h)-(J u+J v) := by unfold J; ring
    _ = _ := by
      unfold J timeValue
      rw [pair_primitive ha sl pl,pair_primitive ha su pu]
      ring

def quartic (β B : ℝ) := exposure β B + (exposure β B)^2

theorem weighted_null {β B : ℝ} (hb : |β| < 1) (hp : β^2 ≤ B) :
    Integrable (fun t => density 0 β B t * (signal t (square 1 β B t)+1)) ∧
      (∫ t, density 0 β B t * (signal t (square 1 β B t)+1)) = quartic β B := by
  simp_rw [null_difference hb hp]
  obtain ⟨hi,he⟩ := step_weight 0 β B (crossing (-1) β B) (crossing 1 β B)
  refine ⟨hi,?_⟩
  rw [he]
  obtain ⟨hl,hu⟩ := abs_lt.mp hb
  have a : -1+β ≠ 0 := by linarith
  have b : 1+β ≠ 0 := by linarith
  have c : 1-β^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]
  unfold primitive crossing quartic exposure
  field_simp
  ring

variable {b v : Space} {f : Event → ℝ}

theorem weight_line (v b : Space) (t : ℝ) :
    weight (line v b t) = density (1-‖v‖^2) ⟪b,v⟫ (‖b‖^2) t := by
  simp only [weight,line,square_line,square,density]
  ring

theorem time_raw (hv : ‖v‖ < 1) (b : Space) :
    scan (weighted raw) v b = timeValue (1-‖v‖^2) := by
  have hm : ‖v‖^2 < 1 := by nlinarith [norm_nonneg v]
  have hq : ∀ t, 0 ≤ square (‖v‖^2) ⟪b,v⟫ (‖b‖^2) t :=
    fun t => by rw [← square_line]; exact sq_nonneg _
  have hz : ∀ t, square (‖v‖^2) ⟪b,v⟫ (‖b‖^2) t = 0 → ⟪b,v⟫ = -(‖v‖^2)*t := by
    intro t ht
    rw [← square_line,sq_eq_zero_iff,norm_eq_zero] at ht
    have hh := congrArg (fun x : Space => ⟪x,v⟫) ht
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      inner_zero_left] at hh
    linarith
  simp only [scan,weighted,weight_line]
  simp only [raw,line,square_line]
  exact (weighted_time hm hq hz).2

theorem null_raw (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1) :
    scan (weighted shifted) v b = quartic ⟪b,v⟫ (‖b‖^2) := by
  have hp : ⟪b,v⟫^2 ≤ ‖b‖^2 := by
    rw [← sq_abs]
    have g : |⟪b,v⟫| ≤ ‖b‖ := by simpa only [hv,mul_one] using abs_real_inner_le_norm b v
    exact pow_le_pow_left₀ (abs_nonneg ⟪b,v⟫) g 2
  simp only [scan,weighted,weight_line]
  simp only [shifted,raw,line,square_line,hv,one_pow,sub_self]
  exact (weighted_null hb hp).2


theorem stable (h : Stable f v b) : Stable (weighted f) v b := by
  obtain ⟨R,hr,p⟩ := h
  refine ⟨R,hr,p.mono ?_⟩
  intro c hc t q ht hq
  rw [weighted,hc t q ht hq,mul_zero]

theorem local_weight (h : BoundedInput f) : LocallyIntegrable (weighted f) volume := by
  rw [locallyIntegrable_iff]
  intro A ha
  have hc : Continuous (fun p => ‖weight p‖ * 3) := weight_cont.norm.mul continuous_const
  have hm : Measurable (weighted f) := weight_cont.measurable.mul h.measurable
  apply (hc.continuousOn.integrableOn_compact ha).mono' hm.aestronglyMeasurable
  filter_upwards with p
  rw [weighted,norm_mul]
  exact mul_le_mul_of_nonneg_left (h.small _) (norm_nonneg _)

variable (K : Mollifier)

theorem regular (h : BoundedInput f) : ContDiff ℝ ∞ (K.avg (weighted f)) :=
  K.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) K.smooth (local_weight h)

theorem integrable_avg (h : BoundedInput f) (p : Event) :
    Integrable (fun q => K.k q * weighted f (p-q)) :=
  K.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    K.smooth.continuous (local_weight h) p

theorem product {R : ℝ} (h : BoundedInput f) (s : Cutoff f v b R) :
    Integrable (Function.uncurry (K.pair (weighted f) v b)) (volume.prod volume) := by
  let A := Icc (-R) R ×ˢ tsupport K.k
  have ha : IsCompact A := isCompact_Icc.prod K.compact
  have hs : Function.support (Function.uncurry (K.pair (weighted f) v b)) ⊆ A := by
    rintro ⟨t,q⟩ hq
    change K.k q * weighted f (line v b t - q) ≠ 0 at hq
    have hk := left_ne_zero_of_mul hq
    refine ⟨abs_le.mp (le_of_not_gt fun ht => ?_),subset_tsupport K.k hk⟩
    exact hq (by rw [weighted,s t q ht (K.domain q hk),mul_zero,mul_zero])
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  have hc : Continuous (fun p : ℝ × Event => ‖K.k p.2‖ * (‖weight (line v b p.1-p.2)‖ * 3)) := by
    have hk := K.smooth.continuous
    fun_prop
  have hm : Measurable (Function.uncurry (K.pair (weighted f) v b)) :=
    (K.smooth.continuous.measurable.comp measurable_snd).mul
      ((weight_cont.measurable.mul h.measurable).comp
        (((continuous_line v b).comp continuous_fst).sub continuous_snd).measurable)
  apply (hc.continuousOn.integrableOn_compact ha).mono' hm.aestronglyMeasurable
  filter_upwards with p
  simp only [Function.uncurry,Mollifier.pair,weighted,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.small _) (norm_nonneg _)) (norm_nonneg _)

theorem transfer (h : BoundedInput f) (s : Stable f v b) :
    Integrable (fun q => K.k q * scan (weighted f) v (impact v b q)) ∧
    scan (K.avg (weighted f)) v b = ∫ q, K.k q * scan (weighted f) v (impact v b q) := by
  obtain ⟨R,_,hs⟩ := s
  have hp := product K h hs.self_of_nhds
  simp_rw [← K.inner]
  exact ⟨hp.integral_prod_right,integral_integral_swap hp⟩

theorem time_scan (hv : ‖v‖ < 1) (b : Space) :
    scan (K.avg (weighted raw)) v b = timeValue (1-‖v‖^2) := by
  rw [(transfer K raw_input (stable_time hv b)).2]
  simp_rw [time_raw hv,integral_mul_const,K.unit,one_mul]

theorem null_scan (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    Integrable (fun q => K.k q * quartic ⟪impact v b q,v⟫ (‖impact v b q‖^2)) ∧
    scan (K.avg (weighted shifted)) v b =
      ∫ q, K.k q * quartic ⟪impact v b q,v⟫ (‖impact v b q‖^2) := by
  have he : (fun q => K.k q * quartic ⟪impact v b q,v⟫ (‖impact v b q‖^2)) =
      fun q => K.k q * scan (weighted shifted) v (impact v b q) := by
    funext q
    by_cases hk : K.k q = 0
    · simp [hk]
    rw [null_raw hv ((inner_impact hv (K.domain q hk) b).trans_lt (by linarith))]
  rw [he]
  exact transfer K shifted_input (stable_null hv hb)

#print axioms time_scan
#print axioms null_scan
end Gravity.Flash.Pulse
