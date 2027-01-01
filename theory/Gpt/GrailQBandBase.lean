import Gpt.GrailQBandOrder

/-! The borderline shell budget. Positivity first gives an integrable
zeroth ray moment. A second conserved test then determines its total. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma positive_zero (h : C1 S) (hp : v ∈ Patch S) (b : Vel) :
    0 ≤ rayMoment S 0 v b := by
  have hh : nonnegative S v := interior_subset hp.2
  rw [← read_power h hp.1]
  simpa only [amount,pow_zero,one_mul] using hh b

lemma eventually_integrable {g : ℝ → Vel → ℝ} {f : Vel → ℝ} {P : ℝ}
    (hc : Continuous f) (hg : ∀ R, Continuous (g R))
    (he : ∀ z, ∀ᶠ R in atTop, g R z = f z)
    (hd : ∀ᶠ R in atTop, (∫⁻ z, ‖g R z‖ₑ) ≤ ENNReal.ofReal P) : Integrable f := by
  have he' (z : Vel) : liminf (fun R : ℝ => ‖g R z‖ₑ) atTop = ‖f z‖ₑ := by
    have hu : Tendsto (fun R => ‖g R z‖ₑ) atTop (𝓝 ‖f z‖ₑ) := by
      exact (tendsto_const_nhds (x := ‖f z‖ₑ)).congr'
        ((he z).mono fun _ hz => by simp only [hz])
    exact hu.liminf_eq
  refine ⟨hc.aestronglyMeasurable,?_⟩
  have hf := lintegral_liminf_le (μ := (volume : Measure Vel))
    (u := (atTop : Filter ℝ)) (f := fun R z => ‖g R z‖ₑ)
    (fun R => (hg R).measurable.eNorm)
  simp_rw [he'] at hf
  exact (hf.trans (liminf_le_of_frequently_le' hd.frequently)).trans_lt ENNReal.ofReal_lt_top

def cutoff (S : Tensor) (v : Vel) (r : ℝ) (z : Vel) :=
   shield 0 (r⁻¹ • z)*rayMoment S 0 v z

lemma cutoff_budget (h : C1 S) (hc : Conserved S) (hp : v ∈ Patch S) (ht : 0 < r) :
    (∫⁻ z, ‖cutoff S v r z‖ₑ) ≤ ENNReal.ofReal (r^3*|∫ z, loss S v r z|) := by
  have h₀ : 0 ≤ cutoff S v r :=
    fun z => mul_nonneg (shield_nonneg _ _) (positive_zero h hp z)
  have hz (z : Vel) : cutoff S v r (stretch 0 r z) = budget S v r z := by
    simp [cutoff,stretch,ht.ne',Near.budget]
  have hi : Integrable (cutoff S v r) := by
    apply (integrable_comp_smul_iff volume (cutoff S v r) ht.ne').mp
    simpa only [stretch,zero_add] using
      (show Integrable (fun z => cutoff S v r (stretch 0 r z)) from by
        simp_rw [hz]
        exact budget_int h hp.1 _)
  rw [←ofReal_integral_norm_eq_lintegral_eNorm hi]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [Real.norm_eq_abs,show ∀ z, |cutoff S v r z| = cutoff S v r z from
    fun z => abs_of_nonneg (h₀ z)]
  rw [←stretch_int _ 0 ht]
  simp_rw [hz]
  rw [←loss_identity h hc hp.1 ht]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg ht.le _)

lemma Width.integrable (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hp : v ∈ Patch S) (hh : Order S d) : Integrable (rayMoment S 0 v) := by
  obtain ⟨B,A,hB,hA,hp'⟩ := shell_times hp.1 hw.outer zero_le_one hw.positive
    (span_le rest_lt)
  obtain ⟨M,hm,hb⟩ := slope_cap
  obtain ⟨C,hC,hc'⟩ := hh A hA
  let f := fun R => cutoff S v (B*R)
  have hg (R : ℝ) : Continuous (f R) := by
    have hu : Continuous (fun z : Vel => (B*R)⁻¹ • z) := by fun_prop
    exact ((shield_smooth 0).continuous.comp hu).mul (rayMoment_smooth h hp.1 0).continuous
  have he (z : Vel) : ∀ᶠ R in atTop, f R z = rayMoment S 0 v z := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (norm3 z)] with R hr hz
    have hu := le_mul_of_one_le_left (zero_le_one.trans hr) hB
    have hf : norm3 ((B*R)⁻¹ • z) ≤ 1 := by
      rw [norm3_mul,abs_inv,abs_of_pos ((zero_lt_one.trans_le hr).trans_le hu),
        inv_mul_le_iff₀ ((zero_lt_one.trans_le hr).trans_le hu),mul_one]
      exact hz.trans hu
    unfold f cutoff
    rw [shield_core hf,one_mul]
  let P := 144*M*(A+3)*C
  have hd : ∀ᶠ R in atTop, (∫⁻ z, ‖f R z‖ₑ) ≤ ENNReal.ofReal P := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hc'] with R hr hu
    have hbr := le_mul_of_one_le_left (zero_le_one.trans hr) hB
    have ht := (zero_lt_one.trans_le hr).trans_le hbr
    refine (cutoff_budget h hc hp ht).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (loss_bound h hw.outer zero_le_one hp.1 hm hb hA hr hbr
      (fun z => hp' R 0 z hr (by simpa using zero_le_one.trans hr))).trans ?_
    have ht' : window S A R ≤ C := (le_mul_of_one_le_left
      (window_nonneg _ _ _) (one_le_pow₀ hr)).trans hu
    have ha := zero_lt_one.trans hA
    have hm' := zero_lt_one.trans_le hm
    exact mul_le_mul_of_nonneg_left ht' (by positivity)
  exact eventually_integrable (rayMoment_smooth h hp.1 0).continuous hg he hd

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

def crown (s : ℝ) := 1-θ (s-1)-2*s*bulb s
def stopper (R x : ℝ) := x*(1-θ (x^2/R^2-1))

lemma crown_reg : ContDiff ℝ 1 crown :=
  (contDiff_const.sub (θ_one.comp (contDiff_id.sub contDiff_const))).sub
    ((contDiff_const.mul contDiff_id).mul (lamp.smooth.of_le (by simp)))

lemma crown_low (hx : x ≤ 1) : crown x = 1 := by
  have hh : x-1 ≤ 0 := by linarith
  simp [crown,bulb,slope_left hh,show θ (x-1)=0 from Real.smoothTransition.zero_of_nonpos hh]

lemma crown_high (hx : 2 ≤ x) : crown x = 0 := by
  have hh : 1 ≤ x-1 := by linarith
  simp [crown,bulb,slope_right hh,show θ (x-1)=1 from Real.smoothTransition.one_of_one_le hh]

lemma crown_bounded : ∃ C : ℝ, 0 < C ∧ ∀ x, |crown x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    crown_reg.continuous.continuousOn
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,fun x => ?_⟩
  rcases le_total x 1 with hx|hx
  · rw [crown_low hx,abs_one]
    exact le_max_right ..
  rcases le_total 2 x with hy|hy
  · rw [crown_high hy,abs_zero]
    exact zero_le_one.trans (le_max_right ..)
  rw [←Real.norm_eq_abs]
  exact (hC x ⟨hx,hy⟩).trans (le_max_left ..)

lemma crown_d : deriv crown = tilt (-3) (-2) bulb := by
  funext s
  have hh := (((θ_diff _).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const 1)).const_sub 1).sub
    ((((hasDerivAt_id' s).const_mul 2)).mul (lamp.diff s))
  refine hh.deriv.trans ?_
  simp only [tilt,bulb,Flux.slope]
  ring

lemma crown_modulus : ∃ C : ℝ, 0 < C ∧ ∀ x y, |crown x-crown y| ≤ C*|x-y| := by
  have hh : Lamp (deriv crown) := by rw [crown_d]; exact lamp.tilted _ _
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hh.cont.continuousOn
  have hd (x : ℝ) : |deriv crown x| ≤ max C 1 := by
    by_cases hz : x ∈ Icc (1:ℝ) 2
    · rw [←Real.norm_eq_abs]
      exact (hC _ hz).trans (le_max_left ..)
    rw [hh.zero hz,abs_zero]
    exact zero_le_one.trans (le_max_right ..)
  have he (x y : ℝ) (hx : y < x) : |crown x-crown y| ≤ max C 1*|x-y| := by
    obtain ⟨u,_,hu⟩ := exists_deriv_eq_slope crown hx crown_reg.continuous.continuousOn
      (crown_reg.differentiable one_ne_zero).differentiableOn
    rw [← (eq_div_iff (sub_ne_zero.mpr hx.ne')).mp hu,abs_mul]
    exact mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _)
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,fun x y => ?_⟩
  rcases lt_trichotomy y x with h|rfl|h
  · exact he _ _ h
  · simp
  rw [abs_sub_comm,abs_sub_comm x y]
  exact he _ _ h

lemma stopper_reg (R : ℝ) : ContDiff ℝ 1 (stopper R) :=
  contDiff_id.mul (contDiff_const.sub (θ_one.comp
    (((contDiff_id.pow _).div_const _).sub contDiff_const)))

lemma stopper_compact (hr : 0 < R) : HasCompactSupport (stopper R) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2*R)) (b := 2*R))
  intro x hx
  apply abs_le.mp
  by_contra! h
  have hu : 1 ≤ x^2/R^2-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ (sq_pos_of_pos hr)]
    nlinarith [sq_abs x]
  exact hx (by simp [stopper,show θ (x^2/R^2-1)=1 from Real.smoothTransition.one_of_one_le hu])

lemma stopper_d (R : ℝ) : deriv (stopper R) = fun x => crown (x^2/R^2) := by
  funext x
  have hh := (hasDerivAt_id' x).mul
    (((θ_diff _).hasDerivAt.comp x ((((hasDerivAt_id' x).pow 2).div_const (R^2)).sub_const 1)).const_sub 1)
  refine hh.deriv.trans ?_
  simp only [crown,bulb,Flux.slope,Pi.pow_apply,Function.comp_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma Width.outside (hw : Width S L) (hv : a2 v < 1)
    (hn : S (chart b v t) ≠ 0) (hr : 0 < R) (ha : width a L ≤ R)
    (ht : t ∉ zone (stretchA v) R) :
    crown (clock v a b t^2/(4*R)^2) = crown (markAt v a b (4*R)) := by
  obtain ⟨h₁,h₂⟩ := hw.frame hv a hn
  have hh : 0 < 4*R := by positivity
  by_cases h : |t| < R
  · have hs : clock v a b t^2/(4*R)^2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hh),←sq_abs (clock v a b t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
    have hy : markAt v a b (4*R) ≤ 1 := by
      rw [markAt,div_le_one (sq_pos_of_pos hh)]
      apply (oval_le ..).trans
      rw [←norm3_sq]
      exact pow_le_pow_left₀ (norm3_nonneg _) (by linarith) _
    rw [crown_low hs,crown_low hy]
  have hx : stretchA v * R < |t| := not_le.mp fun he => ht ⟨le_of_not_gt h,he⟩
  rw [stretchA,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr ((norm3_small v).mpr hv))] at hx
  have hs : 2 ≤ clock v a b t^2/(4*R)^2 := by
    have hu : 8*R ≤ |clock v a b t| := by
      linarith [mul_le_mul_of_nonneg_right (span_le hv) hr.le]
    rw [le_div_iff₀ (sq_pos_of_pos hh)]
    nlinarith [sq_abs (clock v a b t),pow_le_pow_left₀ (by positivity) hu 2]
  have hy : 2 ≤ markAt v a b (4*R) := by
    by_contra! h'
    have hu' : oval v ((4*R)⁻¹ • (b-a)) ≤ 2 := by
      rw [oval_scale,inv_pow,←div_eq_inv_mul]
      exact h'.le
    have he := oval_bound hv hu'
    rw [norm3_mul,abs_inv,abs_of_pos hh,inv_mul_le_iff₀ hh] at he
    linarith
  rw [crown_high hs,crown_high hy]

def tally (S : Tensor) (v : Vel) (R : ℝ) (b : Vel) :=
  crown (markAt v 0 b (4*R)) * rayMoment S 0 v b

lemma Width.tally_bound (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hp : v ∈ Patch S) (hi : Integrable (rayMoment S 0 v)) :
    ∃ B, 0 ≤ B ∧ ∀ {R : ℝ}, 0 < R → width 0 L ≤ R →
      |∫ b, tally S v R b| ≤ B/R*window S (stretchA v) R := by
  obtain ⟨M,hM,hm⟩ := crown_modulus
  obtain ⟨C,hC,hc'⟩ := crown_bounded
  have hf := factor_pos hp.1.1
  have ht := width_nonneg hw 0
  let B := M * (width 0 L * stretchB v)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,fun {R} hr ha => ?_⟩
  obtain ⟨hg,he⟩ := hw.cancellation h hc hp.1.1 0 (stopper_reg _)
    (stopper_compact (by positivity : 0<4*R))
  rw [stopper_d] at hg he
  let f := fun u => crown (u^2/(4*R)^2)
  have hi' : Integrable (tally S v R) := by
    have h₁ : Continuous (fun b => markAt v 0 b (4*R)) :=
      ((oval_smooth v).continuous.comp (continuous_id'.sub continuous_const)).div_const _
    refine (hi.norm.const_mul C).mono'
      (((crown_reg.continuous.comp h₁).mul (rayMoment_smooth h hp.1 _).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun b => ?_)
    rw [tally,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc' _) (norm_nonneg _)
  have hu (b : Vel) : ‖tally S v R b - freight S v 0 f b‖ ≤
      B/R * ledger S v (stretchA v) R b := by
    have hf' : Continuous (fun t => f (clock v 0 b t)) := by
      apply crown_reg.continuous.comp
      unfold clock
      fun_prop
    have hj : Integrable (line S v b) :=
      (read_continuous h v b).integrable_of_hasCompactSupport (read_compact hp.1 b)
    have hk : Integrable (fun t => f (clock v 0 b t) * line S v b t) :=
      (hf'.mul (read_continuous h v b)).integrable_of_hasCompactSupport (read_compact hp.1 b).mul_left
    have hh : rayMoment S 0 v b = ∫ t, line S v b t := by
      simpa only [pow_zero,one_mul] using (read_power h hp.1 0 b).symm
    rw [tally,hh,←integral_const_mul,freight,←integral_sub (hj.const_mul _) hk,
      ledger,←integral_const_mul]
    apply norm_integral_le_of_norm_le ((account_time h v b (stretchA v) R).const_mul _)
    refine Eventually.of_forall fun t => ?_
    have hq : 0 ≤ account S v (stretchA v) R (t,b) :=
      indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) _
    rw [Real.norm_eq_abs,←sub_mul,abs_mul]
    by_cases hn : S (chart b v t) = 0
    · have h₀ : line S v b t = 0 := by
        change reading S (chart b v t) (driver v) = 0
        simp [reading,hn]
      rw [h₀,abs_zero,mul_zero]
      positivity
    by_cases ht : t ∈ zone (stretchA v) R
    · rw [account,indicator_of_mem
        (show (t,b) ∈ zone (stretchA v) R ×ˢ (univ : Set Vel) from ⟨ht,mem_univ _⟩)]
      refine mul_le_mul ?_ (read_bound S hp.1.1 b t) (abs_nonneg _) (by positivity)
      rw [abs_sub_comm]
      unfold f B
      rw [mul_div_assoc]
      exact (hm _ _).trans (mul_le_mul_of_nonneg_left
        (hw.distance_bound hp.1.1 hn hr ha ht).2 hM.le)
    unfold f
    rw [hw.outside hp.1.1 hn hr ha ht,sub_self,abs_zero,zero_mul]
    positivity
  have hb := norm_integral_le_of_norm_le
    ((ledger_int h hw.outer zero_le_one v (stretchA v) R).const_mul (B/R))
    (Eventually.of_forall hu)
  change Integrable (freight S v 0 f) at hg
  change (∫ b, freight S v 0 f b) = 0 at he
  rw [integral_sub hi' hg,he,sub_zero,integral_const_mul,
    ledger_total h hw.outer zero_le_one,Real.norm_eq_abs] at hb
  exact hb

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

theorem Width.vanish (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hh : Order S d) (hp : v ∈ Patch S) (b : Vel) : amount S v b = 0 := by
  have hi := hw.integrable h hc hp hh
  obtain ⟨B,hB,hb⟩ := hw.tally_bound h hc hp hi
  obtain ⟨C,hC,hc'⟩ := hh _ (factor hp.1.1)
  have he : Tendsto (fun R => ∫ y, tally S v R y) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => B/x*C) atTop (𝓝 0) := by
      simpa only [zero_mul] using ((tendsto_const_nhds (x := B)).div_atTop
        (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).mul_const C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hc',eventually_ge_atTop (1:ℝ),eventually_ge_atTop (width 0 L)]
      with R hu hr ha
    rw [Real.norm_eq_abs]
    have ht := zero_lt_one.trans_le hr
    exact (hb ht ha).trans (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (window_nonneg _ _ _) (one_le_pow₀ hr)).trans hu)
      (div_nonneg hB ht.le))
  obtain ⟨D,hD,hd⟩ := crown_bounded
  have ht : Tendsto (fun R => ∫ y, tally S v R y) atTop (𝓝 (∫ y, rayMoment S 0 v y)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z => D * ‖rayMoment S 0 v z‖) _ _ (hi.norm.const_mul D)
    · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (oval v (z-0))]
        with R hr hu
      have hh : markAt v 0 z (4*R) ≤ 1 := by
        rw [markAt,div_le_one (by have := zero_lt_one.trans_le hr; positivity)]
        nlinarith
      rw [tally,crown_low hh,one_mul]
    · refine Eventually.of_forall fun R => ?_
      have ht' : Continuous (fun z => markAt v 0 z (4*R)) :=
        ((oval_smooth v).continuous.comp (continuous_id'.sub continuous_const)).div_const _
      exact ((crown_reg.continuous.comp ht').mul
        (rayMoment_smooth h hp.1 0).continuous).aestronglyMeasurable
    exact Eventually.of_forall fun R => Eventually.of_forall fun z => by
      rw [tally,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)
  have hz : (∫ y, rayMoment S 0 v y) = 0 := tendsto_nhds_unique ht he
  have hg := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg (positive_zero h hp) hi).mp hz)
    (rayMoment_smooth h hp.1 0).continuous continuous_const
  have hu : rayMoment S 0 v b = 0 := congrFun hg b
  rw [← read_power h hp.1] at hu
  simpa only [amount,pow_zero,one_mul] using hu

theorem bounded_annuli (hw : Width S L) (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (hh : Order S d) (hn : n ≤ 2*d+6) (hv : v ∈ Patch S) (b : Vel) : M S n v b = 0 :=
  bounded_zero hw h hs hc hh (fun _ hp => hw.vanish h hc hh hp) hn hv b

end Gravity.QEI.Band
