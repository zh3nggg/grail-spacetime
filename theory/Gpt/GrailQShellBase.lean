import Gpt.GrailQFluxTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A one-sided smooth pulse. The flat interval at the left end will
give compact support of every null restriction of the tensor. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
open Real.smoothTransition

def pulse (s : ℝ) := θ (s-1) / s
abbrev slopeP := deriv pulse

lemma pulse_zero (hs : s ≤ 1) : pulse s = 0 := by
  rw [pulse,θ,zero_of_nonpos (sub_nonpos.mpr hs),zero_div]

lemma pulse_pos (s : ℝ) : 0 ≤ pulse s := by
  rcases le_or_gt s 1 with h|h
  · exact (pulse_zero h).ge
  exact div_nonneg (nonneg _) (zero_le_one.trans h.le)

lemma pulse_le (s : ℝ) : pulse s ≤ 1 := by
  rcases le_or_gt s 1 with h|h
  · exact (pulse_zero h).trans_le zero_le_one
  exact (div_le_iff₀ (zero_lt_one.trans h)).mpr (by simpa using (le_one (s-1)).trans h.le)

lemma pulse_late (hs : 2 ≤ s) : pulse s = 1/s := by
  rw [pulse,θ,one_of_one_le (by linarith : 1 ≤ s-1)]

@[fun_prop] lemma pulse_smooth : ContDiff ℝ ∞ pulse := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases h : s = 0
  · subst s
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    exact (gt_mem_nhds zero_lt_one).mono (fun x hx => pulse_zero (le_of_lt hx))
  have hg : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  exact (hg.comp (show ContDiff ℝ ∞ (fun r : ℝ => r-1) by fun_prop)).contDiffAt.div
    (contDiffAt_id) h

@[fun_prop] lemma slopeP_smooth : ContDiff ℝ ∞ slopeP := (contDiff_infty_iff_deriv.mp pulse_smooth).2
@[fun_prop] lemma pulse_cont : Continuous pulse := pulse_smooth.continuous
@[fun_prop] lemma slopeP_cont : Continuous slopeP := slopeP_smooth.continuous

lemma pulse_d (s : ℝ) : HasDerivAt pulse (slopeP s) s :=
  (pulse_smooth.differentiable (by simp) _).hasDerivAt

lemma slopeP_zero (hs : s ≤ 1) : slopeP s = 0 :=
  (show IsLocalMin pulse s from Eventually.of_forall
    (fun t => (pulse_zero hs).trans_le (pulse_pos t))).deriv_eq_zero

lemma slopeP_late (hs : 2 ≤ s) : slopeP s = -1/s^2 := by
  have ht := ((θ_diff (s-1)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const 1)).div
    (hasDerivAt_id' s) (show s ≠ 0 by linarith)
  have he : 1 ≤ s-1 := by linarith
  refine ((pulse_d s).unique ht).trans ?_
  simp only [Function.comp_apply,slope_right he,
    θ,one_of_one_le he]
  ring

lemma slopeP_cap : ∃ M : ℝ, 1 ≤ M ∧ ∀ s, |slopeP s| ≤ M := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    slopeP_cont.continuousOn
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro s
  rcases le_or_gt s 1 with h|h
  · rw [slopeP_zero h,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rcases le_or_gt 2 s with e|e
  · rw [slopeP_late e,abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg _)]
    exact (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)).trans (le_max_left _ _)
  exact (hC s ⟨h.le,e.le⟩).trans (le_max_right _ _)

lemma rise_le (s : ℝ) : slopeP s ≤ Flux.slope (s-1) := by
  rcases le_or_gt s 1 with h|h
  · exact (slopeP_zero h).trans_le (slope_pos _)
  have hd := ((θ_diff (s-1)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const 1)).div
    (hasDerivAt_id' s) (show s ≠ 0 by linarith)
  have hc : slopeP s = (Flux.slope (s-1)*s-θ (s-1))/s^2 := by
    exact ((pulse_d s).unique hd).trans (by simp [Flux.slope])
  rw [hc,div_le_iff₀ (by nlinarith : 0 < s^2)]
  exact (sub_le_self _ (nonneg _)).trans (mul_le_mul_of_nonneg_left
    (by nlinarith) (slope_pos _))

end Gravity.QEI.Shell

/-! A logarithmic clock and a calibration identity for its positive tail.
No lower pointwise rate is required. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

structure Rate (l : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ l
  pace : ∀ᶠ x in atTop, 0 ≤ l x ∧ l x ≤ 1/x
  total : Tendsto (fun x => ∫ t in (0:ℝ)..x, l t) atTop atTop

structure Clock where
  X : ℝ
  l : ℝ → ℝ
  regular : ContDiff ℝ ∞ l
  grow : Tendsto (fun x => ∫ t in (0:ℝ)..x, l t) atTop atTop
  large : 64 ≤ X
  slope : ∀ s, |slopeP s| ≤ X/64
  pace : ∀ {x}, X ≤ x → 0 ≤ l x ∧ l x * exp (∫ t in X..x, l t) ≤ 1/X

theorem Rate.exists_clock {l : ℝ → ℝ} (hl : Rate l) : ∃ K : Clock, K.l = l := by
  obtain ⟨M,_,hM⟩ := slopeP_cap
  obtain ⟨X,hX⟩ := eventually_atTop.1 hl.pace
  let R := max X (max 64 (64*M))
  have hlr : 64 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hmr : 64*M ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨R,l,hl.smooth,hl.total,hlr,fun s => (hM s).trans (by linarith only [hmr]),?_⟩,rfl⟩
  intro x hx
  have hp : 0 < R := by linarith only [hlr]
  have hu := hp.trans_le hx
  have he (t : ℝ) (ht : t ∈ Icc R x) := hX _ ((show X ≤ R from le_max_left _ _).trans ht.1)
  have hc : ContinuousOn (fun t : ℝ => 1/t) (Icc R x) :=
    continuousOn_const.div continuousOn_id (fun t h => (hp.trans_le h.1).ne')
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hx
  have hh : (∫ t in R..x, l t) ≤ log x-log R := by
    refine (intervalIntegral.integral_mono_on hx
      (hl.smooth.continuous.intervalIntegrable _ _) hi (fun t h => (he t h).2)).trans_eq ?_
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi
    intro t ht
    rw [uIcc_of_le hx] at ht
    simpa only [one_div] using Real.hasDerivAt_log (hp.trans_le ht.1).ne'
  have hg := Real.exp_le_exp.mpr hh
  rw [Real.exp_sub,Real.exp_log hp,Real.exp_log hu] at hg
  refine ⟨(he x (right_mem_Icc.mpr hx)).1,?_⟩
  refine (mul_le_mul (he x (right_mem_Icc.mpr hx)).2 hg (Real.exp_pos _).le
    (by positivity)).trans_eq ?_
  field_simp

namespace Clock

variable (K : Clock)

def y (x : ℝ) := exp (∫ t in K.X..x, K.l t)
def gate (x : ℝ) := θ (x-K.X)
def take (x : ℝ) := K.l x / K.y x

@[fun_prop] lemma smooth : ContDiff ℝ ∞ K.l := K.regular
@[fun_prop] lemma cont : Continuous K.l := K.smooth.continuous
lemma dx (x : ℝ) : HasDerivAt K.l (deriv K.l x) x :=
  (K.smooth.differentiable (by simp) x).hasDerivAt

lemma start : 0 < K.X := by linarith only [K.large]
lemma lp (hx : K.X ≤ x) : 0 ≤ K.l x := (K.pace hx).1
lemma ly (hx : K.X ≤ x) : K.l x*K.y x ≤ 1/K.X := (K.pace hx).2

lemma primitive (x : ℝ) : HasDerivAt (fun r => ∫ t in K.X..r, K.l t) (K.l x) x :=
  intervalIntegral.integral_hasDerivAt_right (K.cont.intervalIntegrable _ _)
    K.cont.stronglyMeasurable.stronglyMeasurableAtFilter K.cont.continuousAt

@[fun_prop] lemma y_smooth : ContDiff ℝ ∞ K.y := by
  refine ContDiff.exp (contDiff_infty_iff_deriv.mpr
    ⟨fun x => (K.primitive x).differentiableAt,?_⟩)
  rw [show deriv (fun r => ∫ t in K.X..r, K.l t) = K.l from funext fun x => (K.primitive x).deriv]
  exact K.smooth

@[fun_prop] lemma y_cont : Continuous K.y := K.y_smooth.continuous

lemma y_d (x : ℝ) : HasDerivAt K.y (K.l x*K.y x) x := by
  simpa only [y,mul_comm] using! (K.primitive x).exp

@[simp] lemma y_start : K.y K.X = 1 := by simp [y]
lemma y_pos (x : ℝ) : 0 < K.y x := Real.exp_pos _

lemma y_lim : Tendsto K.y atTop atTop := by
  refine Real.tendsto_exp_atTop.comp (tendsto_atTop.2 fun A => ?_)
  filter_upwards [K.grow.eventually (eventually_ge_atTop (A+(∫ t in (0:ℝ)..K.X, K.l t)))] with x hx
  change A ≤ ∫ t in K.X..x, K.l t
  change A+(∫ t in (0:ℝ)..K.X, K.l t) ≤ ∫ t in (0:ℝ)..x, K.l t at hx
  linarith only [hx,intervalIntegral.integral_add_adjacent_intervals
    (K.cont.intervalIntegrable (μ := volume) 0 K.X) (K.cont.intervalIntegrable K.X x)]

lemma y_mono : MonotoneOn K.y (Ici K.X) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) K.y_cont.continuousOn
    (K.y_smooth.differentiable (by simp)).differentiableOn ?_
  intro x hx
  rw [(K.y_d _).deriv]
  exact mul_nonneg (K.lp (interior_subset hx)) (K.y_pos x).le

lemma y_one (hx : K.X ≤ x) : 1 ≤ K.y x :=
  (K.y_start.symm.trans_le (K.y_mono self_mem_Ici hx hx))

lemma growth (hL : K.X ≤ L) (hx : L ≤ x) :
    K.y x ≤ K.y L+(x-L)/64 := by
  have hc : Continuous (fun t => K.l t*K.y t) := K.cont.mul K.y_cont
  have he := intervalIntegral.integral_mono_on hx (hc.intervalIntegrable (μ := volume) L x)
    (intervalIntegrable_const (c := (1/64:ℝ))) fun t ht =>
      (K.ly (hL.trans ht.1)).trans
        (one_div_le_one_div_of_le (by norm_num) K.large)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => K.y_d t)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at he
  linarith only [he]

lemma y_upper (hx : K.X ≤ x) : K.y x ≤ x/64 := by
  have he := K.growth le_rfl hx
  rw [K.y_start] at he
  linarith only [K.large,he]

def delay (L : ℝ) := L+16*K.y L

lemma onwards (hL : K.X ≤ L) : L+1 ≤ K.delay L := by
  unfold delay
  linarith only [K.y_one hL]

lemma twice (hx : K.X ≤ x) : K.y (K.delay x) ≤ 2*K.y x := by
  have he := K.growth hx ((le_add_of_nonneg_right zero_le_one).trans (K.onwards hx))
  unfold delay at *
  linarith only [he,K.y_one hx]

lemma cap (hL : K.X ≤ L) (hx : L ≤ x) : K.l x ≤ 1/(64*K.y L) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) (K.y_pos L))]
  have hh := (K.ly (hL.trans hx)).trans
    (one_div_le_one_div_of_le (by norm_num) K.large)
  linarith only [(mul_le_mul_of_nonneg_left (K.y_mono hL (hL.trans hx) hx)
    (K.lp (hL.trans hx))).trans hh]

lemma tiny (hx : K.X ≤ x) : K.l x ≤ 1/64 := by
  have he := K.cap le_rfl hx
  simpa only [K.y_start,mul_one] using he

lemma take_d (x : ℝ) : HasDerivAt (fun x => -(1/K.y x)) (K.take x) x := by
  refine (((hasDerivAt_const x (1:ℝ)).div (K.y_d x) (K.y_pos x).ne').neg).congr_deriv ?_
  unfold take
  have hp := K.y_pos x
  field_simp
  ring

lemma take_lim : Tendsto (fun x => -(1/K.y x)) atTop (𝓝 0) := by
  simpa only [neg_zero,one_div] using! (K.y_lim.inv_tendsto_atTop).neg

lemma take_pos (hx : K.X ≤ x) : 0 ≤ K.take x := div_nonneg (K.lp hx) (K.y_pos x).le

lemma take_int (hx : K.X ≤ x) : IntegrableOn K.take (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => K.take_d t)
    (fun _ ht => K.take_pos (hx.trans ht.le)) K.take_lim

lemma take_val (hx : K.X ≤ x) : (∫ t in Ioi x, K.take t) = 1/K.y x := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun x => -(1/K.y x))
    (fun t _ => K.take_d t) (fun _ ht => K.take_pos (hx.trans ht.le)) K.take_lim]
  ring

@[fun_prop] lemma gate_smooth : ContDiff ℝ ∞ K.gate :=
  (show ContDiff ℝ ∞ θ from Real.smoothTransition.contDiff).comp
    (show ContDiff ℝ ∞ (fun x : ℝ => x-K.X) by fun_prop)

@[fun_prop] lemma gate_cont : Continuous K.gate := K.gate_smooth.continuous
lemma gate_d (x : ℝ) : HasDerivAt K.gate (Flux.slope (x-K.X)) x := by
  simpa only [mul_one] using! (θ_diff (x-K.X)).hasDerivAt.comp x
    ((hasDerivAt_id' x).sub_const K.X)
lemma gate_pos (x : ℝ) : 0 ≤ K.gate x := Real.smoothTransition.nonneg _
lemma gate_le (x : ℝ) : K.gate x ≤ 1 := Real.smoothTransition.le_one _
lemma gate_zero (hx : x ≤ K.X) : K.gate x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)
lemma gate_one (hx : K.X+1 ≤ x) : K.gate x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

end Clock

end Gravity.QEI.Shell

/-! Geometric data of a causal affine line in logarithmic time.
We keep only the inequalities needed from the intercept and speed. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

structure Ray where
  gap : ℝ
  b : ℝ
  h : ℝ
  c : ℝ
  gp : 0 ≤ gap
  gu : gap ≤ 1
  hp : 0 ≤ h
  hb : h ≤ b
  full : c^2 ≤ b*(1-gap)

namespace Ray
variable (R : Ray) (K : Clock)

def B (x : ℝ) := R.b * (exp (-x))^2
def H (x : ℝ) := R.h * (exp (-x))^2
def Z (x : ℝ) := 2*R.c*exp (-x)+R.B x
def dist (x : ℝ) := R.gap-R.Z x
def sig (x : ℝ) := K.y x*R.dist x
def main (x : ℝ) := K.gate x*K.l x*pulse (R.sig K x)
def loss (x : ℝ) := K.gate x*K.l x*(K.y x*R.H x*slopeP (R.sig K x))
def read (x : ℝ) := R.main K x-R.loss K x
def P (x : ℝ) := K.l x*R.dist x+R.Z x+R.B x



lemma bp : 0 ≤ R.b := R.hp.trans R.hb
lemma cb : R.c^2 ≤ R.b := R.full.trans
  (mul_le_of_le_one_right R.bp (sub_le_self _ R.gp))
lemma Bp (x : ℝ) : 0 ≤ R.B x := mul_nonneg R.bp (sq_nonneg _)
lemma Hp (x : ℝ) : 0 ≤ R.H x := mul_nonneg R.hp (sq_nonneg _)
lemma HB (x : ℝ) : R.H x ≤ R.B x := mul_le_mul_of_nonneg_right R.hb (sq_nonneg _)
lemma Bu (h : x ≤ t) : R.B t ≤ R.B x := mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg h)) _) R.bp

lemma shift (t x : ℝ) : R.B t = R.B x * (exp (x-t))^2 := by
  rw [B,B,show -t = -x+(x-t) by ring,Real.exp_add]
  ring

lemma B_d (x : ℝ) : HasDerivAt R.B (-2*R.B x) x := by
  refine ((((hasDerivAt_id' x).neg.exp).pow 2).const_mul R.b).congr_deriv ?_
  unfold B
  simp only [Pi.neg_apply]
  ring

lemma H_d (x : ℝ) : HasDerivAt R.H (-2*R.H x) x := by
  refine ((((hasDerivAt_id' x).neg.exp).pow 2).const_mul R.h).congr_deriv ?_
  unfold H
  simp only [Pi.neg_apply]
  ring

lemma Z_d (x : ℝ) : HasDerivAt R.Z (-(R.Z x+R.B x)) x := by
  refine ((((hasDerivAt_id' x).neg.exp).const_mul (2*R.c)).add (R.B_d x)).congr_deriv ?_
  unfold Z
  simp only [Pi.neg_apply]
  ring

lemma dist_d (x : ℝ) : HasDerivAt R.dist (R.Z x+R.B x) x := by
  simpa only [neg_neg] using! (R.Z_d x).const_sub R.gap

lemma sig_d (x : ℝ) : HasDerivAt (R.sig K) (K.y x*R.P K x) x := by
  refine ((K.y_d x).mul (R.dist_d x)).congr_deriv ?_
  unfold P
  ring


@[fun_prop] lemma B_cont : Continuous R.B := continuous_iff_continuousAt.2 fun x => (R.B_d x).continuousAt
@[fun_prop] lemma H_cont : Continuous R.H := continuous_iff_continuousAt.2 fun x => (R.H_d x).continuousAt
@[fun_prop] lemma Z_cont : Continuous R.Z := continuous_iff_continuousAt.2 fun x => (R.Z_d x).continuousAt
@[fun_prop] lemma dist_cont : Continuous R.dist := continuous_iff_continuousAt.2 fun x => (R.dist_d x).continuousAt
@[fun_prop] lemma sig_cont : Continuous (R.sig K) := continuous_iff_continuousAt.2 fun x => (R.sig_d K x).continuousAt
@[fun_prop] lemma main_cont : Continuous (R.main K) := by unfold main; fun_prop
@[fun_prop] lemma loss_cont : Continuous (R.loss K) := by unfold loss; fun_prop
@[fun_prop] lemma read_cont : Continuous (R.read K) := (R.main_cont K).sub (R.loss_cont K)

lemma main_pos (hx : K.X ≤ x) : 0 ≤ R.main K x :=
  mul_nonneg (mul_nonneg (K.gate_pos _) (K.lp hx)) (pulse_pos _)

lemma read_def (x : ℝ) : R.read K x = K.gate x*K.l x*
    (pulse (R.sig K x)-K.y x*R.H x*slopeP (R.sig K x)) := by
  rw [read,main,loss,mul_sub]

lemma B_lim : Tendsto R.B atTop (𝓝 0) := by
  simpa only [B,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using!
    (tendsto_const_nhds (x := R.b)).mul
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).pow 2)

lemma B_int (x : ℝ) : IntegrableOn R.B (Ioi x) ∧ (∫ t in Ioi x, R.B t) = R.B x/2 := by
  have hd (t : ℝ) (_ : t ∈ Ici x) : HasDerivAt (fun t => -R.B t/2) (R.B t) t := by
    refine ((R.B_d t).neg.div_const 2).congr_deriv (by ring)
  have ht : Tendsto (fun t => -R.B t/2) atTop (𝓝 0) := by
    simpa using R.B_lim.neg.div_const 2
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun t _ => R.Bp t) ht,
    (integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t _ => R.Bp t) ht).trans (by ring)⟩

end Ray

end Gravity.QEI.Shell
