import Gpt.GrailQShellThreshold

/-! Compact annular pressure. The one-sided logarithmic derivative
bound is invoked only to control rays of very large intercept. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

def crest (s : ℝ) := θ (s-1) - θ (s-32)
def edge (s : ℝ) := Flux.slope (s-1) - Flux.slope (s-32)

section
open Real.smoothTransition

lemma crest_pos (s : ℝ) : 0 ≤ crest s :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith : s-32 ≤ s-1))
lemma crest_le (s : ℝ) : crest s ≤ 1 :=
  (sub_le_self _ (nonneg _)).trans (le_one _)
lemma crest_zero (hs : s ≤ 1) : crest s = 0 := by
  rw [crest,θ,zero_of_nonpos (by linarith : s-1 ≤ 0),
    zero_of_nonpos (by linarith : s-32 ≤ 0),sub_zero]
lemma crest_late (hs : 33 ≤ s) : crest s = 0 := by
  rw [crest,θ,one_of_one_le (by linarith : 1 ≤ s-1),
    one_of_one_le (by linarith : 1 ≤ s-32),sub_self]
lemma crest_peak (hs : 2 ≤ s) (hu : s ≤ 32) : crest s = 1 := by
  rw [crest,θ,one_of_one_le (by linarith : 1 ≤ s-1),
    zero_of_nonpos (by linarith : s-32 ≤ 0),sub_zero]
lemma edge_zero (hs : s ≤ 1) : edge s = 0 := by
  rw [edge,slope_left (by linarith : s-1 ≤ 0),
    slope_left (by linarith : s-32 ≤ 0),sub_zero]
lemma edge_late (hs : 33 ≤ s) : edge s = 0 := by
  rw [edge,slope_right (by linarith : 1 ≤ s-1),
    slope_right (by linarith : 1 ≤ s-32),sub_self]

@[fun_prop] lemma crest_smooth : ContDiff ℝ ∞ crest := by
  have ht : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  unfold crest
  fun_prop

@[fun_prop] lemma edge_smooth : ContDiff ℝ ∞ edge := by
  have ht : ContDiff ℝ ∞ Flux.slope := (contDiff_infty_iff_deriv.mp
    (show ContDiff ℝ ∞ θ from Real.smoothTransition.contDiff)).2
  unfold edge
  fun_prop

@[fun_prop] lemma crest_cont : Continuous crest := crest_smooth.continuous
@[fun_prop] lemma edge_cont : Continuous edge := edge_smooth.continuous

lemma crest_d (s : ℝ) : HasDerivAt crest (edge s) s := by
  have hd (a : ℝ) : HasDerivAt (fun x => θ (x-a)) (Flux.slope (s-a)) s := by
    refine ((θ_diff (s-a)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const a)).congr_deriv ?_
    exact mul_one _
  exact (hd 1).sub (hd 32)

lemma edge_gate (h : 0 ≤ l) (hu : l ≤ 1/64) (s : ℝ) :
    0 ≤ (3-(1-l)*s)*edge s := by
  have hp : 0 ≤ 1-l := by linarith
  rcases le_or_gt s 2 with hh|hh
  · rw [edge,slope_left (by linarith : s-32 ≤ 0),sub_zero]
    exact mul_nonneg (by linarith only [mul_le_mul_of_nonneg_left hh hp,h]) (slope_pos _)
  rw [edge,slope_right (by linarith : 1 ≤ s-1),zero_sub]
  rcases le_or_gt s 32 with ht|ht
  · rw [slope_left (by linarith : s-32 ≤ 0),neg_zero,mul_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [mul_le_mul_of_nonneg_left ht.le hp,hu]) (neg_nonpos.mpr (slope_pos _))

end

def Slow (l : ℝ → ℝ) := ∀ᶠ x in atTop, -l x/2 ≤ deriv l x

structure Clock.Control (K : Clock) : Prop where
  slope : ∀ s, |edge s| ≤ K.X/64
  decay : ∀ {x}, K.X ≤ x → -K.l x/2 ≤ deriv K.l x

theorem Late.controlled {l : ℝ → ℝ} (hl : Late l) (hs : Slow l) :
    ∃ K : Clock, K.l =ᶠ[atTop] l ∧ K.Control := by
  obtain ⟨g,hg,he⟩ := hl.extend
  obtain ⟨A,hA⟩ := eventually_atTop.1 he
  obtain ⟨C,_,hC⟩ := slope_cap
  obtain ⟨M,_,hM⟩ := slopeP_cap
  obtain ⟨X,hX⟩ := eventually_atTop.1
    (hg.pace.and (hs.and ((eventually_gt_atTop A).and (eventually_ge_atTop (64*C)))))
  let R := max X (max 64 (64*M))
  have hlr : 64 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hmr : 64*M ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hxr : X ≤ R := le_max_left _ _
  have hp : ∀ {x}, R ≤ x → 0 ≤ g x ∧ g x * exp (∫ t in R..x, g t) ≤ 1/R := by
    intro x hx
    have hp : 0 < R := by linarith only [hlr]
    have hu := hp.trans_le hx
    have he (t : ℝ) (ht : t ∈ Icc R x) := hX _ ((show X ≤ R from le_max_left _ _).trans ht.1) |>.1
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Icc R x) :=
      continuousOn_const.div continuousOn_id (fun t h => (hp.trans_le h.1).ne')
    have hi := hc.intervalIntegrable_of_Icc (μ := volume) hx
    have hh : (∫ t in R..x, g t) ≤ log x-log R := by
      refine (intervalIntegral.integral_mono_on hx
        (hg.smooth.continuous.intervalIntegrable _ _) hi (fun t h => (he t h).2)).trans_eq ?_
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
  refine ⟨⟨R,g,hg.smooth,hg.total,hlr,fun s => (hM s).trans (by linarith only [hmr]),hp⟩,
    he,⟨?_,?_⟩⟩
  · intro s
    have hc := (hX _ hxr).2.2.2
    change |edge s| ≤ R/64
    rw [edge,abs_le]
    constructor <;> linarith only [hc,hC (s-1),hC (s-32),slope_pos (s-1),slope_pos (s-32)]
  intro t ht
  obtain ⟨_,hd,ht',_⟩ := hX t (hxr.trans ht)
  have he' : g =ᶠ[𝓝 t] l := (lt_mem_nhds ht').mono fun u hu => hA u (le_of_lt hu)
  change -g t/2 ≤ deriv g t
  rwa [he'.self_of_nhds,he'.deriv_eq]

lemma Slow.step {l : ℝ → ℝ} (hd : Slow l)
    (hp : ∀ᶠ x in atTop, 0 ≤ l x ∧ DifferentiableAt ℝ l x) :
    Slow (fun x => l (log x)/x) := by
  filter_upwards [eventually_ge_atTop (3:ℝ),Real.tendsto_log_atTop.eventually hd,
    Real.tendsto_log_atTop.eventually hp] with x hx he hh
  have hp' : 0 < x := by linarith
  have hu : HasDerivAt (fun x => l (log x)/x)
      ((deriv l (log x)*x⁻¹*x-l (log x)*1)/x^2) x :=
    (hh.2.hasDerivAt.comp x (Real.hasDerivAt_log hp'.ne')).div (hasDerivAt_id' x) hp'.ne'
  rw [hu.deriv]
  field_simp
  nlinarith only [he,mul_le_mul_of_nonneg_right hx hh.1]

theorem iterated_slow (n : ℕ) : Slow (iterated n) := by
  induction n with
  | zero =>
    have hs : Slow (fun _ => (1:ℝ)) := by
      filter_upwards with x
      norm_num
    exact hs.step (Eventually.of_forall fun _ =>
      ⟨zero_le_one,differentiableAt_const _⟩)
  | succ n ih =>
    refine ih.step ?_
    filter_upwards [(iterated_late n).pace,(iterated_late n).smooth] with x hx he
    exact ⟨hx.1,he.differentiableAt (by simp)⟩

end Gravity.QEI.Shell

/-! A local correction to the pressure integral controls the signed
transverse derivative on both edges of an annulus. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

lemma correction_nonneg {A B H U k e : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) (hb : H ≤ B)
    (hu : 2*U*k ≤ A) (hk : 0 ≤ k) (hd : -k/2 ≤ e) :
    0 ≤ k*(A+B)^2 + ((e*H + k*(-2*H))*(A+B)-k*H*(U*k+ -2*B)) := by
  have hp := hh.trans hb
  have h₁ : 0 ≤ 2*(A+B)^2 - H*(A+B) - 4*H*A - 2*H*U*k := by
    linarith only [sq_nonneg A,sq_nonneg (A-B),mul_le_mul_of_nonneg_left hu hh,
      mul_le_mul_of_nonneg_right hb ha,mul_le_mul_of_nonneg_right hb hp]
  linarith only [mul_nonneg hk h₁,mul_nonneg (mul_nonneg
    (by linarith only [hd] : 0 ≤ 2*e+k) hh) (add_nonneg ha hp)]

namespace Ray
variable (R : Ray) (K : Clock)

def center (x : ℝ) := R.gap-3/K.y x
def spread (x : ℝ) := R.center K x+R.B x
def coeff (x : ℝ) := K.l x*R.H x/R.spread K x
def bonus (x : ℝ) := R.coeff K x*crest (R.sig K x)
def income (x : ℝ) := K.gate x*K.l x*crest (R.sig K x)
def charge (x : ℝ) := K.gate x*K.l x*(K.y x*R.H x*edge (R.sig K x))
def gainC (x : ℝ) := R.income K x-R.charge K x

@[fun_prop] lemma income_cont : Continuous (R.income K) := by unfold income; fun_prop
@[fun_prop] lemma charge_cont : Continuous (R.charge K) := by unfold charge; fun_prop
@[fun_prop] lemma gainC_cont : Continuous (R.gainC K) :=
  (R.income_cont K).sub (R.charge_cont K)

lemma center_pos (hd : 8 ≤ R.gap*K.y x) : 0 < R.center K x := by
  unfold center
  rw [sub_pos,div_lt_iff₀ (K.y_pos x)]
  linarith

lemma spread_pos (hd : 8 ≤ R.gap*K.y x) : 0 < R.spread K x :=
  add_pos_of_pos_of_nonneg (R.center_pos K hd) (R.Bp _)

lemma center_d (x : ℝ) : HasDerivAt (R.center K) (3/K.y x*K.l x) x := by
  have hp := K.y_pos x
  refine (((hasDerivAt_const x (3:ℝ)).div (K.y_d x) hp.ne').const_sub R.gap).congr_deriv ?_
  field_simp
  ring

lemma coeff_d (x : ℝ) (hd : 8 ≤ R.gap*K.y x) :
    HasDerivAt (R.coeff K) (deriv (R.coeff K) x) x :=
  ((((K.regular.differentiable (by simp) x).hasDerivAt.mul (R.H_d x)).div
    ((R.center_d K x).add (R.B_d x)) (R.spread_pos K hd).ne').differentiableAt).hasDerivAt

lemma coeff_bound (hc : K.Control) (hx : K.X ≤ x) (hd : 8 ≤ R.gap*K.y x) :
    0 ≤ K.l x + deriv (R.coeff K) x := by
  have hh : HasDerivAt (R.coeff K)
      (((deriv K.l x*R.H x+K.l x*(-2*R.H x))*R.spread K x
      - K.l x*R.H x*(3/K.y x*K.l x + -2*R.B x))/(R.spread K x)^2) x :=
    ((K.regular.differentiable (by simp) x).hasDerivAt.mul (R.H_d x)).div
      ((R.center_d K x).add (R.B_d x)) (R.spread_pos K hd).ne'
  have hu : 2*(3/K.y x)*K.l x ≤ R.center K x := by
    unfold center
    have hp := K.y_pos x
    field_simp
    linarith only [hd,K.tiny hx]
  rw [hh.deriv,add_comm,← sub_le_iff_le_add,zero_sub,le_div_iff₀ (pow_pos (R.spread_pos K hd) _)]
  unfold spread
  linarith only [correction_nonneg (R.center_pos K hd).le
    (R.Hp x) (R.HB x) hu (K.lp hx) (hc.decay hx)]

lemma edge_payment (hx : K.X ≤ x) (hd : 8 ≤ R.gap*K.y x) :
    0 ≤ (R.coeff K x*(K.y x*R.P K x)-K.l x*K.y x*R.H x)*edge (R.sig K x) := by
  have hp := R.spread_pos K hd
  have hu : 0 ≤ R.coeff K x :=
    div_nonneg (mul_nonneg (K.lp hx) (R.Hp x)) hp.le
  have he : R.coeff K x*R.spread K x = K.l x*R.H x := div_mul_cancel₀ _ hp.ne'
  have ha : K.y x*(R.P K x-R.spread K x) = 3-(1-K.l x)*R.sig K x := by
    unfold P spread center sig dist
    have hy := K.y_pos x
    field_simp
    ring
  refine (mul_nonneg hu (edge_gate (K.lp hx) (K.tiny hx) (R.sig K x))).trans_eq ?_
  rw [← ha,show K.l x*K.y x*R.H x = R.coeff K x*R.spread K x*K.y x by rw [he]; ring]
  ring


lemma leaves (hg : 0 < R.gap) : ∀ᶠ x in atTop, 33 ≤ R.sig K x := by
  filter_upwards [R.bound_time K hg,
    (K.y_lim.const_mul_atTop hg).eventually (eventually_ge_atTop 66)] with x he hh
  change 66 ≤ R.gap*K.y x at hh
  linarith only [he.2.2,hh]

lemma income_int (hg : 0 < R.gap) (L : ℝ) : IntegrableOn (R.income K) (Ioi L) := by
  refine K.tame (R.income_cont K) 0 ?_ L
  filter_upwards [R.leaves K hg] with x hx
  simp [income,crest_late hx]

lemma charge_int (hg : 0 < R.gap) (L : ℝ) : IntegrableOn (R.charge K) (Ioi L) := by
  refine K.tame (R.charge_cont K) 0 ?_ L
  filter_upwards [R.leaves K hg] with x hx
  simp [charge,edge_late hx]

lemma gainC_int (hg : 0 < R.gap) (L : ℝ) : IntegrableOn (R.gainC K) (Ioi L) :=
  (R.income_int K hg L).sub (R.charge_int K hg L)

lemma rebate (hc : K.Control) (hx : K.X ≤ x) (hd : 8 ≤ R.gap*K.y x) :
    0 ≤ R.gainC K x + deriv (R.bonus K) x ∧ DifferentiableAt ℝ (R.bonus K) x := by
  have he := (R.coeff_d K x hd).mul ((crest_d (R.sig K x)).comp x (R.sig_d K x))
  have hg : K.X+1 ≤ x := by
    have hu := K.growth le_rfl hx
    rw [K.y_start] at hu
    linarith only [hd,hu,mul_le_of_le_one_left (K.y_pos x).le R.gu]
  refine ⟨?_,he.differentiableAt⟩
  change 0 ≤ _ + deriv (R.coeff K * (crest ∘ R.sig K)) x
  rw [he.deriv,Function.comp_apply,gainC,income,charge,K.gate_one hg]
  linarith only [R.edge_payment K hx hd,mul_nonneg (R.coeff_bound K hc hx hd)
    (crest_pos (R.sig K x))]

def provision (L x : ℝ) := (∫ t in L..x, R.gainC K t) + R.bonus K x

lemma ample (hc : K.Control) (hL : K.X ≤ L) (hd : 8 ≤ R.gap*K.y L)
    (hx : L ≤ x) :
    DifferentiableAt ℝ (R.provision K L) x ∧ 0 ≤ deriv (R.provision K L) x := by
  obtain ⟨hp,he⟩ := R.rebate K hc (hL.trans hx) (hd.trans (mul_le_mul_of_nonneg_left
    (K.y_mono hL (hL.trans hx) hx) R.gp))
  have hh : HasDerivAt (fun r => ∫ t in L..r, R.gainC K t) (R.gainC K x) x :=
    intervalIntegral.integral_hasDerivAt_right ((R.gainC_cont K).intervalIntegrable _ _)
      (R.gainC_cont K).stronglyMeasurable.stronglyMeasurableAtFilter (R.gainC_cont K).continuousAt
  have hh' : HasDerivAt (R.provision K L) (R.gainC K x + deriv (R.bonus K) x) x :=
    hh.add he.hasDerivAt
  exact ⟨hh'.differentiableAt,hh'.deriv.symm ▸ hp⟩

theorem far (hc : K.Control) (hg : 0 < R.gap) (hL : K.X ≤ L)
    (hd : 8 ≤ R.gap*K.y L) : 0 ≤ ∫ t in Ioi L, R.gainC K t := by
  have hm : MonotoneOn (R.provision K L) (Ici L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (R.ample K hc hL hd hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (R.ample K hc hL hd (interior_subset hx)).1.differentiableWithinAt) ?_
    exact fun x hx => (R.ample K hc hL hd (interior_subset hx)).2
  have hp : 0 ≤ R.provision K L L := by
    rw [provision,intervalIntegral.integral_same,zero_add]
    exact mul_nonneg (div_nonneg (mul_nonneg (K.lp hL) (R.Hp L))
      (R.spread_pos K hd).le) (crest_pos _)
  refine ge_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi _ (R.gainC_int K hg L) tendsto_id) ?_
  filter_upwards [eventually_ge_atTop L,R.leaves K hg] with x hx he
  simpa [provision,bonus,crest_late he] using hp.trans (hm (mem_Ici.mpr le_rfl) hx hx)

end Ray

end Gravity.QEI.Shell

/-! Calibration on a fixed portion of the plateau and matching of the
two intercept regimes. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

namespace Ray
variable (R : Ray) (K : Clock)

lemma pass (hg : 0 < R.gap) (hh : R.gap*K.y L ≤ D) :
    ∃ T : ℝ, L ≤ T ∧ R.gap*K.y T = D := by
  obtain ⟨T,hl,he⟩ := ((eventually_ge_atTop L).and
    ((K.y_lim.const_mul_atTop hg).eventually (eventually_ge_atTop D))).exists
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hl
    (continuous_const.mul K.y_cont).continuousOn
    (show D ∈ Icc (R.gap*K.y L) (R.gap*K.y T) from ⟨hh,he⟩)
  exact ⟨x,hx.1,he⟩

lemma harvest (hg : 0 < R.gap) (hL : K.X ≤ L) (hb : R.B L ≤ 4)
    (hd : R.gap*K.y L ≤ 8) : 8/28 ≤ ∫ t in Ioi L, R.income K t := by
  have hh : R.gap*K.y (K.delay L) ≤ 20 := by
    linarith only [hd,mul_le_mul_of_nonneg_left (K.twice hL) hg.le]
  obtain ⟨T,hT,ht⟩ := R.pass K hg hh
  obtain ⟨U,hU,hu⟩ := R.pass K hg (show R.gap*K.y T ≤ 28 by linarith)
  have he : K.X+1 ≤ T := by linarith only [K.onwards hL,hL,hT]
  have h₀ : K.X ≤ T := by linarith only [he]
  have hl : L ≤ T := by linarith only [K.onwards hL,hT]
  let J (t : ℝ) := R.gap*(K.l t*K.y t)
  have hJ : Continuous J := continuous_const.mul (K.cont.mul K.y_cont)
  have hp : (∫ t in T..U, J t) ≤ ∫ t in T..U, 28*R.income K t := by
    refine intervalIntegral.integral_mono_on hU (hJ.intervalIntegrable _ _)
      ((continuous_const.mul (R.income_cont K)).intervalIntegrable _ _) ?_
    intro t h
    have h₁ := mul_le_mul_of_nonneg_left (K.y_mono h₀ (h₀.trans h.1) h.1) hg.le
    have h₂ := mul_le_mul_of_nonneg_left
      (K.y_mono (h₀.trans h.1) (h₀.trans hU) h.2) hg.le
    obtain ⟨ha,hb'⟩ := abs_le.mp (R.twice_close K hL hb (hT.trans h.1))
    have hc : crest (R.sig K t) = 1 :=
      crest_peak (by linarith only [ha,h₁,ht]) (by linarith only [hb',h₂,hu])
    rw [income,K.gate_one (he.trans h.1),one_mul,hc,mul_one]
    unfold J
    linarith only [mul_le_mul_of_nonneg_right (h₂.trans_eq hu) (K.lp (h₀.trans h.1))]
  have hd : (∫ t in T..U, J t) = R.gap*K.y U-R.gap*K.y T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (K.y_d t).const_mul R.gap)
      (hJ.intervalIntegrable _ _)
  rw [hd,ht,hu,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hU] at hp
  have hsub : Ioc T U ⊆ Ioi L := fun _ h => hl.trans_lt h.1
  have hi := setIntegral_mono_set (R.income_int K hg L)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t h =>
      mul_nonneg (mul_nonneg (K.gate_pos t) (K.lp (hL.trans h.le)))
        (crest_pos (R.sig K t)))) (Eventually.of_forall hsub)
  linarith only [hp,hi]

lemma charge_bound (hc : K.Control) (hx : K.X ≤ x) : |R.charge K x| ≤ (1/64)*R.B x := by
  have hp := K.start
  have hl := K.lp hx
  have hh := R.Hp x
  rw [charge,show K.gate x*K.l x*(K.y x*R.H x*edge (R.sig K x)) =
    K.gate x*(K.l x*K.y x)*edge (R.sig K x)*R.H x by ring,
    abs_mul,abs_mul,abs_of_nonneg (R.Hp x),
    abs_of_nonneg (mul_nonneg (K.gate_pos _) (mul_nonneg hl (K.y_pos x).le))]
  refine mul_le_mul ?_ (R.HB x) hh (by norm_num)
  refine (mul_le_mul ((mul_le_of_le_one_left (mul_nonneg hl (K.y_pos x).le)
    (K.gate_le x)).trans (K.ly hx)) (hc.slope _) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

lemma moderate (hc : K.Control) (hg : 0 < R.gap) (hL : K.X ≤ L) (hb : R.B L ≤ 4) (hd : R.gap*K.y L ≤ 8) :
    1/16 ≤ ∫ t in Ioi L, R.gainC K t := by
  have hm := R.harvest K hg hL hb hd
  have hi := R.charge_int K hg L
  have he : (∫ t in Ioi L, R.charge K t) ≤ ∫ t in Ioi L, (1/64)*R.B t :=
    setIntegral_mono_on hi ((R.B_int L).1.const_mul _) measurableSet_Ioi fun t ht =>
      (le_abs_self _).trans (R.charge_bound K hc (hL.trans ht.le))
  rw [integral_const_mul,(R.B_int L).2] at he
  unfold gainC
  rw [integral_sub (R.income_int K hg L) hi]
  linarith only [hm,he,hb]

lemma close_intercept (hc : K.Control) (hg : 0 < R.gap) (hb : R.b ≤ 4) :
    1/16 ≤ ∫ t in Ioi K.X, R.gainC K t := by
  refine R.moderate K hc hg le_rfl ?_ ?_
  · have he := R.Bu (show 0 ≤ K.X from K.start.le)
    exact he.trans (show R.B 0 ≤ 4 by simpa [B] using hb)
  rw [K.y_start,mul_one]
  exact R.gu.trans (by norm_num)

lemma dark_large (x : ℝ) (hb : 4 ≤ R.B x) : R.gainC K x = 0 := by
  let c := R.c*exp (-x)
  have hc : c^2 ≤ R.B x*(1-R.gap) := by
    unfold c B
    rw [mul_pow,mul_right_comm R.b]
    exact mul_le_mul_of_nonneg_right R.full (sq_nonneg _)
  have hd : R.dist x ≤ 0 := by
    have hu : 0 < R.B x := by linarith
    have he : R.Z x = 2*c+R.B x := by unfold Z c; ring
    unfold dist
    rw [he]
    apply nonpos_of_mul_nonpos_right _ hu
    linarith only [hc,sq_nonneg (c+R.B x/2),mul_le_mul_of_nonneg_left hb hu.le,
      mul_nonneg R.gp hu.le]
  have hs : R.sig K x ≤ 1 :=
    (mul_nonpos_of_nonneg_of_nonpos (K.y_pos x).le hd).trans zero_le_one
  simp [gainC,income,charge,edge_zero hs,crest_zero hs]

lemma split_gain (hg : 0 < R.gap) (hx : K.X ≤ x) :
    (∫ t in Ioi K.X, R.gainC K t) =
      (∫ t in K.X..x, R.gainC K t)+(∫ t in Ioi x, R.gainC K t) := by
  rw [intervalIntegral.integral_of_le hx]
  have hi := R.gainC_int K hg K.X
  have he : Ioc K.X x ∪ Ioi x = Ioi K.X := Ioc_union_Ioi_eq_Ioi hx
  have hd : Disjoint (Ioc K.X x) (Ioi x) :=
    Set.disjoint_left.mpr fun _ h h' => h'.not_ge h.2
  exact he ▸ setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (R.gainC_int K hg x)


lemma arrive (hg : 0 < R.gap) :
    ∃ L, K.X ≤ L ∧ R.B L ≤ 4 ∧
      (∫ t in Ioi K.X, R.gainC K t) = ∫ t in Ioi L, R.gainC K t := by
  rcases le_or_gt (R.B K.X) 4 with h|h
  · exact ⟨K.X,le_rfl,h,rfl⟩
  obtain ⟨T,ht,hb⟩ := ((eventually_ge_atTop K.X).and
    (R.B_lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4)))).exists
  obtain ⟨L,hl,he⟩ := intermediate_value_Icc' ht R.B_cont.continuousOn
    (show (4:ℝ) ∈ Icc (R.B T) (R.B K.X) from ⟨hb,h.le⟩)
  refine ⟨L,hl.1,he.le,?_⟩
  have hh : (∫ t in K.X..L, R.gainC K t) = 0 := by
    rw [intervalIntegral.integral_of_le hl.1]
    exact setIntegral_eq_zero_of_forall_eq_zero
      (fun t ht => R.dark_large K t (he.symm.trans_le (R.Bu ht.2)))
  rw [R.split_gain K hg hl.1,hh,zero_add]

theorem all_sign (hc : K.Control) (hg : 0 < R.gap) :
    0 ≤ ∫ t in Ioi K.X, R.gainC K t := by
  obtain ⟨L,hL,hb,he⟩ := R.arrive K hg
  rw [he]
  rcases le_or_gt (R.gap*K.y L) 8 with hd|hd
  · exact (by norm_num : (0:ℝ) ≤ 1/16).trans (R.moderate K hc hg hL hb hd)
  exact R.far K hc hg hL hd.le

#print axioms all_sign
#print axioms close_intercept

end Ray

end Gravity.QEI.Shell
