import Gpt.GrailQShellBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A remote time scale works for an entire set of intercepts. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
namespace Ray
variable (R : Ray) (K : Clock)


lemma soon (hL : K.X ≤ L) (hx : K.delay L ≤ x) : K.X ≤ x :=
  hL.trans ((show L ≤ K.delay L by linarith only [K.onwards hL]).trans hx)

lemma twice_close (hL : K.X ≤ L) (hb : R.B L ≤ 4) (hx : K.delay L ≤ x) :
    |R.sig K x-R.gap*K.y x| ≤ 1 := by
  have hl : L ≤ x := by linarith only [K.onwards hL,hx]
  have hy := K.y_pos x
  have he : exp (L-x) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hl)
  have he' := Real.exp_pos (L-x)
  have hc : |R.c*exp (-L)| ≤ 2 := by
    have hu := mul_le_mul_of_nonneg_right R.cb (sq_nonneg (exp (-L)))
    rw [B] at hb
    nlinarith only [hu,hb,sq_abs (R.c*exp (-L)),mul_pow R.c (exp (-L)) 2]
  have hz : |R.Z x| ≤ 8*exp (L-x) := by
    unfold Z
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (R.Bp _),R.shift x L,
      show 2*R.c*exp (-x) = 2*(R.c*exp (-L))*exp (L-x) by
        rw [show -x = -L+(L-x) by ring,Real.exp_add]; ring,
      abs_mul,abs_mul,abs_of_pos he',abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right hc he'.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg (exp (L-x))),
      mul_le_mul_of_nonneg_right he he'.le]
  have he2 : 8*K.y x*exp (L-x) ≤ 1 := by
    rw [show exp (L-x) = (exp (x-L))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring,← div_eq_mul_inv]
    rw [div_le_iff₀ (Real.exp_pos _)]
    unfold Clock.delay at hx
    linarith only [K.growth hL hl,hx,hl,Real.add_one_le_exp (x-L)]
  rw [show R.sig K x-R.gap*K.y x = -(K.y x*R.Z x) by unfold sig dist; ring,
    abs_neg,abs_mul,abs_of_pos hy]
  linarith only [he2,mul_le_mul_of_nonneg_left hz hy.le]

lemma small_null (hg : R.gap = 0) (hc : -1 ≤ R.c) (hx : K.X ≤ x) :
    R.sig K x ≤ 1 := by
  have ht := K.start.trans_le hx
  have hh : R.dist x ≤ 2 * exp (-x) := by
    rw [dist,hg,Z]
    linarith only [R.Bp x,mul_le_mul_of_nonneg_right hc (Real.exp_pos (-x)).le]
  refine (mul_le_mul_of_nonneg_left hh (K.y_pos x).le).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  linarith only [ht,K.y_upper hx,Real.add_one_le_exp x]

lemma big (hL : K.X ≤ L) (hb : R.B L ≤ 4)
    (hx : K.delay L ≤ x) (hd : 4 ≤ R.gap*K.y x) :
    2 ≤ R.sig K x ∧ R.gap*K.y x/2 ≤ R.sig K x ∧ R.sig K x ≤ 2*(R.gap*K.y x) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (R.twice_close K hL hb hx)
  constructor
  · linarith only [hl,hd]
  exact ⟨by linarith only [hl,hd],by linarith only [hu,hd]⟩

lemma threshold (hg : 0 < R.gap) (L : ℝ) :
    ∃ T : ℝ, K.delay L ≤ T ∧ R.gap*K.y T = max 4 (R.gap*K.y (K.delay L)) := by
  have ht : Tendsto (fun t => R.gap*K.y t) atTop atTop :=
    K.y_lim.const_mul_atTop hg
  obtain ⟨T,hl,hh⟩ := ((eventually_ge_atTop (K.delay L)).and
    (ht.eventually (eventually_ge_atTop (max 4 (R.gap*K.y (K.delay L)))))).exists
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hl
    (continuous_const.mul K.y_cont).continuousOn
    (show max 4 (R.gap*K.y (K.delay L)) ∈ Icc (R.gap*K.y (K.delay L)) (R.gap*K.y T) from
      ⟨le_max_right _ _,hh⟩)
  exact ⟨x,hx.1,he⟩

lemma bound_time (hg : 0 < R.gap) :
    ∀ᶠ x in atTop, K.X ≤ x ∧ 2 ≤ R.sig K x ∧ R.gap*K.y x/2 ≤ R.sig K x := by
  obtain ⟨L,hl,hb⟩ := ((eventually_ge_atTop K.X).and
    (R.B_lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4)))).exists
  filter_upwards [eventually_ge_atTop (K.delay L),
    (K.y_lim.const_mul_atTop hg).eventually (eventually_ge_atTop 4)] with x hx hd
  obtain ⟨h₁,h₂,_⟩ := R.big K hl hb hx hd
  exact ⟨soon K hl hx,h₁,h₂⟩

lemma bound_light (hg : R.gap = 0) : ∀ᶠ x in atTop, R.sig K x ≤ 1 := by
  obtain ⟨L,hl,hb⟩ := ((eventually_ge_atTop K.X).and
    (R.B_lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4)))).exists
  filter_upwards [eventually_ge_atTop (K.delay L)] with x hx
  simpa only [hg,zero_mul,sub_zero] using ((abs_le.mp (R.twice_close K hl hb hx)).2)

end Ray

end Gravity.QEI.Shell

/-! Absolute integrability on the logarithmic ray, before any use of
the sign of the accumulated flux. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

lemma Clock.tame (K : Clock) {f : ℝ → ℝ} (hf : Continuous f)
    (C : ℝ) (he : ∀ᶠ u in atTop, |f u| ≤ C*K.take u) (L : ℝ) :
    IntegrableOn f (Ioi L) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_ge_atTop K.X).and he)
  have ht := (hT T le_rfl).1
  have hh (t : ℝ) (h : T ≤ t) := (hT t h).2
  have hi : IntegrableOn f (Ioi T) := by
    refine ((K.take_int ht).const_mul C).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    simpa only [Real.norm_eq_abs] using hh t h.le
  refine ((hf.integrableOn_Icc (a := L) (b := T)).union hi).mono_set ?_
  intro x hx
  rcases le_or_gt x T with h|h
  · exact Or.inl ⟨hx.le,h⟩
  exact Or.inr h

namespace Ray
variable (R : Ray) (K : Clock)

lemma main_upper (hg : 0 < R.gap) :
    ∀ᶠ x in atTop, |R.main K x| ≤ (2/R.gap)*K.take x := by
  filter_upwards [R.bound_time K hg] with x hx
  obtain ⟨h,h₁,h₂⟩ := hx
  have hp : 0 < R.sig K x := by linarith only [h₁]
  have hy := K.y_pos x
  rcases (K.lp h).eq_or_lt with he|hl
  · simp [main,Clock.take,← he]
  rw [abs_of_nonneg (R.main_pos K h),main,pulse_late h₁,Clock.take]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hl.le (K.gate_le x)) (by positivity : 0 ≤ 1/R.sig K x)).trans ?_
  field_simp
  linarith only [h₂]

lemma main_int (L : ℝ) : IntegrableOn (R.main K) (Ioi L) := by
  rcases R.gp.eq_or_lt with hg|hg
  · refine K.tame (R.main_cont K) 0 ?_ L
    filter_upwards [R.bound_light K hg.symm] with x hx
    simp [main,pulse_zero hx]
  exact K.tame (R.main_cont K) _ (R.main_upper K hg) L

lemma loss_bound (hx : K.X ≤ x) : |R.loss K x| ≤ (1/64)*R.B x := by
  have hp := K.start
  have hl := K.lp hx
  have hh := R.Hp x
  rw [loss,show K.gate x*K.l x*(K.y x*R.H x*slopeP (R.sig K x)) =
    K.gate x*(K.l x*K.y x)*slopeP (R.sig K x)*R.H x by ring,
    abs_mul,abs_mul,abs_of_nonneg (R.Hp x),
    abs_of_nonneg (mul_nonneg (K.gate_pos _) (mul_nonneg hl (K.y_pos x).le))]
  refine mul_le_mul ?_ (R.HB x) hh (by norm_num)
  refine (mul_le_mul ((mul_le_of_le_one_left (mul_nonneg hl (K.y_pos x).le)
    (K.gate_le x)).trans (K.ly hx)) (K.slope _) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

lemma loss_int (hx : K.X ≤ x) : IntegrableOn (R.loss K) (Ioi x) := by
  refine ((R.B_int x).1.const_mul (1/64:ℝ)).mono'
    (R.loss_cont K).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs] using R.loss_bound K (hx.trans ht.le)

lemma read_int (hx : K.X ≤ x) : IntegrableOn (R.read K) (Ioi x) :=
  (R.main_int K x).sub (R.loss_int K hx)

end Ray

end Gravity.QEI.Shell

/-! No condition on the time derivative of the prescribed tail.
Once the gap times y is large, the radial transition can enter only
on the outward part of the normalized distance. A monotone test
charges its entire positive variation at the largest permitted rate. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
namespace Ray
variable (R : Ray) (K : Clock)


def tab (x : ℝ) := θ (R.sig K x-1)
def rate (x : ℝ) := Flux.slope (R.sig K x-1)*(K.y x*R.P K x)

lemma tab_d (x : ℝ) : HasDerivAt (R.tab K) (R.rate K x) x :=
  (θ_diff _).hasDerivAt.comp x ((R.sig_d K x).sub_const 1)

lemma tab_lim (hg : 0 < R.gap) : Tendsto (R.tab K) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [R.bound_time K hg] with x hx
  exact (Real.smoothTransition.one_of_one_le
    (by linarith only [hx.2.1] : 1 ≤ R.sig K x-1)).symm

lemma tab_charge (hx : K.X ≤ x) (hd : 2 ≤ R.gap*K.y x) :
    0 ≤ R.rate K x ∧ R.loss K x ≤ K.l x*R.rate K x := by
  have hy := K.y_pos x
  have hl := K.lp hx
  have hh := R.Hp x
  have hu := K.gate_pos x
  rcases le_or_gt (R.sig K x) 1 with h|h
  · rw [rate,loss,slopeP_zero h,slope_left (sub_nonpos.mpr h)]
    simp
  rcases le_or_gt 2 (R.sig K x) with he|he
  · rw [rate,loss,slopeP_late he,slope_right (by linarith only [he] :
      1 ≤ R.sig K x-1),zero_mul,mul_zero]
    exact ⟨le_rfl,mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))⟩
  have hs : 0 < R.dist x := pos_of_mul_pos_right (zero_lt_one.trans h : 0 < K.y x*R.dist x)
    hy.le
  have hz : 0 ≤ R.Z x := by
    apply nonneg_of_mul_nonneg_right _ hy
    unfold sig dist at he
    linarith only [hd,he]
  have hp : R.H x ≤ R.P K x := (R.HB x).trans
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg hl hs.le) hz))
  have hr := slope_pos (R.sig K x-1)
  have ht := mul_nonneg (mul_nonneg hy.le hh) hr
  have hn := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hy.le) hr
  rw [loss,rate]
  constructor
  · exact mul_nonneg hr (mul_nonneg hy.le (hh.trans hp))
  have he' := mul_le_mul_of_nonneg_left (rise_le (R.sig K x)) (mul_nonneg hy.le hh)
  linarith only [mul_le_mul_of_nonneg_left he' (mul_nonneg hu hl),
    mul_le_of_le_one_left (mul_nonneg hl ht) (K.gate_le x),mul_le_mul_of_nonneg_left hn hl]

lemma tab_cost (hg : 0 < R.gap) (hL : K.X ≤ L) (hd : 2 ≤ R.gap*K.y L) :
    (∫ t in Ioi L, R.loss K t) ≤ 1/(64*K.y L) := by
  have hh (t : ℝ) (ht : t ∈ Ioi L) := R.tab_charge K (hL.trans ht.le)
    (hd.trans (mul_le_mul_of_nonneg_left (K.y_mono hL (hL.trans ht.le) ht.le) hg.le))
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a := L)
    (fun t _ => R.tab_d K t) (fun t ht => (hh t ht).1) (R.tab_lim K hg)
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' (a := L)
    (fun t _ => R.tab_d K t) (fun t ht => (hh t ht).1) (R.tab_lim K hg)
  have hp := K.y_pos L
  calc
    _ ≤ ∫ t in Ioi L, (1/(64*K.y L))*R.rate K t := by
      refine setIntegral_mono_on (R.loss_int K hL) (hi.const_mul _) measurableSet_Ioi ?_
      intro t ht
      exact (hh t ht).2.trans (mul_le_mul_of_nonneg_right
        (K.cap hL ht.le) (hh t ht).1)
    _ ≤ _ := by
      rw [integral_const_mul,he]
      exact mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (Real.smoothTransition.nonneg _))

end Ray

end Gravity.QEI.Shell

/-! Direct lower bounds on the positive part are uniform in the
timelike speed, even at arbitrarily late compensation times. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
namespace Ray
variable (R : Ray) (K : Clock)


lemma calibrate (hg : 0 < R.gap) (hL : K.X ≤ L) (hb : R.B L ≤ 4) :
    1/(2*max 4 (R.gap*K.y (K.delay L))) ≤ ∫ t in Ioi L, R.main K t := by
  obtain ⟨T,ht,he⟩ := R.threshold K hg L
  have hlt : L ≤ T := by linarith only [K.onwards hL,ht]
  have hx := hL.trans hlt
  have hi := K.take_int hx
  have hh : ∀ t ∈ Ioi T, (1/(2*R.gap))*K.take t ≤ R.main K t := by
    intro t h
    have hu : T ≤ t := h.le
    have hv : 4 ≤ R.gap*K.y t := ((le_max_left _ _).trans_eq he.symm).trans
      (mul_le_mul_of_nonneg_left (K.y_mono hx (hx.trans hu) hu) hg.le)
    obtain ⟨hh,_,hn⟩ := R.big K hL hb (ht.trans hu) hv
    have hp : 0 < R.sig K t := by linarith only [hh]
    have hy := K.y_pos t
    rcases (K.lp (hx.trans hu)).eq_or_lt with he|hl
    · simp [main,Clock.take,← he]
    rw [main,K.gate_one (by linarith only [hu,ht,hL,K.onwards hL]),one_mul,
      pulse_late hh,Clock.take]
    field_simp
    linarith only [hn]
  calc
    _ = ∫ t in Ioi T, (1/(2*R.gap))*K.take t := by
      rw [integral_const_mul,K.take_val hx,← he]
      ring
    _ ≤ ∫ t in Ioi T, R.main K t := setIntegral_mono_on
      (hi.const_mul _) (R.main_int K T) measurableSet_Ioi hh
    _ ≤ _ := setIntegral_mono_set (R.main_int K L)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ h => R.main_pos K (hL.trans h.le))
      (Eventually.of_forall (Ioi_subset_Ioi hlt))

lemma mild (hg : 0 < R.gap) (hL : K.X ≤ L) (hb : R.B L ≤ 4) (hd : R.gap*K.y L ≤ 2) :
    1/16 ≤ ∫ t in Ioi L, R.read K t := by
  have hu : R.gap*K.y (K.delay L) ≤ 4 := by
    linarith only [hd,mul_le_mul_of_nonneg_left (K.twice hL) hg.le]
  have hm := R.calibrate K hg hL hb
  rw [max_eq_left hu] at hm
  have hi := R.loss_int K hL
  have he : (∫ t in Ioi L, R.loss K t) ≤ ∫ t in Ioi L, (1/64)*R.B t :=
    setIntegral_mono_on hi ((R.B_int L).1.const_mul _) measurableSet_Ioi fun t ht =>
      (le_abs_self _).trans (R.loss_bound K (hL.trans ht.le))
  rw [integral_const_mul,(R.B_int L).2] at he
  unfold read
  rw [integral_sub (R.main_int K L) hi]
  linarith only [hm,he,hb]

lemma near (hg : 0 < R.gap) (hb : R.b ≤ 4) :
    1/16 ≤ ∫ t in Ioi K.X, R.read K t := by
  refine R.mild K hg le_rfl ?_ ?_
  · have he := R.Bu (show 0 ≤ K.X from K.start.le)
    exact he.trans (show R.B 0 ≤ 4 by simpa [B] using hb)
  rw [K.y_start,mul_one]
  exact R.gu.trans (by norm_num)

end Ray

end Gravity.QEI.Shell

/-! Enter the velocity ball once. Its complement at earlier logarithmic
times sees zero pressure independently of the detailed shell schedule. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
namespace Ray
variable (R : Ray) (K : Clock)


lemma off_large (x : ℝ) (hb : 4 ≤ R.B x) : R.read K x = 0 := by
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
  simp [read,main,loss,slopeP_zero hs,pulse_zero hs]

lemma split_read (hx : K.X ≤ x) :
    (∫ t in Ioi K.X, R.read K t) =
      (∫ t in K.X..x, R.read K t)+(∫ t in Ioi x, R.read K t) := by
  rw [intervalIntegral.integral_of_le hx]
  have hi := R.read_int K le_rfl
  have he : Ioc K.X x ∪ Ioi x = Ioi K.X := Ioc_union_Ioi_eq_Ioi hx
  have hd : Disjoint (Ioc K.X x) (Ioi x) :=
    Set.disjoint_left.mpr fun _ h h' => h'.not_ge h.2
  exact he ▸ setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (R.read_int K hx)


lemma start :
    ∃ L, K.X ≤ L ∧ R.B L ≤ 4 ∧
      (∫ t in Ioi K.X, R.read K t) = ∫ t in Ioi L, R.read K t := by
  rcases le_or_gt (R.B K.X) 4 with h|h
  · exact ⟨K.X,le_rfl,h,rfl⟩
  obtain ⟨T,ht,hb⟩ := ((eventually_ge_atTop K.X).and
    (R.B_lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 4)))).exists
  obtain ⟨L,hl,he⟩ := intermediate_value_Icc' ht R.B_cont.continuousOn
    (show (4:ℝ) ∈ Icc (R.B T) (R.B K.X) from ⟨hb,h.le⟩)
  refine ⟨L,hl.1,he.le,?_⟩
  have hh : (∫ t in K.X..L, R.read K t) = 0 := by
    rw [intervalIntegral.integral_of_le hl.1]
    exact setIntegral_eq_zero_of_forall_eq_zero
      (fun t ht => R.off_large K t (he.symm.trans_le (R.Bu ht.2)))
  rw [R.split_read K hl.1,hh,zero_add]

lemma timelike (hg : 0 < R.gap) : 0 ≤ ∫ t in Ioi K.X, R.read K t := by
  obtain ⟨L,hL,hb,he⟩ := R.start K
  rw [he]
  rcases le_or_gt (R.gap*K.y L) 2 with hd|hd
  · exact (by norm_num : (0:ℝ) ≤ 1/16).trans (R.mild K hg hL hb hd)
  have hu : 2*max 4 (R.gap*K.y (K.delay L)) ≤ 64*K.y L := by
    have hf := mul_le_of_le_one_left (K.y_pos (K.delay L)).le R.gu
    have ht : max 4 (R.gap*K.y (K.delay L)) ≤ 32*K.y L := max_le
      (by linarith only [K.y_one hL]) (by linarith only [hf,K.twice hL,K.y_one hL])
    linarith only [ht]
  unfold read
  rw [integral_sub (R.main_int K L) (R.loss_int K hL)]
  exact sub_nonneg.mpr ((R.tab_cost K hg hL hd.le).trans ((one_div_le_one_div_of_le
    (by linarith only [le_max_left 4 (R.gap*K.y (K.delay L))]) hu).trans (R.calibrate K hg hL hb)))

#print axioms timelike

end Ray

end Gravity.QEI.Shell

/-! A radial, divergence-free purely spatial tensor. We differentiate
the Cartesian entries on the axis as well as off the axis. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

structure Law where
  A : ℝ → ℝ → ℝ
  J : ℝ → ℝ → ℝ
  sa : ContDiff ℝ ∞ (fun z : ℝ × ℝ => A z.1 z.2)
  sj : ContDiff ℝ ∞ (fun z : ℝ × ℝ => J z.1 z.2)
  d : ∀ t u, HasDerivAt (A t) (J t u) u

namespace Law

variable (F : Law) (p : Pt) (i j : Fin 3)

def entry :=
  (F.A (p 0) (Cone.sq p)+Cone.sq p*F.J (p 0) (Cone.sq p))*(if i=j then 1 else 0)-
    p i.succ*p j.succ*F.J (p 0) (Cone.sq p)

def field : Tensor := fun p => Fin.cases (fun _ => 0) fun i => Fin.cases 0 (F.entry p i)

@[simp] lemma zero_row (j : Fin 4) : F.field p 0 j = 0 := rfl
@[simp] lemma zero_col (i : Fin 4) : F.field p i 0 = 0 := by cases i using Fin.cases <;> rfl
@[simp] lemma space : F.field p i.succ j.succ = F.entry p i j := rfl

theorem symmetry : Symmetric F.field := by
  intro p i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [entry,eq_comm,mul_comm]

lemma space_smooth : ContDiff ℝ ∞ (fun p : Pt => (p 0,Cone.sq p)) := by
  unfold Cone.sq
  fun_prop

theorem smooth : Smooth F.field := by
  intro i j
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i =>
    cases j using Fin.cases with
    | zero => exact contDiff_const
    | succ j =>
      have ha : ContDiff ℝ ∞ (fun p : Pt => F.A (p 0) (Cone.sq p)) := F.sa.comp space_smooth
      have hh : ContDiff ℝ ∞ (fun p : Pt => F.J (p 0) (Cone.sq p)) := F.sj.comp space_smooth
      have hq : ContDiff ℝ ∞ Cone.sq := by unfold Cone.sq; fun_prop
      exact ((ha.add (hq.mul hh)).mul contDiff_const).sub
        ((show ContDiff ℝ ∞ (fun p : Pt => p i.succ*p j.succ) by fun_prop).mul hh)

lemma J_d (t u : ℝ) : HasDerivAt (F.J t) (deriv (F.J t) u) u := by
  have hc : ContDiff ℝ ∞ (F.J t) :=
    F.sj.comp (show ContDiff ℝ ∞ (fun u : ℝ => (t,u)) by fun_prop)
  exact (hc.differentiable (by simp) _).hasDerivAt

lemma coordinate :
    HasDerivAt (fun x => Function.update p i.succ x j.succ)
      (if i=j then 1 else 0) (p i.succ) := by
  by_cases h : i = j
  · subst j
    simpa using hasDerivAt_id' (p i.succ)
  simpa [Function.update_of_ne,h,Ne.symm h] using hasDerivAt_const (p i.succ) (p j.succ)

lemma position :
    HasDerivAt (fun x => Cone.sq (Function.update p i.succ x)) (2*p i.succ) (p i.succ) := by
  have he (j : Fin 3) (_ : j ∈ Finset.univ) :
      HasDerivAt (fun x => (Function.update p i.succ x j.succ)^2)
        (2*p j.succ*(if i=j then 1 else 0)) (p i.succ) := by
    simpa [Pi.pow_apply] using! (coordinate p i j).pow 2
  refine (HasDerivAt.fun_sum he).congr_deriv ?_
  simp [mul_ite]

lemma entry_d :
    partialAt F.field p i.succ i.succ j.succ =
      ((2*F.J (p 0) (Cone.sq p)+Cone.sq p*deriv (F.J (p 0)) (Cone.sq p))*(2*p i.succ)*
         (if i=j then 1 else 0)-
        ((p j.succ+p i.succ*(if i=j then 1 else 0))*F.J (p 0) (Cone.sq p)+
          p i.succ*p j.succ*deriv (F.J (p 0)) (Cone.sq p)*(2*p i.succ))) := by
  have hq := position p i
  have hx : HasDerivAt (fun x => Function.update p i.succ x i.succ) 1 (p i.succ) :=
    by simpa using coordinate p i i
  have ha := (F.d (p 0) _).comp _ hq
  have hh := (F.J_d (p 0) _).comp _ hq
  have h := (((ha.add (hq.mul hh)).mul_const (if i=j then 1 else 0)).sub
    ((hx.mul (coordinate p i j)).mul hh)).deriv
  unfold partialAt
  simp only [space,entry,Function.update_of_ne (Fin.succ_ne_zero i).symm]
  refine h.trans ?_
  simp [Function.comp_apply,Pi.mul_apply]
  ring

theorem conserved : Conserved F.field := by
  intro p j
  cases j using Fin.cases with
  | zero => simp [partialAt]
  | succ j =>
    have hh : partialAt F.field p 0 0 j.succ = 0 := by simp [partialAt]
    simp only [hh,neg_zero,zero_add,entry_d]
    fin_cases j <;> simp [Fin.sum_univ_succ,Cone.sq] <;> ring

def loc (p : Pt) : Vel := fun i => p i.succ

lemma read_spatial (v : Vel) :
    reading F.field p (driver v) =
      F.A (p 0) (Cone.sq p)*a2 v + (Cone.sq p*a2 v-(velDot (loc p) v)^2)*F.J (p 0) (Cone.sq p) := by
  simp only [reading,Fin.sum_univ_succ,zero_row,zero_col,mul_zero,zero_mul,zero_add,
    driver_space,space,entry,a2,velDot,loc]
  norm_num
  ring

lemma bound_entry :
    |F.entry p i j| ≤ |F.A (p 0) (Cone.sq p)|+2*Cone.sq p*|F.J (p 0) (Cone.sq p)| := by
  have hq : 0 ≤ Cone.sq p := a2_pos (loc p)
  have he : |p i.succ*p j.succ| ≤ Cone.sq p := by
    rw [abs_le]
    have hi : (p i.succ)^2 ≤ Cone.sq p := coord_sq (loc p) i
    have hj : (p j.succ)^2 ≤ Cone.sq p := coord_sq (loc p) j
    constructor
    · nlinarith only [hi,hj,sq_nonneg (p i.succ+p j.succ)]
    nlinarith only [hi,hj,sq_nonneg (p i.succ-p j.succ)]
  unfold entry
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (p i.succ*p j.succ)]
  have he' := abs_add_le (F.A (p 0) (Cone.sq p)) (Cone.sq p*F.J (p 0) (Cone.sq p))
  rw [abs_mul,abs_of_nonneg hq] at he'
  have hg : |(if i = j then 1 else 0 : ℝ)| ≤ 1 := by split <;> norm_num
  linarith only [mul_le_of_le_one_right (abs_nonneg
    (F.A (p 0) (Cone.sq p)+Cone.sq p*F.J (p 0) (Cone.sq p))) hg,he',
    mul_le_mul_of_nonneg_right he (abs_nonneg (F.J (p 0) (Cone.sq p)))]

end Law

end Gravity.QEI.Shell

/-! Mapping normalized affine lines to the scalar estimates. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
open Law

def chart (b v : Vel) (t : ℝ) : Pt := Fin.cases t (b+t • v)
@[simp] lemma chart_time (b v : Vel) (t : ℝ) : chart b v t 0 = t := rfl
@[simp] lemma chart_space (b v : Vel) (t : ℝ) (i : Fin 3) :
    chart b v t i.succ = b i+t*v i := rfl

@[fun_prop] lemma chart_cont (b v : Vel) : Continuous (chart b v) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp only [chart_time,chart_space] <;> fun_prop

variable (b v : Vel)

lemma vel_cs : (velDot b v)^2 ≤ a2 b*a2 v := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b v

lemma chart_square (t : ℝ) :
    Cone.sq (chart b v t) = a2 b+2*t*velDot b v+t^2*a2 v := by
  simp only [Cone.sq,chart_space,velDot,a2,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma chart_dot (t : ℝ) : velDot (loc (chart b v t)) v = velDot b v+t*a2 v := by
  simp only [velDot,loc,chart_space,a2,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma proj_bound : (velDot b v)^2/a2 v ≤ a2 b := by
  rcases (a2_pos v).eq_or_lt with he|he
  · rw [← he,div_zero]
    exact a2_pos b
  exact (div_le_iff₀ he).mpr (vel_cs b v)

def data (hv : a2 v ≤ 1) : Ray :=
  ⟨1-a2 v,a2 b,a2 b-(velDot b v)^2/a2 v,velDot b v,sub_nonneg.mpr hv,
    sub_le_self _ (a2_pos _),sub_nonneg.mpr (proj_bound _ _),
    sub_le_self _ (div_nonneg (sq_nonneg _) (a2_pos _)),by rw [sub_sub_cancel]; exact vel_cs b v⟩

lemma projection (hv : a2 v ≤ 1) (t : ℝ) :
    Cone.sq (chart b v t)*a2 v-(velDot (loc (chart b v t)) v)^2 = a2 v*(data b v hv).h := by
  rw [chart_square,chart_dot,data]
  dsimp only
  rcases (a2_pos v).eq_or_lt with he|he
  · have hh := vel_cs b v
    rw [← he] at *
    have hx : velDot b v = 0 := by nlinarith
    simp [hx]
  field_simp
  ring

lemma projected_le (hv : a2 v ≤ 1) (t : ℝ) (hm : 0 < a2 v) :
    (data b v hv).h ≤ Cone.sq (chart b v t) := by
  refine le_of_mul_le_mul_left ?_ hm
  rw [← projection,mul_comm (a2 v)]
  exact sub_le_self _ (sq_nonneg _)

lemma reading_chart (F : Law) (hv : a2 v ≤ 1) (t : ℝ) :
    reading F.field (chart b v t) (driver v) = a2 v*
      (F.A t (Cone.sq (chart b v t))+(data b v hv).h*F.J t (Cone.sq (chart b v t))) := by
  rw [read_spatial,chart_time,projection b v hv]
  ring

lemma normalized (hv : a2 v ≤ 1) (x : ℝ) :
    1-Cone.sq (chart b v (exp x))/(exp x)^2 = (data b v hv).dist x := by
  rw [chart_square]
  simp only [Ray.dist,Ray.Z,Ray.B,data,Real.exp_neg]
  field_simp
  ring

end Gravity.QEI.Shell

/-! A smooth global clock for the field, agreeing with log t on the
entire active half-line. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

def clip (t : ℝ) := 1+θ (t-1)*(t-1)

lemma clip_zero (ht : t ≤ 1) : clip t = 1 := by
  rw [clip,θ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]
  ring

lemma clip_pos (t : ℝ) : 0 < clip t := by
  rcases le_or_gt t 1 with ht|ht
  · rw [clip_zero ht]
    exact zero_lt_one
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr ht.le))

lemma clip_le (ht : 1 ≤ x) (h : t ≤ x) : clip t ≤ x := by
  rcases le_or_gt t 1 with he|he
  · exact (clip_zero he).trans_le ht
  exact (add_le_add_right
    (mul_le_of_le_one_left (sub_nonneg.mpr he.le) (Real.smoothTransition.le_one _)) 1).trans
      (by linarith only [h])

lemma clip_eq (ht : 2 ≤ t) : clip t = t := by
  rw [clip,θ,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1)]
  ring

@[fun_prop] lemma clip_smooth : ContDiff ℝ ∞ clip := by
  have he : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  unfold clip
  fun_prop

namespace Clock
variable (K : Clock)

def amp (t : ℝ) := K.gate (log (clip t))*K.l (log (clip t))/clip t
def rad (t u : ℝ) := K.y (log (clip t))*(1-u/(clip t)^2)
def slopeR (t : ℝ) := -K.y (log (clip t))/(clip t)^2
def tailA (t u : ℝ) := K.amp t*pulse (K.rad t u)
def tailJ (t u : ℝ) := K.amp t*(slopeP (K.rad t u)*K.slopeR t)

lemma tail_d (t u : ℝ) : HasDerivAt (K.tailA t) (K.tailJ t u) u := by
  have hd : HasDerivAt (K.rad t) (K.slopeR t) u := by
    refine ((((hasDerivAt_id' u).div_const ((clip t)^2)).const_sub 1).const_mul
      (K.y (log (clip t)))).congr_deriv ?_
    unfold slopeR
    ring
  exact ((pulse_d _).comp _ hd).const_mul _

lemma clip_log : ContDiff ℝ ∞ (fun t => log (clip t)) :=
  clip_smooth.log (fun t => (clip_pos t).ne')

@[fun_prop] lemma amp_smooth : ContDiff ℝ ∞ K.amp :=
  ((K.gate_smooth.comp clip_log).mul (K.smooth.comp clip_log)).div clip_smooth
    (fun t => (clip_pos t).ne')

@[fun_prop] lemma slopeR_smooth : ContDiff ℝ ∞ K.slopeR :=
  (K.y_smooth.comp clip_log).neg.div (clip_smooth.pow 2)
    (fun t => pow_ne_zero _ (clip_pos t).ne')

lemma rad_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => K.rad p.1 p.2) :=
  ((K.y_smooth.comp clip_log).comp contDiff_fst).mul
    (contDiff_const.sub (contDiff_snd.div ((clip_smooth.comp contDiff_fst).pow 2)
      (fun p => pow_ne_zero _ (clip_pos p.1).ne')))

def tail : Law :=
  ⟨K.tailA,K.tailJ,(K.amp_smooth.comp contDiff_fst).mul (pulse_smooth.comp K.rad_smooth),
    (K.amp_smooth.comp contDiff_fst).mul
      ((slopeP_smooth.comp K.rad_smooth).mul (K.slopeR_smooth.comp contDiff_fst)),K.tail_d⟩

lemma exp_start : 2 ≤ exp K.X := by linarith only [K.large,Real.add_one_le_exp K.X]

lemma off (ht : t ≤ exp K.X) : K.amp t = 0 := by
  have he : log (clip t) ≤ K.X := (Real.log_le_iff_le_exp (clip_pos t)).mpr
    (clip_le (by linarith only [K.exp_start]) ht)
  rw [amp,K.gate_zero he,zero_mul,zero_div]

lemma off_field (p : Pt) (ht : p 0 ≤ exp K.X) (i j : Fin 4) : K.tail.field p i j = 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Law.entry,tail,tailA,tailJ,K.off ht]

lemma outside (p : Pt) (ht : exp K.X ≤ p 0) (hu : (p 0)^2 ≤ Cone.sq p) (i j : Fin 4) :
    K.tail.field p i j = 0 := by
  have h := K.exp_start.trans ht
  have hh : K.rad (p 0) (Cone.sq p) ≤ 1 := by
    rw [rad,clip_eq h]
    refine (mul_nonpos_of_nonneg_of_nonpos (K.y_pos _).le ?_).trans zero_le_one
    exact sub_nonpos.mpr ((one_le_div (by nlinarith : 0 < (p 0)^2)).mpr hu)
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Law.entry,tail,tailA,tailJ,pulse_zero hh,slopeP_zero hh]

end Clock

end Gravity.QEI.Shell

/-! A common componentwise dominator after logarithmic substitution.
It works on causal lines including zero spatial velocity. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

def budget (K : Clock) (x s : ℝ) :=
  K.gate x*K.l x*(pulse s+2*K.y x*|slopeP s|)

lemma gate_width (K : Clock) (hx : K.X ≤ x) (s : ℝ) :
    0 ≤ budget K x s ∧ budget K x s ≤ 1 := by
  have hh := K.lp hx
  have he := K.y_pos x
  have ha := K.gate_pos x
  have hp := pulse_pos s
  unfold budget
  constructor
  · positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hh (K.gate_le x))
    (by positivity : 0 ≤ pulse s+2*K.y x*|slopeP s|)).trans ?_
  have hi := mul_le_mul (K.ly hx) (K.slope s) (abs_nonneg _) (one_div_nonneg.mpr K.start.le)
  rw [show (1/K.X)*(K.X/64) = 1/64 by have := K.start; field_simp] at hi
  linarith only [hi,mul_le_of_le_one_right hh (pulse_le s),K.tiny hx]

lemma cap_budget (K : Clock) (hx : K.X ≤ x) (hs : 2 ≤ s)
    (hd : 0 < d) (hu : d*K.y x/2 ≤ s) :
    budget K x s ≤ (2/d+8/d^2)*K.take x := by
  rcases (K.lp hx).eq_or_lt with he|hl
  · simp [budget,Clock.take,← he]
  have hy := K.y_pos x
  have hp : 0 < s := by linarith
  rw [budget,pulse_late hs,slopeP_late hs,abs_div,abs_neg,abs_one,abs_of_nonneg (sq_nonneg s)]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hl.le (K.gate_le x))
    (by positivity : 0 ≤ 1/s+2*K.y x*(1/s^2))).trans ?_
  rw [mul_add,add_mul,Clock.take]
  refine add_le_add ?_ ?_
  · field_simp
    linarith only [hu]
  have hs' := pow_le_pow_left₀ (by positivity) hu 2
  field_simp
  linarith only [hs']

namespace Ray
variable (R : Ray) (K : Clock)

lemma budget_int (L : ℝ) : IntegrableOn (fun x => budget K x (R.sig K x)) (Ioi L) := by
  have hc : Continuous (fun x => budget K x (R.sig K x)) := by unfold budget; fun_prop
  rcases R.gp.eq_or_lt with hg|hg
  · refine K.tame hc 0 ?_ L
    filter_upwards [R.bound_light K hg.symm] with x hx
    simp [budget,pulse_zero hx,slopeP_zero hx]
  refine K.tame hc (2/R.gap+8/R.gap^2) ?_ L
  filter_upwards [R.bound_time K hg] with x hx
  rw [abs_of_nonneg (gate_width K hx.1 _).1]
  exact cap_budget K hx.1 hx.2.1 hg hx.2.2

end Ray

namespace Clock

variable (K : Clock)

lemma wall (hx : K.X ≤ x) : clip (exp x) = exp x :=
  clip_eq (K.exp_start.trans (Real.exp_le_exp.mpr hx))

lemma wall_amp (hx : K.X ≤ x) : K.amp (exp x) = K.gate x*K.l x/exp x := by
  rw [amp,K.wall hx,Real.log_exp]

lemma wall_rad (hx : K.X ≤ x) (u : ℝ) : K.rad (exp x) u = K.y x*(1-u/(exp x)^2) := by
  rw [rad,K.wall hx,Real.log_exp]

lemma wall_slope (hx : K.X ≤ x) : K.slopeR (exp x) = -K.y x/(exp x)^2 := by
  rw [slopeR,K.wall hx,Real.log_exp]

lemma entry_scaled (p : Pt) (hx : K.X ≤ x) (ht : p 0 = exp x)
    (hu : Cone.sq p ≤ (exp x)^2) :
    exp x * (|K.tail.A (p 0) (Cone.sq p)|+2*Cone.sq p*|K.tail.J (p 0) (Cone.sq p)|)
      ≤ budget K x (K.rad (exp x) (Cone.sq p)) := by
  have he := Real.exp_pos x
  have hl := K.lp hx
  have hy := K.y_pos x
  have ha := K.gate_pos x
  rw [ht]
  simp only [tail,tailA,tailJ,K.wall_amp hx,K.wall_slope hx]
  let q := K.rad (exp x) (Cone.sq p)
  have hh : 0 ≤ K.gate x*K.l x/exp x := by positivity
  rw [abs_mul,abs_mul (K.gate x*K.l x/exp x),abs_mul,abs_div (-K.y x),
    abs_of_nonneg hh,abs_of_nonneg (pulse_pos _),abs_neg,abs_of_pos hy,
    abs_of_nonneg (sq_nonneg (exp x))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ K.gate x*K.l x/exp x*(|slopeP q| * (K.y x/(exp x)^2))))) he.le).trans_eq ?_
  unfold budget
  dsimp only [q]
  field_simp

lemma field_scaled (p : Pt) (hx : K.X ≤ x) (ht : p 0 = exp x) (i j : Fin 4) :
    |exp x*K.tail.field p i j| ≤ budget K x (K.rad (exp x) (Cone.sq p)) := by
  have hh := (gate_width K hx (K.rad (exp x) (Cone.sq p))).1
  rcases le_or_gt ((p 0)^2) (Cone.sq p) with he|he
  · rw [K.outside p (by rw [ht]; exact Real.exp_le_exp.mpr hx) he,mul_zero,abs_zero]
    exact hh
  rw [ht] at he
  cases i using Fin.cases with
  | zero => simpa using hh
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa using hh
    | succ j =>
      rw [Law.space,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (K.tail.bound_entry p i j)
        (Real.exp_pos x).le).trans (K.entry_scaled p hx ht he.le)

lemma tail_bounded (p : Pt) (i j : Fin 4) : |K.tail.field p i j| ≤ 1 := by
  rcases le_or_gt (p 0) (exp K.X) with h|h
  · simp [K.off_field _ h]
  have hp := (Real.exp_pos _).trans h
  have ht := (Real.lt_log_iff_exp_lt hp).mpr h
  have he := (K.field_scaled p ht.le (Real.exp_log hp).symm i j).trans (gate_width K ht.le _).2
  rw [Real.exp_log hp,abs_mul,abs_of_pos hp] at he
  exact (le_mul_of_one_le_left (abs_nonneg _)
    (by linarith only [h,K.exp_start] : 1 ≤ p 0)).trans he

end Clock

end Gravity.QEI.Shell
