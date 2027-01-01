import Gpt.GrailQGradedGate

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)
open Gravity.QEI.Band

lemma guards_agree (hw : Width S L) (hv : a2 v < 1)
    (hn : S (chart b v t) ≠ 0) (hr : 0 < R) (ha : width a L ≤ R)
    (ht : t ∉ zone (stretchA v) R) :
    guard (clock v a b t^2/(4*R)^2) = guard (markAt v a b (4*R)) := by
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
    rw [guard_low hs,guard_low hy]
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
  rw [guard_high hs,guard_high hy]


def weigh (S : Tensor) (v : Vel) (R : ℝ) (b : Vel) :=
  guard (markAt v 0 b (4*R)) * amount S v b

lemma amount_cont (h : C1 S) (hv : v ∈ Stable S) : Continuous (amount S v) := by
  have he : amount S v = rayMoment S 0 v := by
    funext b
    simpa only [amount,pow_zero,one_mul] using read_power h hv 0 b
  rw [he]
  exact (rayMoment_smooth h hv _).continuous

lemma weigh_cont (h : C1 S) (hv : v ∈ Stable S) (R : ℝ) :
    Continuous (weigh S v R) := by
  have h₁ : Continuous (fun b => markAt v 0 b (4*R)) :=
    ((oval_smooth v).continuous.comp (continuous_id'.sub continuous_const)).div_const _
  exact (guard_reg.continuous.comp h₁).mul (amount_cont h hv)

lemma weigh_int (h : C1 S) (hv : v ∈ Stable S) (hr : 0 < R) :
    Integrable (weigh S v R) := by
  apply (weigh_cont h hv R).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Vel) (4*R*span v)) ?_
  intro b hb
  have hh : 0 < 4*R := by positivity
  have hu : oval v ((4*R)⁻¹ • (b-0)) ≤ 2 := by
    rw [oval_scale,inv_pow,←div_eq_inv_mul]
    by_contra! h'
    exact hb (by rw [weigh,guard_high (show 2 ≤ markAt v 0 b (4*R) from h'.le),zero_mul])
  have he := oval_bound hv.1 hu
  rw [norm3_mul,abs_inv,abs_of_pos hh,inv_mul_le_iff₀ hh] at he
  rw [mem_closedBall,dist_eq_norm]
  exact (norm3_sup _).trans he

lemma weigh_mono (hv : a2 v < 1) (ha : nonnegative S v) (hr : 0 < r)
    (hR : r ≤ R) : weigh S v r ≤ weigh S v R := by
  intro b
  have hh : 0 ≤ oval v (b-0) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hv.le) (a2_pos _)) (sq_nonneg _)
  have he : markAt v 0 b (4*R) ≤ markAt v 0 b (4*r) :=
    div_le_div_of_nonneg_left hh (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub le_rfl (Real.smoothTransition.monotone (sub_le_sub he le_rfl))) (ha b)

lemma weigh_eq (S : Tensor) (v : Vel) (R : ℝ) :
    tally S v (fun b _ => guard (markAt v 0 b (4*R))) = weigh S v R := by
  ext b
  simp [weigh,tally,amount,integral_const_mul]

lemma weigh_price (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hh : Tiny S (-1)) (hv : a2 v < 1) :
    ∃ B, 0 < B ∧ ∀ᶠ R in atTop, |∫ b, weigh S v R b| ≤ B/R*window S (stretchA v) R := by
  obtain ⟨M,hM,hm⟩ := guard_lip
  have ht := width_nonneg hw 0
  have hf := factor_pos hv
  let B := M * (width 0 L * stretchB v)+1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (width 0 L)] with R hr ha
  have hg := (strip_reg R).continuous
  have hk := strip_compact hr
  rw [←weigh_eq]
  refine compare_total (g:=fun b t => strip R (clock v 0 b t)) hw h hv (fun _ => continuous_const)
    (fun b => hg.comp (by unfold clock; fun_prop))
    (by rw [weigh_eq]; exact weigh_int h (hw.stable hv) hr)
    (freight_int hw h hv 0 hg hk) (charges_zero hw h hc hh hv 0 hg hk) (by positivity) ?_
  intro b t hn hx
  have hu : t ∈ zone (stretchA v) R := by
    by_contra hu
    exact hx (sub_eq_zero.mpr (guards_agree hw hv hn hr ha hu).symm)
  refine ⟨hu, ?_⟩
  rw [abs_sub_comm]
  unfold strip B
  apply (hm _ _).trans
  apply (mul_le_mul_of_nonneg_left (hw.distance_bound hv hn hr ha hu).2 hM.le).trans
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le

end Gravity.QEI.Graded

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)
open Gravity.QEI.Band

theorem one_speed (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hh : Tiny S (-1)) (hv : a2 v < 1) (ha : nonnegative S v) (b : Vel) :
    amount S v b = 0 := by
  obtain ⟨B,hB,hb⟩ := weigh_price hw h hc hh hv
  let r := |oval v (b-0)|+1
  have hr : 0 < r := by unfold r; positivity
  have he : markAt v 0 b (4*r) ≤ 1 := by
    rw [markAt,div_le_one (by positivity)]
    unfold r
    nlinarith [le_abs_self (oval v (b-0))]
  have hs := hw.stable hv
  have hi := weigh_int h hs hr
  have hz : (∫ z, weigh S v r z) ≤ 0 := by
    refine hh.squeeze (factor hv) hB ?_
    filter_upwards [hb,eventually_ge_atTop r] with R hu ht
    exact (integral_mono hi (weigh_int h hs (hr.trans_le ht))
      (weigh_mono hv ha hr ht)).trans ((le_abs_self _).trans hu)
  have hn : 0 ≤ weigh S v r :=
    fun z => mul_nonneg (guard_nonneg _) (ha z)
  have hg := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hn hi).mp (hz.antisymm (integral_nonneg hn)))
    (weigh_cont h hs _) continuous_const
  have hx : weigh S v r b = 0 := congrFun hg b
  rw [weigh,guard_low he,one_mul] at hx
  exact hx

lemma Tiny.sublinear (hh : Tiny S (-1)) : Below S 2 := by
  intro A hA ε hε T
  obtain ⟨R,hR,ht⟩ := ((hh A hA ε hε).and_eventually
    ((eventually_ge_atTop T).and (eventually_gt_atTop (0:ℝ)))).exists
  have hr := ht.2
  rw [Real.rpow_neg_one,inv_mul_lt_iff₀ hr] at hR
  refine ⟨R,ht.1,?_⟩
  nlinarith only [mul_lt_mul_of_pos_left hR (sq_pos_of_pos hr)]

lemma Tiny.brief (hh : Tiny S (-1)) : Brief S 3 := by
  intro A hA ε hε T
  obtain ⟨R,hR,ht⟩ := hh.sublinear A hA ε hε (max T 1)
  obtain ⟨hu,hv⟩ := max_le_iff.mp hR
  refine ⟨R,hu,?_⟩
  nlinarith only [mul_lt_mul_of_pos_right ht (zero_lt_one.trans_le hv)]

theorem width_endpoint (hw : Width S L) (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (hh : Tiny S (-1)) (hn : n ≤ 6) (hv : v ∈ Patch S) (b : Vel) : M S n v b = 0 := by
  have he (u : Vel) (hp : u ∈ Patch S) (b : Vel) : amount S u b = 0 :=
    one_speed hw h hc hh hp.1.1 (interior_subset hp.2) b
  have hz (i : ℕ) (hi : i ≤ 2) : ZeroRay S i := by
    intro w hu a
    rw [← read_power h hu.1]
    exact finite_order h hs hc hw.outer zero_le_one hw.positive (patch_open _)
      inter_subset_left he hh.sublinear hi hu a
  rw [M,read_power h hv.1]
  exact hw.extend h hs hc hh.brief hz n (by omega) v hv b

end Gravity.QEI.Graded
