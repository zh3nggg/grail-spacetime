import Gpt.GrailQGradedWeight

/-! Any compactly supported clock test has zero total against a
conserved fixed-width field at the sublinear annular threshold.
Only a first primitive with a cutoff at a separate scale is needed. -/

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

def guard (x : ℝ) := 1-θ (x-1)
def strip (R x : ℝ) := guard (x^2/(4*R)^2)
def first (F : ℝ → ℝ) (x : ℝ) := ∫ t : ℝ in 0..x, F t
def hook (F : ℝ → ℝ) (R x : ℝ) := first F x * strip R x

lemma guard_low (hx : x ≤ 1) : guard x = 1 := by
  have hh : θ (x-1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [guard,hh,sub_zero]

lemma guard_high (hx : 2 ≤ x) : guard x = 0 := by
  have hh : θ (x-1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [guard,hh,sub_self]

lemma guard_nonneg (x : ℝ) : 0 ≤ guard x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma guard_reg : ContDiff ℝ 1 guard :=
  contDiff_const.sub (θ_one.comp (contDiff_id.sub contDiff_const))

lemma guard_jet (x : ℝ) : HasDerivAt guard (-bulb x) x := by
  have hh := ((θ_diff _).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const 1)).const_sub 1
  refine hh.congr_deriv ?_
  simp only [bulb,Flux.slope,mul_one]

lemma guard_lip : ∃ C : ℝ, 0 < C ∧ ∀ x y, |guard x-guard y| ≤ C*|x-y| := by
  obtain ⟨C,hC,hb⟩ := slope_cap
  have hd (x : ℝ) : |deriv guard x| ≤ C := by
    rw [(guard_jet x).deriv,abs_neg,bulb,abs_of_nonneg (slope_pos _)]
    exact hb _
  have he (x y : ℝ) (hx : y < x) : |guard x-guard y| ≤ C*|x-y| := by
    obtain ⟨u,_,hu⟩ := exists_deriv_eq_slope guard hx guard_reg.continuous.continuousOn
      (guard_reg.differentiable one_ne_zero).differentiableOn
    rw [← (eq_div_iff (sub_ne_zero.mpr hx.ne')).mp hu,abs_mul]
    exact mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _)
  refine ⟨C,zero_lt_one.trans_le hC,fun x y => ?_⟩
  rcases lt_trichotomy y x with h|rfl|h
  · exact he _ _ h
  · simp
  rw [abs_sub_comm,abs_sub_comm x y]
  exact he _ _ h

lemma strip_reg (R : ℝ) : ContDiff ℝ 1 (strip R) :=
  guard_reg.comp ((contDiff_id.pow _).div_const _)

lemma strip_compact (hr : 0 < R) : HasCompactSupport (strip R) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(8*R)) (b := 8*R))
  intro x hx
  apply abs_le.mp
  by_contra! h
  apply hx
  apply guard_high
  rw [le_div_iff₀ (by positivity : 0 < (4*R)^2)]
  nlinarith [sq_abs x]

lemma strip_d (R x : ℝ) : HasDerivAt (strip R)
    (-(bulb (x^2/(4*R)^2))*(2*x/(4*R)^2)) x := by
  have hh := (guard_jet _).comp x (((hasDerivAt_id' x).pow 2).div_const ((4*R)^2))
  refine hh.congr_deriv ?_
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]

lemma first_d (hf : Continuous F) (x : ℝ) : HasDerivAt (first F) (F x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma first_reg (hf : Continuous F) : ContDiff ℝ 1 (first F) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (first_d hf x).differentiableAt,by
    rw [show deriv (first F) = F from funext fun x => (first_d hf x).deriv]
    exact hf⟩

lemma first_le (hi : Integrable F) (x : ℝ) : |first F x| ≤ ∫ t, ‖F t‖ := by
  rw [←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral hi.norm (Eventually.of_forall (fun t => norm_nonneg _)))

lemma hook_reg (hf : Continuous F) (R : ℝ) : ContDiff ℝ 1 (hook F R) :=
  (first_reg hf).mul (strip_reg R)

lemma hook_compact (F : ℝ → ℝ) (hr : 0 < R) : HasCompactSupport (hook F R) :=
  (strip_compact hr).mul_left

lemma hook_d (hf : Continuous F) (hR : 0 < R)
    (hs : ∀ t, F t ≠ 0 → |t| ≤ 4*R) (x : ℝ) :
    F x - deriv (hook F R) x =
      first F x * (bulb (x^2/(4*R)^2)*(2*x/(4*R)^2)) := by
  have hh := ((first_d hf x).mul (strip_d R x)).deriv
  have he : F x * strip R x = F x := by
    by_cases hz : F x = 0
    · simp [hz]
    rw [strip,guard_low,mul_one]
    rw [div_le_one (by positivity : 0 < (4*R)^2), ←sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (hs x hz) _
  change deriv (hook F R) x = _ at hh
  rw [hh,he]
  ring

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

def tally (S : Tensor) (v : Vel) (g : Vel → ℝ → ℝ) (b : Vel) :=
  ∫ t : ℝ, g b t * line S v b t

lemma compare_total (hw : Width S L) (h : C1 S) (hv : a2 v < 1)
    {f g : Vel → ℝ → ℝ} (hf : ∀ b, Continuous (f b)) (hg : ∀ b, Continuous (g b))
    (hi : Integrable (tally S v f)) (hj : Integrable (tally S v g))
    (hz : (∫ b, tally S v g b) = 0) (hB : 0 ≤ B)
    (hu : ∀ b t, S (chart b v t) ≠ 0 → f b t - g b t ≠ 0 →
       t ∈ zone A R ∧ |f b t - g b t| ≤ B) :
    |∫ b, tally S v f b| ≤ B*window S A R := by
  have he (b : Vel) : ‖tally S v f b - tally S v g b‖ ≤ B * ledger S v A R b := by
    have hh {F : ℝ → ℝ} (hf : Continuous F) :
        Integrable (fun t => F t * line S v b t) :=
      (hf.mul (read_continuous h v b)).integrable_of_hasCompactSupport
        (read_compact (hw.stable hv) b).mul_left
    rw [tally,tally,←integral_sub (hh (hf b)) (hh (hg b)),ledger,←integral_const_mul]
    apply norm_integral_le_of_norm_le ((account_time h v b A R).const_mul _)
    refine Eventually.of_forall fun t => ?_
    have hq : 0 ≤ account S v A R (t,b) :=
      indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) _
    rw [Real.norm_eq_abs,←sub_mul,abs_mul]
    by_cases hn : S (chart b v t) = 0
    · have h₀ : line S v b t = 0 := by
        change reading S (chart b v t) (driver v) = 0
        simp [reading,hn]
      rw [h₀,abs_zero,mul_zero]
      positivity
    by_cases he : f b t-g b t = 0
    · rw [he,abs_zero,zero_mul]
      positivity
    obtain ⟨ht,hg⟩ := hu b t hn he
    rw [account,indicator_of_mem
      (show (t,b) ∈ zone A R ×ˢ (univ : Set Vel) from ⟨ht,mem_univ _⟩)]
    exact mul_le_mul hg (read_bound S hv b t) (abs_nonneg _) hB
  have hb := norm_integral_le_of_norm_le
    ((ledger_int h hw.outer zero_le_one v A R).const_mul B)
    (Eventually.of_forall he)
  rw [integral_sub hi hj,hz,sub_zero,integral_const_mul,
    ledger_total h hw.outer zero_le_one,Real.norm_eq_abs] at hb
  exact hb

lemma freight_int (hw : Width S L) (h : C1 S) (hv : a2 v < 1) (a : Vel)
    (hf : Continuous F) (hk : HasCompactSupport F) : Integrable (freight S v a F) := by
  let f := fun z => F (time v a z) * reading S (flat z) (driver v)
  have hg : Continuous f := by
    apply (hf.comp (time_reg v a).continuous).mul
    unfold reading
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (reg h i j).continuous).mul continuous_const
  have hd : HasCompactSupport f := by
    apply hw.support hv a hk
    intro z hz
    exact ⟨fun hn => hz (by simp [f,hn]),fun hn => hz (by simp [f,reading,hn])⟩
  let μ : Measure Chart := (volume : Measure ℝ).prod (volume : Measure Vel)
  have hj : Integrable (fun z => f (shear v z)) μ :=
    (hg.comp (shear_cont v)).integrable_of_hasCompactSupport (shear_support hd v)
  have hq : freight S v a F = fun b => ∫ t, f (shear v (t,b)) := by
    funext b
    simp only [freight,f,time_shear,line]
  rw [hq]
  exact hj.integral_prod_right

lemma gate_price (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hv : a2 v < 1) (a : Vel) (hf : Continuous F) (hk : HasCompactSupport F) :
    ∃ B, 0 < B ∧ ∀ᶠ R in atTop, |∫ b, freight S v a F b| ≤ B/R * window S (stretchA v) R := by
  obtain ⟨M,hM,hm⟩ := slope_cap
  obtain ⟨T,hT⟩ := (show IsCompact (tsupport F) from hk).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  let N := (∫ t, ‖F t‖)+1
  have hn : 0 < N := by
    unfold N
    exact add_pos_of_nonneg_of_pos (integral_nonneg (fun _ => norm_nonneg _)) zero_lt_one
  have hm' := zero_lt_one.trans_le hM
  refine ⟨N*M,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (width a L),
    eventually_ge_atTop T] with R hr ha ht
  have hs (t : ℝ) (hz : F t ≠ 0) : |t| ≤ 4*R := by
    have hh : ‖t‖ ≤ T := hT t (subset_tsupport _ hz)
    rw [Real.norm_eq_abs] at hh
    linarith
  obtain ⟨hg,he⟩ := hw.cancellation h hc hv a (hook_reg hf R) (hook_compact F hr)
  refine compare_total (f:=fun b t => F (clock v a b t))
    (g:=fun b t => deriv (hook F R) (clock v a b t)) hw h hv
    (fun b => hf.comp (by unfold clock; fun_prop))
    (fun b => ((hook_reg hf R).continuous_deriv le_rfl).comp (by unfold clock; fun_prop))
    (freight_int hw h hv a hf hk) hg he (by positivity) ?_
  intro b t ht' hx
  let y := clock v a b t
  change F y-deriv (hook F R) y ≠ 0 at hx
  rw [hook_d hf hr hs] at hx ⊢
  have hy : y^2/(4*R)^2 ∈ Icc (1:ℝ) 2 := lamp.site _
    (fun hz => hx (by simp [hz]))
  refine ⟨hw.annulus hv ht' hr ha (.inl hy),?_⟩
  have hc' : |y| ≤ 8*R := by
    have hh := (div_le_iff₀ (by positivity : 0 < (4*R)^2)).mp hy.2
    exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (by positivity)
  have he' : |2*y/(4*R)^2| ≤ 1/R := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (4*R)^2),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    field_simp
    linarith
  have h₁ : |first F y| ≤ N := (first_le (hf.integrable_of_hasCompactSupport hk) _).trans
    (le_add_of_nonneg_right zero_le_one)
  have h₂ : |bulb (y^2/(4*R)^2)| ≤ M := by
    rw [bulb,abs_of_nonneg (slope_pos _)]
    exact hm _
  rw [abs_mul,abs_mul,←mul_assoc,show N*M/R=N*M*(1/R) by ring]
  exact mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) hn.le) he'
    (abs_nonneg _) (by positivity)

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

lemma Tiny.squeeze (hw : Tiny S (-1)) (hA : 1 < A) {P B : ℝ} (hB : 0 < B)
    (hh : ∀ᶠ R in atTop, P ≤ B/R*window S A R) : P ≤ 0 := by
  by_contra! hp
  obtain ⟨R,hR,hr⟩ := ((hw A hA (P/B) (by positivity)).and_eventually
    (hh.and (eventually_gt_atTop (0:ℝ)))).exists
  rw [Real.rpow_neg_one,lt_div_iff₀' hB,←mul_assoc,←div_eq_mul_inv] at hR
  exact (not_lt.mpr hr.1) hR

theorem charges_zero (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hh : Tiny S (-1)) (hv : a2 v < 1) (a : Vel)
    (hf : Continuous F) (hk : HasCompactSupport F) : (∫ b, freight S v a F b) = 0 := by
  obtain ⟨B,hB,hb⟩ := gate_price hw h hc hv a hf hk
  exact abs_nonpos_iff.mp (hh.squeeze (factor hv) hB hb)

end Gravity.QEI.Graded
