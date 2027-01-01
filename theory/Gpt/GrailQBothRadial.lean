import Gpt.GrailQBothOrder
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! A balanced velocity shell. A fixed three-dimensional translation
followed by time inversion gives a weighted scalar integral on a
velocity line. Its rank-two weights have zero mean inside the shell. -/

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {H : ℝ → ℝ} {a₀ a₁ a₂ e h r₀ : ℝ}
variable {F G : Vel → ℝ}

lemma square_change {g : ℝ → ℝ} (ha : 0 < A) (hz : ∀ x ≤ e, g x = 0)
    (hi : (∫ x, g x) = 0) : (∫ x : ℝ, |x| * g (e+A*x^2)) = 0 := by
  let f := fun x : ℝ => e+A*x^2
  have hd (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (2*A*x) (Ioi 0) x := by
    refine (HasDerivAt.hasDerivWithinAt ?_)
    have hh : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
    rw [show 2*A*x=A*(2*x) by ring]
    exact (hh.const_mul _).const_add _
  have ht : StrictMonoOn f (Ioi 0) := by
    intro x hx y _ hxy
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hxy (le_of_lt (show 0<x from hx)) (by norm_num)) ha) _
  have he : f '' Ioi (0:ℝ) = Ioi e := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact lt_add_of_pos_right _ (mul_pos ha (sq_pos_of_pos (show 0<x from hx)))
    intro hy
    have hu := div_pos (sub_pos.mpr (show e<y from hy)) ha
    refine ⟨sqrt ((y-e)/A),Real.sqrt_pos.mpr hu,?_⟩
    rw [show f _ = e+A*(sqrt ((y-e)/A))^2 from rfl,Real.sq_sqrt hu.le,
      mul_div_cancel₀ _ ha.ne',add_sub_cancel]
  have hi' := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd ht.injOn g
  rw [he,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    hz x (le_of_not_gt hx)),hi] at hi'
  have hv : 2*A * (∫ x in Ioi (0:ℝ), x * g (e+A*x^2)) = 0 := by
    rw [←integral_const_mul]
    refine Eq.trans ?_ hi'.symm
    refine setIntegral_congr_fun (measurableSet_Ioi (a := (0:ℝ))) ?_
    intro x hx
    have hx' : 0 < x := hx
    dsimp only [f]
    rw [smul_eq_mul,abs_of_pos (by positivity : 0 < 2*A*x)]
    ring
  have hu := (mul_eq_zero.mp hv).resolve_left (by positivity)
  have he' := integral_comp_abs (f := fun x : ℝ => x * g (e+A*x^2))
  simpa only [sq_abs,hu,mul_zero] using he'

/-- The two one-dimensional moments are enough for every quadratic
component of the covector product. -/
structure Balance (H : ℝ → ℝ) (r₀ : ℝ) : Prop where
  cont : Continuous H
  compact : HasCompactSupport H
  inner : ∀ x ≤ r₀, H x = 0
  flat : (∫ x, H x) = 0
  first : (∫ x, x * H x) = 0

lemma Balance.weight (hb : Balance H r₀) (ha : 0 < A) (he : e ≤ r₀) (p q : ℝ) :
    (∫ x : ℝ, |x| * ((p+q*x^2) * H (e+A*x^2))) = 0 := by
  let g := fun t => (p-q*e/A)*H t+(q/A)*(t*H t)
  have ih := hb.cont.integrable_of_hasCompactSupport (μ := volume) hb.compact
  have ik : Integrable (fun t => t * H t) :=
    (continuous_id.mul hb.cont).integrable_of_hasCompactSupport hb.compact.mul_left
  have hz : (∫ x, g x) = 0 := by
    unfold g
    rw [integral_add (ih.const_mul _) (ik.const_mul _),integral_const_mul,
      integral_const_mul,hb.flat,hb.first,mul_zero,mul_zero,add_zero]
  have he' (x : ℝ) : (p+q*x^2) * H (e+A*x^2) = g (e+A*x^2) := by
    unfold g
    field_simp
    ring
  simp_rw [he']
  exact square_change ha (fun _ hx => by simp [g,hb.inner _ (hx.trans he)]) hz

end Gravity.QEI.Both

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {H : ℝ → ℝ} {a₀ a₁ a₂ e h r₀ : ℝ}
variable {F G : Vel → ℝ}

lemma Balance.centered (hb : Balance H r₀) (ha : 0 < A) (he : e + A*h^2 ≤ r₀)
    (a₀ a₁ a₂ : ℝ) :
    (∫ x : ℝ, |x-h| * ((a₀+a₁*(x-h)+a₂*(x-h)^2) * H (e+A*x^2))) = 0 := by
  let f := fun x : ℝ => |x-h| * ((a₀+a₁*(x-h)+a₂*(x-h)^2) * H (e+A*x^2))
  have hk : HasCompactSupport f := by
    obtain ⟨B,hB⟩ := hb.compact.isCompact.isBounded.subset_closedBall (0:ℝ)
    let D := sqrt ((B-e)/A)
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -D) (b := D))
    intro x hx
    have hh : H (e+A*x^2) ≠ 0 := by
      intro hz
      exact hx (by simp [f,hz])
    have hu := hB (subset_tsupport _ (show e+A*x^2 ∈ Function.support H from hh))
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hu
    have ht : x^2 ≤ (B-e)/A := (le_div_iff₀ ha).mpr (by linarith [(abs_le.mp hu).2])
    rw [mem_Icc,← abs_le]
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt ht)
  have hc : Continuous f := by
    have hh := hb.cont
    unfold f
    fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hk
  let p := a₀-2*h*a₁+3*h^2*a₂
  have hr (x : ℝ) :
      f x + f (-x) = 2 * (|x| * ((p+a₂*x^2)*H (e+A*x^2))) := by
    by_cases hz : H (e+A*x^2) = 0
    · simp [f,hz]
    have hn : h^2 < x^2 := lt_of_not_ge fun h' =>
      hz (hb.inner _ ((add_le_add_right (mul_le_mul_of_nonneg_left h' ha.le) e).trans he))
    have hu : |h| ≤ |x| := (sq_lt_sq.mp hn).le
    unfold f p
    rw [neg_sq]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at hu
      obtain ⟨hh,hj⟩ := abs_le.mp hu
      rw [abs_of_nonneg (by linarith : 0 ≤ x-h),abs_of_nonpos (by linarith : -x-h ≤ 0),
        abs_of_nonneg hx]
      ring
    rw [abs_of_nonpos hx] at hu
    obtain ⟨hh,hj⟩ := abs_le.mp hu
    rw [abs_of_nonpos (by linarith : x-h ≤ 0),abs_of_nonneg (by linarith : 0 ≤ -x-h),
      abs_of_nonpos hx]
    ring
  have hu : (∫ x, f x + f (-x)) = 0 := by
    simp_rw [hr]
    rw [integral_const_mul,hb.weight ha (by nlinarith [mul_nonneg ha.le (sq_nonneg h)] : e ≤ r₀),
      mul_zero]
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self] at hu
  change (∫ x, f x) = 0
  linarith

lemma Balance.line (hb : Balance H r₀) (hv : a2 v ≤ r₀) (w : Vel) (a₀ a₁ a₂ : ℝ) :
    (∫ t : ℝ, |t| * ((a₀+a₁*t+a₂*t^2) * H (a2 (v+t • w)))) = 0 := by
  by_cases hw : w = 0
  · simp [hw,hb.inner _ hv]
  have hw' : 0 < norm3 w := (norm_pos_iff.mpr hw).trans_le (norm3_sup _)
  have ha : 0 < a2 w := by rw [← norm3_sq]; exact sq_pos_of_pos hw'
  let h := velDot v w/a2 w
  let e := a2 v-a2 w*h^2
  have he : e+a2 w*h^2 ≤ r₀ := by simpa [e] using hv
  have hh : h*a2 w = velDot v w := div_mul_cancel₀ _ ha.ne'
  have hu (x : ℝ) : a2 (v+(x-h) • w) = e+a2 w*x^2 := by
    have hy : a2 (v+(x-h) • w) = a2 v+2*(x-h)*velDot v w+(x-h)^2*a2 w :=
      Shell.chart_square v w (x-h)
    rw [hy,←hh]
    unfold e
    ring
  let g := fun t : ℝ => |t| * ((a₀+a₁*t+a₂*t^2) * H (a2 (v+t • w)))
  change (∫ t, g t) = 0
  rw [← integral_add_right_eq_self g (-h)]
  simp only [g,←sub_eq_add_neg,hu]
  exact hb.centered ha he a₀ a₁ a₂

def stream (u : Vel) := driver (-u)
def profile (H : ℝ → ℝ) (i j : Fin 4) (u : Vel) := stream u i * stream u j * H (a2 u)

lemma linear (v w : Vel) (i : Fin 4) :
    ∃ a b : ℝ, ∀ t : ℝ, stream (v+t • w) i = a+b*t := by
  cases i using Fin.cases with
  | zero => exact ⟨1,0,fun _ => by simp [stream]⟩
  | succ i =>
    refine ⟨-v i,-w i,fun t => ?_⟩
    change -(v i+t*w i) = _
    ring

theorem Balance.mean (hb : Balance H r₀) (hv : a2 v ≤ r₀) (w : Vel) (i j : Fin 4) :
    (∫ s : ℝ, |s| * profile H i j (v+s • w)) = 0 := by
  obtain ⟨a,b,ha⟩ := linear v w i
  obtain ⟨c,d,hc⟩ := linear v w j
  have he (s : ℝ) : stream (v+s • w) i*stream (v+s • w) j =
      a*c+(a*d+b*c)*s+b*d*s^2 := by rw [ha,hc]; ring
  simp only [profile,he]
  exact hb.line hv w _ _ _

end Gravity.QEI.Both

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {H : ℝ → ℝ} {a₀ a₁ a₂ e h r₀ : ℝ}
variable {F G : Vel → ℝ}

lemma invert (f : ℝ → ℝ) :
    (∫ x, f x) = ∫ t : ℝ, |t⁻¹|^2 * f t⁻¹ := by
  let U := ({(0:ℝ)} : Set ℝ)ᶜ
  have hm : MeasurableSet U := (measurableSet_singleton _).compl
  have he : (fun t : ℝ => t⁻¹) '' U = U := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact inv_ne_zero (show t ≠ 0 from ht)
    exact fun hx => ⟨x⁻¹,inv_ne_zero (show x ≠ 0 from hx),inv_inv _⟩
  have hd (t : ℝ) (ht : t ∈ U) :
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(t^2)⁻¹) U t :=
    (hasDerivAt_inv (show t ≠ 0 from ht)).hasDerivWithinAt
  have hh := integral_image_eq_integral_abs_deriv_smul hm hd
    (show InjOn (fun t : ℝ => t⁻¹) U from inv_injective.injOn) f
  rw [he] at hh
  simpa only [U,restrict_compl_singleton,smul_eq_mul,abs_neg,abs_pow,abs_inv,
    inv_pow] using hh

theorem Balance.inverted (hb : Balance H r₀) (hv : a2 v ≤ r₀) (w : Vel) (i j : Fin 4) :
    (∫ t : ℝ, |t⁻¹|^3 * profile H i j (v+t⁻¹ • w)) = 0 := by
  have hh := hb.mean hv w i j
  rw [invert] at hh
  simpa only [pow_succ _ 2,mul_assoc] using hh

end Gravity.QEI.Both

/-! A choice of three dilations. Lower speed and upper propagation
slope may be prescribed with an arbitrarily small positive gap. -/

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

structure Design where
  inner : ℝ
  outer : ℝ
  scale : ℝ
  hi : 0 < inner
  sep : inner < outer
  amp : 1 < scale

namespace Design
variable (Z : Design)

def top := Z.outer * Z.scale^2

lemma pp : 0 < Z.outer := Z.hi.trans Z.sep
lemma hp : 0 < Z.scale := zero_lt_one.trans Z.amp
lemma tp : 0 < Z.top := mul_pos Z.pp (sq_pos_of_pos Z.hp)
lemma hsq : 1 ≤ Z.scale^2 := one_le_pow₀ Z.amp.le
lemma ot : Z.outer ≤ Z.top := le_mul_of_one_le_right Z.pp.le Z.hsq

lemma select {a c : ℝ} (ha : 0 < a) (hc : a < c) :
    ∃ Z : Design, a < Z.inner ∧ Z.top = c := by
  obtain ⟨m,hm,hm'⟩ := exists_between hc
  obtain ⟨b,hb,hb'⟩ := exists_between hm'
  have hp := ha.trans (hm.trans hb)
  have he : 1 < sqrt (c/b) := by
    rw [Real.lt_sqrt zero_le_one,one_pow]
    exact (one_lt_div hp).mpr hb'
  refine ⟨⟨m,b,_,ha.trans hm,hb,he⟩,hm,?_⟩
  change b * (sqrt (c/b))^2 = c
  rw [Real.sq_sqrt (div_pos (ha.trans hc) hp).le,mul_div_cancel₀ _ hp.ne']

def lamp (x : ℝ) :=
  Real.smoothTransition (x-Z.inner^2) * Real.smoothTransition (Z.outer^2-x)

def shell (x : ℝ) :=
  Z.scale^6 * Z.lamp x - (Z.scale^2+Z.scale^4)*Z.lamp (x/Z.scale^2)
    + Z.lamp (x/(Z.scale^2)^2)

lemma lp (x : ℝ) : 0 ≤ Z.lamp x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma lamp_on (hx : Z.inner^2 < x) (hy : x < Z.outer^2) : 0 < Z.lamp x :=
  mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr hx))
    (Real.smoothTransition.pos_of_pos (sub_pos.mpr hy))

lemma site (hx : Z.lamp x ≠ 0) : Z.inner^2 < x ∧ x < Z.outer^2 := by
  constructor
  · exact lt_of_not_ge fun hh => hx (by
      simp only [lamp,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh),zero_mul])
  exact lt_of_not_ge fun hh => hx (by
    simp only [lamp,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh),mul_zero])

@[fun_prop] lemma lamp_smooth : ContDiff ℝ ∞ Z.lamp :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

@[fun_prop] lemma shell_smooth : ContDiff ℝ ∞ Z.shell := by
  unfold shell
  fun_prop

lemma lamp_compact : HasCompactSupport Z.lamp := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := Z.inner^2) (b := Z.outer^2))
  intro x hx
  obtain ⟨h₁,h₂⟩ := Z.site hx
  exact ⟨h₁.le,h₂.le⟩

lemma region (hx : Z.shell x ≠ 0) : Z.inner^2 < x ∧ x < Z.top^2 := by
  have hh (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ (Z.scale^2)^2)
      (ht : Z.lamp (x/r) ≠ 0) : Z.inner^2 < x ∧ x < Z.top^2 := by
    obtain ⟨ha,hb⟩ := Z.site ht
    have hu := zero_lt_one.trans_le hr
    rw [top,mul_pow]
    exact ⟨(le_mul_of_one_le_right (sq_nonneg _) hr).trans_lt ((lt_div_iff₀ hu).mp ha),
      ((div_lt_iff₀ hu).mp hb).trans_le (mul_le_mul_of_nonneg_left hr' (sq_nonneg _))⟩
  have hu : 1 ≤ (Z.scale^2)^2 := one_le_pow₀ Z.hsq
  by_cases h₁ : Z.lamp x = 0
  · by_cases h₂ : Z.lamp (x/Z.scale^2) = 0
    · exact hh _ hu le_rfl (fun h₃ => hx (by simp [shell,h₁,h₂,h₃]))
    exact hh _ Z.hsq (by nlinarith [Z.hsq]) h₂
  exact hh 1 le_rfl hu (by simpa using h₁)

end Design

end Gravity.QEI.Both

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

lemma lamp_first (H : ℝ → ℝ) (hr : 0 < r) :
    (∫ x, x * H (x/r)) = r^2 * ∫ x, x * H x := by
  have he (x : ℝ) : x * H (x/r) = r*(x/r * H (x/r)) := by
    rw [←mul_assoc,mul_div_cancel₀ _ hr.ne']
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_div (fun x => x*H x) r,smul_eq_mul,
    abs_of_pos hr,pow_two,mul_assoc]

namespace Design
variable (Z : Design)

lemma shell_compact : HasCompactSupport Z.shell := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := Z.inner^2) (b := Z.top^2))
  intro x hx
  obtain ⟨h₁,h₂⟩ := Z.region hx
  exact ⟨h₁.le,h₂.le⟩

lemma lamp_int {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => Z.lamp (x/r)) ∧ Integrable (fun x => x * Z.lamp (x/r)) := by
  have hc : Continuous (fun x => Z.lamp (x/r)) :=
    Z.lamp_smooth.continuous.comp (continuous_id.div_const _)
  have hk : HasCompactSupport (fun x => Z.lamp (x/r)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := Z.inner^2*r) (b := Z.outer^2*r))
    intro x hx
    obtain ⟨h₁,h₂⟩ := Z.site hx
    exact ⟨((lt_div_iff₀ hr).mp h₁).le,((div_lt_iff₀ hr).mp h₂).le⟩
  exact ⟨hc.integrable_of_hasCompactSupport hk,
    (continuous_id.mul hc).integrable_of_hasCompactSupport hk.mul_left⟩

lemma balance : Balance Z.shell (Z.inner^2) := by
  have ha := sq_pos_of_pos Z.hp
  have hb := sq_pos_of_pos ha
  have h₀ : Integrable Z.lamp ∧ Integrable (fun x => x * Z.lamp x) := by
    simpa using Z.lamp_int zero_lt_one
  have h₁ := Z.lamp_int ha
  have h₂ := Z.lamp_int hb
  refine ⟨Z.shell_smooth.continuous,Z.shell_compact,
    fun _ hx => Classical.byContradiction fun hn => hx.not_gt (Z.region hn).1,?_,?_⟩
  · unfold shell
    rw [integral_add ((h₀.1.const_mul _).sub' (h₁.1.const_mul _)) h₂.1,
      integral_sub (h₀.1.const_mul _) (h₁.1.const_mul _),integral_const_mul,integral_const_mul,
      Measure.integral_comp_div,Measure.integral_comp_div,abs_of_pos ha,abs_of_pos hb,
      smul_eq_mul,smul_eq_mul]
    ring
  have he (x : ℝ) : x * Z.shell x = Z.scale^6 * (x * Z.lamp x) -
      (Z.scale^2+Z.scale^4)*(x * Z.lamp (x/Z.scale^2)) +
      x*Z.lamp (x/(Z.scale^2)^2) := by unfold shell; ring
  simp_rw [he]
  rw [integral_add ((h₀.2.const_mul _).sub' (h₁.2.const_mul _)) h₂.2,
    integral_sub (h₀.2.const_mul _) (h₁.2.const_mul _),integral_const_mul,integral_const_mul,
    lamp_first _ ha,lamp_first _ hb]
  ring

lemma band (hx : Z.shell (a2 u) ≠ 0) : Z.inner < norm3 u ∧ norm3 u < Z.top := by
  obtain ⟨hl,hh⟩ := Z.region hx
  have hu := norm3_nonneg u
  rw [← norm3_sq] at hl hh
  exact ⟨lt_of_not_ge (fun hn => hl.not_ge (pow_le_pow_left₀ hu hn _)),
    lt_of_not_ge (fun hn => hh.not_ge (pow_le_pow_left₀ Z.tp.le hn _))⟩

lemma profile_smooth (i j : Fin 4) : ContDiff ℝ ∞ (profile Z.shell i j) := by
  have hh (k : Fin 4) : ContDiff ℝ ∞ (fun u : Vel => stream u k) := by
    cases k using Fin.cases with
    | zero => exact contDiff_const
    | succ k => exact (show ContDiff ℝ ∞ (fun u : Vel => -u k) by fun_prop)
  have hu : ContDiff ℝ ∞ a2 := by unfold a2; fun_prop
  exact ((hh _).mul (hh _)).mul (Z.shell_smooth.comp hu)

lemma profile_range {u : Vel} (hh : profile Z.shell i j u ≠ 0) :
    Z.inner < norm3 u ∧ norm3 u < Z.top :=
  Z.band fun hz => hh (by simp [profile,hz])

end Design

end Gravity.QEI.Both
