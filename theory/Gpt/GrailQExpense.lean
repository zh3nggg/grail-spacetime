import Gpt.GrailQTheorem

/-! The two-point Taylor estimate localized to one block. Its derivative
budget is now additive across disjoint, arbitrarily separated scales. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U : ℝ}

def expense (g : ℝ → ℝ) (L U : ℝ) := ∫ u in Icc L U, (deriv (deriv g) u)^2

lemma expense_pos (g : ℝ → ℝ) (L U : ℝ) : 0 ≤ expense g L U :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma local_diff_aux (hf : Test g) (ha : a ∈ Icc L U) (hb : b ∈ Icc L U) (hab : a ≤ b) :
    (deriv g b - deriv g a)^2 ≤ (b-a)*expense g L U := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  let f := deriv (deriv g)
  let c := (deriv g b - deriv g a)/(b-a)
  have hc : Continuous f := hf.next.next.continuous
  have hi : IntervalIntegrable f volume a b := hc.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun t => (f t)^2) volume a b :=
    (hc.pow 2).intervalIntegrable _ _
  have he : (∫ t in a..b, f t) = deriv g b - deriv g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf.next.smooth.differentiable (by simp) t).hasDerivAt) hi
  have hm : (∫ t in a..b, (f t)^2) ≤ expense g L U := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hf.next.next.square.integrableOn
      (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall (fun _ hx => ⟨ha.1.trans hx.1.le,hx.2.trans hb.2⟩))
  have hz : (0:ℝ) ≤ ∫ t in a..b, (f t)^2 - (2*c)*f t + c^2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => by nlinarith [sq_nonneg (f t-c)])
  rw [intervalIntegral.integral_add (hs.sub (hi.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hs (hi.const_mul _),intervalIntegral.integral_const_mul,he,
    intervalIntegral.integral_const,smul_eq_mul] at hz
  have hc' : (b-a)*c = deriv g b-deriv g a := mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  rw [← hc'] at hz ⊢
  linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg (b-a)),
    mul_le_mul_of_nonneg_left hm (sq_nonneg (b-a))]

lemma local_diff (hg : Test g) (ha : a ∈ Icc L U) (hb : b ∈ Icc L U) :
    (deriv g b-deriv g a)^2 ≤ |b-a| * expense g L U := by
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact local_diff_aux hg ha hb h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,sub_sq_comm]
    exact local_diff_aux hg hb ha h

lemma mean_bound (hg : Test g) (hx : x ∈ Icc L U) (hy : y ∈ Icc L U) :
    ∃ c ∈ Icc L U, |c-x| ≤ |y-x| ∧ g y - g x = (y-x)*deriv g c := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc,he⟩ := hg.mean h
    exact ⟨c,⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩,by
      rw [abs_of_pos (sub_pos.mpr hc.1),abs_of_pos (sub_pos.mpr h)]
      linarith [hc.2],he⟩
  · exact ⟨x,hx,by simp [h]⟩
  obtain ⟨c,hc,he⟩ := hg.mean h
  refine ⟨c,⟨hy.1.trans hc.1.le,hc.2.le.trans hx.2⟩,?_,?_⟩
  · rw [abs_of_neg (sub_neg.mpr hc.2),abs_of_neg (sub_neg.mpr h)]
    linarith [hc.1]
  · linarith

lemma local_taylor (hg : Test g) (hx : x ∈ Icc L U) (hy : y ∈ Icc L U) :
    (g y-g x-(y-x)*deriv g x)^2 ≤ |y-x|^3*expense g L U := by
  obtain ⟨c,hh,hc,he⟩ := mean_bound hg hx hy
  rw [he,← mul_sub,mul_pow,← sq_abs (y-x),pow_succ (|y-x|) 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((local_diff hg hx hh).trans
    (mul_le_mul_of_nonneg_right hc (expense_pos g L U))) (sq_nonneg _)

lemma linear_est (hg : Test g) (hx : x ∈ Icc L U) (hy' : y ∈ Icc L U) (hy : |y-x| ≤ 4*R) :
    (g x + (y-x)*deriv g x)^2 ≤ 2*((g y)^2 + (4*R)^3*expense g L U) := by
  have he := (local_taylor hg hx hy').trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 3) (expense_pos g L U))
  calc
    _ = (g y-(g y-g x-(y-x)*deriv g x))^2 := by ring
    _ ≤ _ := (pair_square _ _).trans (by gcongr)

lemma local_interp (hg : Test g) (hx : x ∈ Icc L U)
    (hy' : y ∈ Icc L U) (hz' : z ∈ Icc L U) (hR : 0 < R)
    (hy : |y-x| ≤ 4*R) (hz : |z-x| ≤ 4*R) (hd : R ≤ |z-y|) :
    (g x)^2 ≤ 64*((g y)^2 + (g z)^2) + 8192*R^3*expense g L U := by
  have he (v w : ℝ) (hw' : w ∈ Icc L U) (hv : |v-x| ≤ 4*R) (hw : |w-x| ≤ 4*R) :
      ((v-x)*(g x + (w-x)*deriv g x))^2 ≤
        (4*R)^2 * (2*((g w)^2 + (4*R)^3*expense g L U)) := by
    rw [mul_pow,← sq_abs (v-x)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv 2) (linear_est hg hx hw' hw)
      (sq_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
  calc
    _ ≤ |z-y|^2 * (g x)^2 := by gcongr
    _ = ((z-x)*(g x+(y-x)*deriv g x) - (y-x)*(g x+(z-x)*deriv g x))^2 := by
      rw [sq_abs]
      ring
    _ ≤ _ := (pair_square _ _).trans (by linarith only [he y z hz' hy hz,he z y hy' hz hy])

#print axioms local_interp

end Blocks
end Gravity.QEI

/-! A negative sample, two positive comparison intervals and a transverse
plateau. In scaled units the block lies in [1,10]. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}

def peak (R u : ℝ) := pulse ((2*u-3*R)/R)

def shelf (R u : ℝ) := pulse ((u-6*R)/(4*R))

def cross (R v : ℝ) := pulse (v*R^2/2)

def block (R : ℝ) : Profile :=
  fun u v => 1/R * (shelf R u - 1/1000000 * (peak R u*cross R v))

lemma peak_smooth (R : ℝ) : ContDiff ℝ ∞ (peak R) :=
  pulse_smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ => (2*x-3*R)/R) by fun_prop)

lemma shelf_smooth (R : ℝ) : ContDiff ℝ ∞ (shelf R) :=
  pulse_smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ => (x-6*R)/(4*R)) by fun_prop)

lemma cross_smooth (R : ℝ) : ContDiff ℝ ∞ (cross R) :=
  pulse_smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ => x*R^2/2) by fun_prop)

lemma block_smooth (R : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => block R p.1 p.2) :=
  contDiff_const.mul (((shelf_smooth _).comp contDiff_fst).sub
    (contDiff_const.mul (((peak_smooth _).comp contDiff_fst).mul
      ((cross_smooth _).comp contDiff_snd))))

lemma peak_location (hR : 0 < R) (hu : peak R u ≠ 0) : u ∈ Icc R (2*R) := by
  have hh := pulse_location hu
  rw [abs_div,abs_of_pos hR,div_le_iff₀ hR,abs_le] at hh
  constructor <;> linarith [hh.1,hh.2]

lemma peak_full (hR : 0 < R) (hu : u ∈ Icc (5*R/4) (7*R/4)) : peak R u = 1 := by
  apply pulse_core
  rw [abs_div,abs_of_pos hR,div_le_iff₀ hR,abs_le]
  constructor <;> linarith [hu.1,hu.2]

lemma shelf_location (hR : 0 < R) (hu : shelf R u ≠ 0) : u ∈ Ioo (2*R) (10*R) := by
  have hh : |(u-6*R)/(4*R)| < 1 := lt_of_not_ge (fun h => hu (pulse_off h))
  have hp : 0 < 4*R := by positivity
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,abs_lt] at hh
  constructor <;> linarith [hh.1,hh.2]

lemma shelf_full (hR : 0 < R) (hu : u ∈ Icc (4*R) (8*R)) : shelf R u = 1 := by
  apply pulse_core
  have hp : 0 < 4*R := by positivity
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith [hu.1,hu.2]

lemma cross_location (hR : 0 < R) (hv : cross R v ≠ 0) : |v| ≤ 2/R^2 := by
  have hh := pulse_location hv
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg R)] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma cross_full (hR : 0 < R) (hv : |v| ≤ 1/R^2) : cross R v = 1 := by
  apply pulse_core
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg R)]
  linarith [(le_div_iff₀ (by positivity : 0 < R^2)).mp hv]

lemma cross_zero (R : ℝ) : cross R 0 = 1 := by simp [cross,pulse_zero]

lemma block_off (hR : 0 < R) (hu : u ∉ Icc R (10*R)) (v : ℝ) :
    block R u v = 0 := by
  have hh : peak R u = 0 := by
    by_contra hp
    obtain ⟨hl,hr⟩ := peak_location hR hp
    exact hu ⟨hl,by linarith⟩
  have hs : shelf R u = 0 := by
    by_contra hp
    obtain ⟨hl,hr⟩ := shelf_location hR hp
    exact hu ⟨by linarith,hr.le⟩
  simp [block,hh,hs]

lemma block_bound (hR : 0 < R) (u v : ℝ) : |block R u v| ≤ 1/R := by
  have hs : 0 ≤ shelf R u ∧ shelf R u ≤ 1 := ⟨pulse_pos _,pulse_top _⟩
  have hp : 0 ≤ peak R u * cross R v :=
    mul_nonneg (pulse_pos _) (pulse_pos _)
  have hc : peak R u * cross R v ≤ 1 :=
    (mul_le_of_le_one_left (pulse_pos _) (pulse_top _)).trans (pulse_top _)
  rw [block,abs_mul,abs_of_pos (by positivity : 0 < 1/R)]
  exact mul_le_of_le_one_right (by positivity)
    (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩)

lemma block_diff (hR : 0 < R) (u v : ℝ) : |block R u v-block R u 0| ≤ 1/R := by
  have hp : (0:ℝ) ≤ peak R u := pulse_pos _
  have hx : peak R u ≤ 1 := pulse_top _
  have hy : 0 ≤ cross R v := pulse_pos _
  have hz : cross R v ≤ 1 := pulse_top _
  rw [block,block,cross_zero,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1/R)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.mpr
    ⟨by nlinarith,by nlinarith⟩)

#print axioms block_smooth
#print axioms block_bound
#print axioms block_diff

end Blocks
end Gravity.QEI
