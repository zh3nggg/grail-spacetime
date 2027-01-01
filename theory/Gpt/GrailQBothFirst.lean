import Gpt.GrailQBothDelta
import Mathlib.Data.Nat.Choose.Sum

/-! The exact first non-vanishing order, including all finite time differences. -/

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

variable {f : ℝ → ℝ}

def J (f : ℝ → ℝ) (n : ℕ) := ∫ t : ℝ, t^n * f t

structure Leading (f : ℝ → ℝ) (n : ℕ) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f
  before : ∀ i < n, J f i = 0
  spot : J f n ≠ 0

lemma moment_int (hf : Continuous f) (hk : HasCompactSupport f) (n : ℕ) :
    Integrable (fun t => t^n * f t) :=
  ((continuous_id'.pow n).mul hf).integrable_of_hasCompactSupport hk.mul_left

lemma jump_J (hf : Continuous f) (hk : HasCompactSupport f) (n : ℕ) :
    J (fun t => f (t+1) - f t) n =
      ∑ i ∈ Finset.range n, ((-1:ℝ)^(n-i) * n.choose i) * J f i := by
  have ht : Continuous (fun t : ℝ => f (t+1)) :=
    hf.comp (continuous_id'.add continuous_const)
  have hc : HasCompactSupport (fun t : ℝ => f (t+1)) :=
    hk.comp_homeomorph (Homeomorph.addRight (1:ℝ))
  have hs : (∫ t, t^n*f (t+1)) = ∫ t, (t-1)^n*f t := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (fun t => (t-1)^n*f t) 1
  have hi : Integrable (fun t => (t-1)^n*f t) :=
    (((continuous_id'.sub continuous_const).pow n).mul hf).integrable_of_hasCompactSupport
      hk.mul_left
  have he (t : ℝ) : (t-1)^n*f t - t^n*f t =
      ∑ i ∈ Finset.range n, ((-1:ℝ)^(n-i) * n.choose i) * (t^i*f t) := by
    rw [sub_eq_add_neg t 1,add_pow,Finset.sum_range_succ, Nat.sub_self,
      pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one,add_mul,add_sub_cancel_right,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  change (∫ t, t^n * (f (t+1) - f t)) = _
  simp_rw [mul_sub]
  rw [integral_sub (moment_int ht hc n) (moment_int hf hk n),hs,
    ← integral_sub hi (moment_int hf hk n)]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (moment_int hf hk i).const_mul _)]
  simp_rw [integral_const_mul,J]

lemma Leading.step (h : Leading f n) : Leading (fun t => f (t+1) - f t) (n+1) := by
  refine ⟨(h.cont.comp (continuous_id'.add continuous_const)).sub h.cont,
    (h.compact.comp_homeomorph (Homeomorph.addRight (1:ℝ))).sub h.compact,?_,?_⟩
  · intro j hj
    rw [jump_J h.cont h.compact]
    exact Finset.sum_eq_zero fun i hi => by
      rw [h.before i ((Finset.mem_range.mp hi).trans_le (Nat.le_of_lt_succ hj)),mul_zero]
  rw [jump_J h.cont h.compact,Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => by
      rw [h.before i (Finset.mem_range.mp hi),mul_zero]),zero_add]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_succ n)).ne')) h.spot

lemma Leading.many (h : Leading f n) (m : ℕ) : Leading (pulse f m) (n+m) := by
  induction m with
  | zero => exact h
  | succ k ih => exact ih.step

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

lemma flat_chart (t : ℝ) : flat (t,0) = chart 0 0 t := by
  change flat (t,0) = flat (t,(0:Vel)+t • (0:Vel))
  rw [smul_zero,zero_add]

lemma center_roll (F : Vel → ℝ) (t : ℝ) :
    roll F (flat (t,0)) = ∫ u, F u * seed (-(t • u)) := by
  change (∫ u, F u * seed ((0:Vel)-t • u)) = _
  simp only [zero_sub]

lemma center_int {F : Vel → ℝ} {a c : ℝ} (hf : Lane F a c) (t : ℝ) :
    Integrable (fun u => F u * seed (-(t • u))) := by
  have hh := track_int hf.smooth hf.compact (flat (t,0))
  change Integrable (fun u => F u * seed ((0:Vel)-t • u)) at hh
  simpa only [zero_sub] using hh

lemma center_even (F : Vel → ℝ) (t : ℝ) :
    roll F (flat (-t,0)) = roll F (flat (t,0)) := by
  have he (u : Vel) : seed (-u) = seed u := by
    simp [seed,a2]
  rw [center_roll,center_roll]
  simp only [neg_smul,he]

namespace Design
variable (Z : Design)

def illumin (u : Vel) := Z.lamp (a2 u)
def flash (t : ℝ) := roll Z.illumin (flat (t,0))

lemma lamp_lane : Lane Z.illumin Z.inner Z.outer := by
  refine ⟨Z.lamp_smooth.comp a2_smooth,Z.pp,fun u hu => ?_⟩
  obtain ⟨hl,hh⟩ := Z.site (x := a2 u) hu
  rw [← norm3_sq] at hl hh
  exact ⟨lt_of_not_ge (fun hn => hl.not_ge (pow_le_pow_left₀ (norm3_nonneg _) hn _)),
    lt_of_not_ge (fun hn => hh.not_ge (pow_le_pow_left₀ Z.pp.le hn _))⟩

lemma flash_cont : Continuous Z.flash := by
  have hh : Continuous (fun t => flat (t,0)) := by
    simp_rw [flat_chart]
    exact Shell.chart_cont ..
  exact (roll_smooth Z.lamp_lane.smooth Z.lamp_lane.compact).continuous.comp hh

lemma flash_compact : HasCompactSupport Z.flash := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1/Z.inner)) (b := 1/Z.inner)) ?_
  intro t ht
  have he := (Z.lamp_lane.strip (p := flat (t,0)) ht).1
  change Z.inner * |t| ≤ norm3 0 + 1 at he
  rw [norm3_zero,zero_add,mul_comm] at he
  exact abs_le.mp ((le_div_iff₀ Z.hi).mpr he)

lemma flash_lower (t : ℝ) : 0 ≤ Z.flash t := by
  rw [flash,center_roll]
  exact integral_nonneg fun u => mul_nonneg (Z.lp _) (seed_nonneg _)

lemma flash_on : 0 < Z.flash 0 := by
  rw [flash,center_roll]
  obtain ⟨r,hr,hr'⟩ := exists_between Z.sep
  let u := fun k : Fin 3 => if k = 0 then r else 0
  have he : a2 u = r^2 := by norm_num [a2,u,Fin.sum_univ_succ]
  have hp := Z.lamp_on (pow_lt_pow_left₀ hr Z.hi.le (by norm_num : (2:ℕ) ≠ 0))
    (pow_lt_pow_left₀ hr' (Z.hi.trans hr).le (by norm_num : (2:ℕ) ≠ 0))
  refine integral_pos_of_integrable_nonneg_ne_zero (x := u)
    (Z.lamp_lane.smooth.continuous.mul (seed_smooth.continuous.comp
      (show Continuous (fun u : Vel => -((0:ℝ) • u)) by fun_prop)))
    (center_int Z.lamp_lane 0) (fun u => mul_nonneg (Z.lp _) (seed_nonneg _)) ?_
  simpa [illumin,he,seed_zero] using hp.ne'

theorem flash_two : 0 < J Z.flash 2 := by
  obtain ⟨t,ht,ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (s := Ioi (0:ℝ)) (Z.flash_cont.continuousAt.eventually (Ioi_mem_nhds Z.flash_on))).and
      self_mem_nhdsWithin).exists
  have h : 0 < t := ht'
  exact integral_pos_of_integrable_nonneg_ne_zero (x := t)
    ((continuous_id'.pow _).mul Z.flash_cont) (moment_int Z.flash_cont Z.flash_compact _)
    (fun s => mul_nonneg (sq_nonneg _) (Z.flash_lower _))
    (mul_pos (sq_pos_of_pos h) ht).ne'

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

namespace Design
variable (Z : Design)

def rest (t : ℝ) := Z.tensor (flat (t,0)) 0 0

def part (r t : ℝ) (u : Vel) := Z.lamp (a2 u/r^2) * seed (-(t • u))

lemma part_rescale (hr : 0 < r) (t : ℝ) (u : Vel) :
    Z.part r t u = Z.illumin (r⁻¹ • u)*seed (-((r*t) • (r⁻¹ • u))) := by
  rw [part,illumin,a2_smul,smul_smul,show r*t*r⁻¹ = t by field_simp,
    inv_pow,div_eq_inv_mul]

lemma part_int (hr : 0 < r) (t : ℝ) : Integrable (Z.part r t) := by
  have he := (center_int Z.lamp_lane (r*t)).comp_smul (inv_ne_zero hr.ne')
  simpa only [← Z.part_rescale hr] using he

lemma part_sum (hr : 0 < r) (t : ℝ) :
    (∫ u, Z.part r t u) = r^3 * Z.flash (r*t) := by
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun u => Z.illumin u*seed (-((r*t) • u))) hr.le
  rw [flash,center_roll]
  simpa only [← Z.part_rescale hr,smul_eq_mul,show Module.finrank ℝ Vel = 3 by simp [Vel]]
    using he

lemma rest_split (t : ℝ) :
    Z.rest t = Z.scale^6 * Z.flash t -
      (Z.scale^2+Z.scale^4)*(Z.scale^3*Z.flash (Z.scale*t)) +
      (Z.scale^2)^3 * Z.flash (Z.scale^2*t) := by
  let g := fun u => Z.illumin u*seed (-(t • u))
  have hi : Integrable g := center_int Z.lamp_lane t
  have h₁ := Z.part_int Z.hp t
  have h₂ := Z.part_int (sq_pos_of_pos Z.hp) t
  have he (u : Vel) : profile Z.shell 0 0 u * seed (-(t • u)) =
      Z.scale^6 * g u - (Z.scale^2+Z.scale^4)*Z.part Z.scale t u +
        Z.part (Z.scale^2) t u := by
    simp only [profile,stream,driver_time,g,illumin,part,shell]
    ring
  rw [rest,tensor,center_roll]
  simp_rw [he]
  rw [integral_add ((hi.const_mul _).sub' (h₁.const_mul _)) h₂,
    integral_sub (hi.const_mul _) (h₁.const_mul _),integral_const_mul,integral_const_mul,
    Z.part_sum Z.hp t,Z.part_sum (sq_pos_of_pos Z.hp) t]
  have hg : (∫ u, g u) = Z.flash t := (center_roll _ _).symm
  rw [hg]

def charge (r t : ℝ) := r * ((r*t)^2 * Z.flash (r*t))

lemma charge_int (hr : 0 < r) : Integrable (Z.charge r) :=
  ((moment_int Z.flash_cont Z.flash_compact 2).comp_mul_left' hr.ne').const_mul _

lemma charge_sum (hr : 0 < r) : (∫ t, Z.charge r t) = J Z.flash 2 := by
  unfold charge J
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => t^2 * Z.flash t),
    smul_eq_mul,abs_of_pos (inv_pos.mpr hr),← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

lemma rest_two : 0 < J Z.rest 2 := by
  have he (t : ℝ) : t^2*Z.rest t =
      Z.scale^6 * (t^2 * Z.flash t) - (Z.scale^2+Z.scale^4)*Z.charge Z.scale t +
        Z.charge (Z.scale^2) t := by
    rw [rest_split,charge,charge]
    ring
  have hi := moment_int Z.flash_cont Z.flash_compact 2
  have h₁ := Z.charge_int Z.hp
  have h₂ := Z.charge_int (sq_pos_of_pos Z.hp)
  rw [J]
  simp_rw [he]
  rw [integral_add ((hi.const_mul _).sub' (h₁.const_mul _)) h₂,
    integral_sub (hi.const_mul _) (h₁.const_mul _),integral_const_mul,integral_const_mul,
    Z.charge_sum Z.hp,Z.charge_sum (sq_pos_of_pos Z.hp)]
  have h₂' : 0 < Z.scale^2 - 1 := sub_pos.mpr (one_lt_pow₀ Z.amp (by decide))
  have h₄ : 0 < Z.scale^4 - 1 := sub_pos.mpr (one_lt_pow₀ Z.amp (by decide))
  convert mul_pos (mul_pos h₂' h₄) Z.flash_two using 1
  unfold J
  ring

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

lemma stationary (S : Tensor) (t : ℝ) :
    line S 0 0 t = S (flat (t,0)) 0 0 := by
  change reading S (chart 0 0 t) (driver 0) = _
  rw [← flat_chart]
  simp [reading,Fin.sum_univ_succ]

namespace Design
variable (Z : Design)

lemma rest_one : J Z.rest 1 = 0 := by
  have he (t : ℝ) : Z.rest (-t) = Z.rest t := center_even _ _
  have hh := integral_neg_eq_self (fun t => t^1 * Z.rest t) volume
  simp only [he,pow_one,neg_mul,integral_neg] at hh
  simp only [J,pow_one]
  linarith

theorem leading : Leading Z.rest 2 := by
  have h0 : norm3 0 < Z.inner := norm3_zero.trans_lt Z.hi
  have he : Z.rest = fun t => Z.model 0 (chart 0 0 t) 0 0 := by
    funext t
    rw [rest,flat_chart]
    rfl
  refine ⟨?_,?_,?_,Z.rest_two.ne'⟩
  · rw [he]
    exact ((Z.regularity 0).1 0 0).continuous.comp (Shell.chart_cont ..)
  · rw [he]
    exact Z.compact 0 h0 _ _ _
  intro i hi
  interval_cases i
  · rw [he]
    simp only [J,pow_zero,one_mul,Z.entries 0 h0]
  exact Z.rest_one

theorem detected (m : ℕ) : M (Z.model m) (2+m) 0 0 ≠ 0 := by
  unfold M model
  simp_rw [stationary,delayed_value]
  exact (Z.leading.many m).spot

end Design

end Gravity.QEI.Both
