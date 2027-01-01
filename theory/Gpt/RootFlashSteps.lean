import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Straight-line integrals of a shell with two sharp fronts.
At time t and squared radius q the count at w is the number of
quantities t ± √q strictly below w. The quadratic formulation avoids
any regularity issue at the origin. We smooth only after integration.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory

def step (a t : ℝ) : ℝ := if t < a then 1 else 0

def count (w t q : ℝ) : ℝ :=
  if t < w then 1 + (if 0 < (w-t)^2-q then 1 else 0)
  else if (w-t)^2-q < 0 then 1 else 0

def signal (t q : ℝ) := count (-1) t q - count 1 t q

theorem signal_bound (t q : ℝ) : |signal t q| ≤ 2 := by
  have h (w : ℝ) : count w t q ∈ Icc (0:ℝ) 2 := by
    unfold count
    split_ifs <;> constructor <;> norm_num
  apply abs_le.mpr
  unfold signal
  constructor <;> linarith [(h 1).1,(h 1).2,(h (-1)).1,(h (-1)).2]

theorem step_difference (a b : ℝ) :
    Integrable (fun t => step a t-step b t) ∧ (∫ t, step a t-step b t) = a-b := by
  have up (p q : ℝ) (hp : q ≤ p) :
      Integrable (fun t => step p t-step q t) ∧ (∫ t, step p t-step q t) = p-q := by
    have e : (fun t => step p t-step q t) = (Ico q p).indicator (fun _ => (1:ℝ)) := by
      ext t
      simp only [step,indicator,mem_Ico]
      split_ifs <;> simp_all <;> linarith
    rw [e]
    refine ⟨(integrableOn_const (C:=(1:ℝ)) (measure_Ico_lt_top (μ:=volume) (a:=q) (b:=p)).ne).integrable_indicator measurableSet_Ico,?_⟩
    rw [integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico_of_le hp]
    simp
  rcases le_total b a with h|h
  · exact up _ _ h
  obtain ⟨g,f⟩ := up _ _ h
  have e : (fun t => step a t-step b t) = fun t => -(step b t-step a t) := by
    ext;ring
  rw [e,integral_neg,f,neg_sub]
  exact ⟨g.neg,rfl⟩

theorem pair_count {t q w l h a : ℝ} (ha : 0 < a) (hl : l ≤ w) (hh : w ≤ h) (tangent : l = w → h = w)
    (e : (w-t)^2-q = a*(t-l)*(t-h)) : count w t q = step l t + step h t := by
  unfold step count
  rw [e]
  by_cases hw : t < w
  · have h₁ : t<h := hw.trans_le hh
    have e₁ : 0 < a*(t-l)*(t-h) ↔ t<l := by
      constructor
      · intro hp
        by_contra! h₀
        exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg ha.le (sub_nonneg.mpr h₀)) (sub_nonpos.mpr h₁.le))) hp
      intro hx
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha (sub_neg.mpr hx)) (sub_neg.mpr h₁)
    simp [hw,h₁,e₁,add_comm]
  have h₂ : ¬ t<l := not_lt.mpr (hl.trans (le_of_not_gt hw))
  have e₂ : a*(t-l)*(t-h) < 0 ↔ t<h := by
    by_cases hz : l < t
    · have hp := mul_pos ha (sub_pos.mpr hz)
      constructor
      · intro h₀
        by_contra! hm
        exact (not_lt.mpr (mul_nonneg hp.le (sub_nonneg.mpr hm))) h₀
      exact fun he => mul_neg_of_pos_of_neg hp (sub_neg.mpr he)
    have h₃ : l = t := le_antisymm (le_of_not_gt h₂) (le_of_not_gt hz)
    have h₄ : t = w := by linarith
    have h₅ : h = t := by rw [tangent (h₃.trans h₄),← h₄]
    simp [h₃,h₅]
  simp [hw,h₂,e₂]

end Gravity.Flash
