import Gpt.GrailQTest
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-! A smooth positive background. Along v=0 it vanishes everywhere.
For fixed nonzero v its tails are integrable. The small-scale smoothing
shrinks with |u| so that the surface is smooth even on the central ray. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

def ρ (u : ℝ) := 1/(16*(1+u^2))
def level (u v : ℝ) := √(√(v^2+ρ u^4))
def rise (u v : ℝ) := (level u v - ρ u)/(1+(1+u^2)*(level u v)^2)

lemma floor_pos (u : ℝ) : 0 < ρ u := by unfold ρ; positivity

lemma floor_smooth : ContDiff ℝ ∞ ρ := by
  apply contDiff_const.div
  · fun_prop
  · intro x
    positivity

lemma level_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => level p.1 p.2) := by
  have hh (p : ℝ × ℝ) : 0 < p.2^2 + ρ p.1^4 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (floor_pos _) _)
  exact ((contDiff_snd.pow 2 |>.add ((floor_smooth.comp contDiff_fst).pow 4)).sqrt
    (fun p => (hh p).ne')).sqrt (fun p => (Real.sqrt_pos.mpr (hh p)).ne')

lemma rise_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rise p.1 p.2) := by
  refine (level_smooth.sub (floor_smooth.comp contDiff_fst)).div ?_ ?_
  · exact contDiff_const.add ((contDiff_const.add (contDiff_fst.pow 2)).mul
      (level_smooth.pow 2))
  · intro p
    positivity

lemma rise_cont (b δ : ℝ) : Continuous (fun u => rise u (b+δ*u)) := by
  have he := rise_smooth.continuous.comp
    (show Continuous (fun u : ℝ => (u,b+δ*u)) by fun_prop)
  simp only [Function.comp_def] at he
  exact he

lemma level_lower (u v : ℝ) : ρ u ≤ level u v := by
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  linarith [sq_nonneg v]

lemma level_pos (u v : ℝ) : 0 < level u v := (floor_pos _).trans_le (level_lower _ _)

lemma level_sq (u v : ℝ) : level u v ^ 2 = √(v^2+ρ u^4) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

lemma rise_center (u : ℝ) : rise u 0 = 0 := by
  have he : level u 0 = ρ u := by
    refine le_antisymm ?_ (level_lower _ _)
    apply le_of_sq_le_sq _ (floor_pos _).le
    rw [level_sq]
    apply Real.sqrt_le_iff.mpr
    exact ⟨sq_nonneg _,by ring_nf; exact le_rfl⟩
  rw [rise,he,sub_self,zero_div]

lemma rise_pos (u v : ℝ) : 0 ≤ rise u v :=
  div_nonneg (sub_nonneg.mpr (level_lower _ _)) (by positivity)

lemma floor_small (hh : 0 < h) (hx : |x| ≤ 1) (hl : 1 ≤ h * |u-x|) :
    ρ u ≤ h/2 := by
  have he : |u-x| ≤ 2*(1+u^2) := by
    have := abs_sub u x
    nlinarith [sq_abs u,sq_nonneg (|u| - 1),sq_nonneg u]
  rw [ρ,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hh.le,hl]

lemma floor_weight (hh : 0 < h) (hx : |x| ≤ 1) (hu : h * |u-x| ≤ 4) :
    (1+u^2)*h^2 ≤ 32+3*h^2 := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg hh.le (abs_nonneg _)) hu 2
  rw [mul_pow,sq_abs] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h₂
  have he : u^2 ≤ 2*(u-x)^2+2 := by nlinarith [sq_nonneg (u-2*x)]
  linarith only [h₁,mul_le_mul_of_nonneg_right he (sq_nonneg h)]

lemma level_compare (hh : 0 < h) (hl : h^2 ≤ |v|) (hu : |v| ≤ 5*h^2)
    (hp : ρ u ≤ h/2) : h ≤ level u v ∧ level u v ^ 2 ≤ 9*h^2 := by
  constructor
  · apply le_of_sq_le_sq _ (level_pos _ _).le
    rw [level_sq]
    apply Real.le_sqrt_of_sq_le
    exact (pow_le_pow_left₀ (sq_nonneg _) hl 2).trans
      (by rw [sq_abs]; exact le_add_of_nonneg_right (by positivity))
  · rw [level_sq]
    apply Real.sqrt_le_iff.mpr
    have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at he
    have ht : 0 ≤ h^4 := by positivity
    exact ⟨by positivity,by linarith only [he,pow_le_pow_left₀ (floor_pos u).le hp 4,ht]⟩

theorem rise_lower (hh : 0 < h) (hx : |x| ≤ 1)
    (hl : 1 ≤ h * |u-x|) (hu : h * |u-x| ≤ 4)
    (hv : h^2 ≤ |v|) (hv' : |v| ≤ 5*h^2) :
    h/(1000*(1+h^2)) ≤ rise u v := by
  have hp := floor_small hh hx hl
  obtain ⟨hq,hr⟩ := level_compare hh hv hv' hp
  have hc : 1+(1+u^2)*level u v ^ 2 ≤ 500*(1+h^2) := by
    linarith only [floor_weight hh hx hu,mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 1+u^2 by positivity),sq_nonneg h]
  rw [rise,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : h/2 ≤ level u v - ρ u := by linarith
  linarith only [mul_le_mul_of_nonneg_left hc hh.le,
    mul_le_mul_of_nonneg_right he (show 0 ≤ 1000*(1+h^2) by positivity)]

#print axioms rise_smooth
#print axioms rise_lower

end Gravity.QEI
