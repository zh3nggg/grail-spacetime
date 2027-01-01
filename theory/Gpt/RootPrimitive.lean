import Gpt.RootDichotomy
import Gpt.GravityLevels

/-!
Enlarging the sampled pairs by any fixed loss in the measured quantity.
A unit budget on downward variation of each primitive suffices.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory

variable {F W R : ℝ → ℝ} {a c C d : ℝ}

theorem right_down (h : Continuous R) :
    Downslope (rightPrim R) (negative R) := by
  intro x y hxy
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (-0) x (μ:=volume)) (h.intervalIntegrable x y)
  have he := intervalIntegral.integral_mono_on hxy
    (h.neg.intervalIntegrable x y (μ:=volume))
    ((h.neg.max (continuous_const (y:=(0:ℝ)))).intervalIntegrable x y)
    (fun t _ => le_max_left (-R t) 0)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at he
  unfold rightPrim cut negative
  linarith

theorem left_down (h : Continuous R) :
    Downslope (leftPrim R) (fun t => negative R (-t)) := by
  intro x y hxy
  rw [intervalIntegral.integral_comp_neg]
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (-y) (-x) (μ:=volume)) (h.intervalIntegrable (-x) 0)
  have he := intervalIntegral.integral_mono_on (neg_le_neg hxy)
    (h.neg.intervalIntegrable (-y) (-x) (μ:=volume))
    ((h.neg.max (continuous_const (y:=(0:ℝ)))).intervalIntegrable (-y) (-x))
    (fun t _ => le_max_left (-R t) 0)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at he
  unfold leftPrim cut negative
  linarith

theorem grid_above {A : Set ℝ} (hA : volume A ≠ ⊤)
    (hf : Continuous F) (hw : Continuous W) (hn : ∀ t, 0 ≤ W t)
    (hb : UnitBudget W C) (hdec : Downslope F W)
    (he : ∀ x, a ≤ x → x ∉ A → F x ≤ c) (hd : 0 < d) :
    ∃ (K : ℕ) (g : Grid K), ∀ x : ℝ, 0 ≤ x → a ≤ x → c+2*d ≤ F x → g.hits x := by
  have hsub : {x : ℝ | a ≤ x ∧ d ≤ F x - c} ⊆ A := by
    rintro x ⟨hx,hx'⟩
    by_contra ho
    linarith [he x hx ho]
  have hh : Downslope (fun x => F x - c) W := by
    intro x y hxy
    linarith [hdec x y hxy]
  obtain ⟨K,g,hg⟩ := bounded_grid (hf.sub continuous_const) hw hn hb hh hd
    (lt_of_le_of_lt (measure_mono hsub) hA.lt_top).ne
  exact ⟨K,g,fun x hx ha h => hg x hx ha (by change 2*d ≤ F x - c; linarith)⟩

theorem exists_outside {A : Set ℝ} (hA : volume A ≠ ⊤) (a : ℝ) :
    ∃ x : ℝ, a ≤ x ∧ x ∉ A := by
  by_contra! h
  have hh := measure_mono (show Ici a ⊆ A from fun x hx => h x hx) (μ:=volume)
  rw [Real.volume_Ici] at hh
  exact hA (top_le_iff.mp hh)

#print axioms grid_above
end Gravity
