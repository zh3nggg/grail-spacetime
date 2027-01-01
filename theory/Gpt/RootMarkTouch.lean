import Gpt.RootMarkFinite
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
Derivatives forced by a saturated reading. Move both endpoints along
an affine perturbation. When a constraint is locally active, the
first derivative of its slack vanishes.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Filter Topology

variable {W : Widths} {f : ℝ → ℝ} {a b x y c l z : ℝ}

def recordAt (f : ℝ → ℝ) (x y a b h : ℝ) :=
  primitive f (y+a*h) - primitive f (x+b*h)

theorem prim_derivative (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem record_derivative (hf : Continuous f) (x y a b : ℝ) :
    HasDerivAt (recordAt f x y a b) (f y*a - f x*b) 0 := by
  have move (u v : ℝ) :
      HasDerivAt (fun h => primitive f (u+v*h)) (f u*v) 0 := by
    have d : HasDerivAt (fun h => u+v*h) v 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul v).const_add u)
    exact (prim_derivative hf u).comp_of_eq (h:=fun h : ℝ => u+v*h) 0 d (by simp)
  exact (move y a).sub (move x b)

theorem touch (hf : Continuous f) (hz : primitive f y-primitive f x = z)
    (g : (∀ᶠ h in 𝓝 (0:ℝ), recordAt f x y a b h ≤ z+c*h) ∨
      (∀ᶠ h in 𝓝 (0:ℝ), z+c*h ≤ recordAt f x y a b h)) :
    f y*a - f x*b = c := by
  let G := fun h => recordAt f x y a b h - c*h
  have hG : G 0 = z := by simp [G,recordAt,hz]
  have hg : HasDerivAt G (f y*a - f x*b-c) 0 := by
    have dc : HasDerivAt (fun h => c*h) c 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).const_mul c)
    exact (record_derivative hf x y a b).sub dc
  rcases g with h|h
  · have hm : IsLocalMax G 0 := by
      change ∀ᶠ u in 𝓝 (0:ℝ), G u ≤ G 0
      rw [hG]
      exact h.mono (fun _ hu => sub_le_iff_le_add.mpr hu)
    exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hg)
  have hm : IsLocalMin G 0 := by
    change ∀ᶠ u in 𝓝 (0:ℝ), G 0 ≤ G u
    rw [hG]
    exact h.mono (fun _ hu => le_sub_iff_add_le.mpr hu)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hg)

def clipped (W : Widths) (x : ℝ) := max (1-W.e) (min (1+W.e) x)

theorem clip_range (W : Widths) (hx : 0 < x) : W.Slopes (W.clipped x) := by
  refine ⟨lt_max_of_lt_right (lt_min (by linarith [W.lo]) hx),le_max_left _ _,?_⟩
  exact max_le (by linarith [W.lo]) (min_le_left _ _)

@[simp] theorem clip_upper (W : Widths) : W.clipped (1+W.e) = 1+W.e := by
  unfold clipped
  rw [min_self,max_eq_right (by linarith [W.lo])]

@[simp] theorem clip_lower (W : Widths) : W.clipped (1-W.e) = 1-W.e := by
  unfold clipped
  rw [min_eq_right (by linarith [W.lo]),max_self]

#print axioms touch
end Gravity.Windows.Widths
