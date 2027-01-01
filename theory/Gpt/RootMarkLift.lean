import Gpt.RootMarkTouch

/-!
Moving two markers while preserving the availability of the observed
long windows. The length exactly L has a separate translation rule.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Filter Topology

variable {W : Widths} {f : ℝ → ℝ} {a b x y c l z R : ℝ}

theorem shift_small (x a : ℝ) : Tendsto (fun h => x+a*h) (𝓝 (0:ℝ)) (𝓝 x) := by
  have hc : Continuous (fun h : ℝ => x+a*h) := by fun_prop
  simpa only [mul_zero,add_zero] using hc.continuousAt (x:=(0:ℝ)) |>.tendsto

theorem shift_gap (x y a b : ℝ) :
    Tendsto (fun h => y+a*h-(x+b*h)) (𝓝 (0:ℝ)) (𝓝 (y-x)) :=
  (shift_small y a).sub (shift_small x b)

theorem short_legal (hR : 3*W.L ≤ 2*R) (g : W.allLong.Admits R f)
    (hf : Continuous f) (hp : ∀ s ∈ Icc (-R) R, 0 < f s)
    (hx : -R ≤ x) (hy : y ≤ R) (ht : x < y) (hs : y-x < W.L) :
    W.Allowed (y-x) (primitive f y - primitive f x) := by
  have hd : -R ≤ x-W.L ∨ x+(y-x)+W.L ≤ R := by
    rcases le_or_gt (-R) (x-W.L) with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have he := allowed g hf.continuousOn hp (sub_pos.mpr ht) hs
    (mem_Ici.mpr (by change W.L ≤ W.L+(y-x);linarith)) hx (by linarith) hd
  rw [primitive_diff hf x y]
  rw [show x+(y-x) = y by ring] at he
  exact he

theorem move_short (hR : 3*W.L ≤ 2*R) (g : W.allLong.Admits R f)
    (hf : Continuous f) (hp : ∀ s ∈ Icc (-R) R, 0 < f s)
    (hx : -R < x) (hy : y < R) (ht : x < y) (hs : y-x < W.L) (a b : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), W.Allowed (y+a*h-(x+b*h)) (recordAt f x y a b h) := by
  filter_upwards [(shift_small x b).eventually (lt_mem_nhds hx),
    (shift_small y a).eventually (gt_mem_nhds hy),
    (shift_gap x y a b).eventually (lt_mem_nhds (sub_pos.mpr ht)),
    (shift_gap x y a b).eventually (gt_mem_nhds hs)] with h h₁ h₂ h₃ h₄
  exact short_legal hR g hf hp (le_of_lt h₁) (le_of_lt h₂) (sub_pos.mp h₃) h₄

theorem long_legal (g : W.allLong.Admits R f) (hf : Continuous f)
    (hx : -R ≤ x) (hy : y ≤ R) (hs : W.L ≤ y-x) :
    (1-W.e)*(y-x) ≤ primitive f y-primitive f x ∧
    primitive f y-primitive f x ≤ (1+W.e)*(y-x) := by
  rw [primitive_diff hf x y]
  exact g.segment hx hy (mem_Ici.mpr hs) (by ring)

theorem move_long (g : W.allLong.Admits R f) (hf : Continuous f)
    (hx : -R < x) (hy : y < R) (hs : W.L ≤ y-x)
    (hm : W.L < y-x ∨ a=b) :
    ∀ᶠ h in 𝓝 (0:ℝ), (1-W.e)*(y+a*h-(x+b*h)) ≤ recordAt f x y a b h ∧
      recordAt f x y a b h ≤ (1+W.e)*(y+a*h-(x+b*h)) := by
  have hc : ∀ᶠ h in 𝓝 (0:ℝ), W.L ≤ y+a*h-(x+b*h) := by
    rcases hm with he|rfl
    · exact ((shift_gap x y a b).eventually (lt_mem_nhds he)).mono
        (fun _ hh => le_of_lt hh)
    exact Eventually.of_forall (fun _ => by linarith)
  filter_upwards [(shift_small x b).eventually (lt_mem_nhds hx),
    (shift_small y a).eventually (gt_mem_nhds hy),hc] with h h₁ h₂ h₃
  exact long_legal g hf (le_of_lt h₁) (le_of_lt h₂) h₃

#print axioms move_long
#print axioms move_short
end Gravity.Windows.Widths
