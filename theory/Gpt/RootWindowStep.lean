import Gpt.RootWindowRamp

/-!
A smooth unit rise with a controlled slope. The derivative vanishes
also at the two boundary points. The convolution here is just one
backwards box average of a smooth step.
-/
noncomputable section
namespace Gravity.Windows
open Set MeasureTheory
open scoped ContDiff

structure Step (w : ℝ) where
  pos : 0 < w
  F : ℝ → ℝ
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  mono : Monotone F
  rate : ∀ t, HasDerivAt F (f t) t
  lo : ∀ t, 0 ≤ F t
  hi : ∀ t, F t ≤ 1
  nonneg : ∀ t, 0 ≤ f t
  past : ∀ t, t ≤ 0 → F t = 0 ∧ f t = 0
  future : ∀ t, w ≤ t → F t = 1 ∧ f t = 0

variable {w b P : ℝ}

theorem step_exists (hw : 0 < w) (hb : 0 < b) (hp : 0 ≤ P) (h : P < b*w) :
    ∃ S : Step w, ∀ t, P*S.f t < b := by
  obtain ⟨d,h₁,h₂⟩ := exists_between ((div_lt_iff₀ hb).mpr (by linarith : P < w*b))
  have hd : 0 < d := lt_of_le_of_lt (div_nonneg hp hb.le) h₁
  have he : 0 < w-d := sub_pos.mpr h₂
  let G := ramp (w-d) 0
  have cg : ContDiff ℝ ∞ G := ramp_regular (m:=⊤) _ _
  have mg : Monotone G := by
    intro x y hxy
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right hxy 0) (by linarith : 0 ≤ w-d-0))
  have lo (t : ℝ) : 0 ≤ G t := Real.smoothTransition.nonneg _
  have hi (t : ℝ) : G t ≤ 1 := Real.smoothTransition.le_one _
  have bot (t : ℝ) (ht : t ≤ 0) : G t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : t-0 ≤ 0) (by linarith : 0 ≤ w-d-0))
  have top (t : ℝ) (ht : w-d ≤ t) : G t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith : 0 < w-d-0)).mpr
      (by linarith : w-d-0 ≤ t-0))
  let f := fun t => (G t - G (t-d))/d
  have hf : ContDiff ℝ ∞ f :=
    (cg.sub (cg.comp (contDiff_id.sub contDiff_const))).div_const _
  have hm (t : ℝ) : 0 ≤ f t :=
    div_nonneg (sub_nonneg.mpr (mg (sub_le_self t hd.le))) hd.le
  have h₀ (t : ℝ) : 0 ≤ back d G t := (lo (t-d)).trans (back_bounds hd mg t).1
  have h₁' (t : ℝ) : back d G t ≤ 1 := (back_bounds hd mg t).2.trans (hi t)
  refine ⟨⟨hw,back d G,f,hf,back_mono hd mg,back_derivative d mg cg.continuous,
    h₀,h₁',hm,?_,?_⟩,?_⟩
  · intro t ht
    refine ⟨le_antisymm ((back_bounds hd mg t).2.trans (bot t ht).le) (h₀ t),?_⟩
    simp [f,bot t ht,bot (t-d) (by linarith)]
  · intro t ht
    have hu := top (t-d) (by linarith)
    refine ⟨le_antisymm (h₁' t) (hu.ge.trans (back_bounds hd mg t).1),?_⟩
    simp [f,top t (by linarith),hu]
  · intro t
    change P * ((G t - G (t-d))/d) < b
    rw [← mul_div_assoc,div_lt_iff₀ hd]
    have hl := (div_lt_iff₀ hb).mp h₁
    exact lt_of_le_of_lt (mul_le_of_le_one_right hp (by linarith [hi t,lo (t-d)])) (by linarith)

theorem any_step (hw : 0 < w) : Nonempty (Step w) := by
  obtain ⟨S,_⟩ := step_exists hw zero_lt_one (le_refl 0) (by simpa using hw)
  exact ⟨S⟩

#print axioms step_exists
end Gravity.Windows
