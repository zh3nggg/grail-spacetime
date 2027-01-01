import Gpt.RootMarkLift

/-!
Derive simultaneous compatibility of the endpoint slopes from a single
positive continuous density on the slab. The clipping uses the same
map at every mark, preserving every equality forced at length L.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Filter Topology

variable {W : Widths} {f : ℝ → ℝ} {a b x y c l z R : ℝ}

theorem contacts (hR : 3*W.L ≤ 2*R) (g : W.allLong.Admits R f)
    (hf : Continuous f) (hp : ∀ s ∈ Icc (-R) R, 0 < f s)
    (hx : -R < x) (hy : y < R) (ht : x < y)
    (hz : primitive f y-primitive f x = z) :
    W.Contacts (y-x) z (W.clipped (f y)) (W.clipped (f x)) := by
  have sm := move_short hR g hf hp hx hy ht
  constructor
  · rw [← hz,primitive_diff hf x y]
    exact intervalIntegral.integral_pos ht hf.continuousOn
      (fun s he => (hp s (Icc_subset_Icc hx.le hy.le (Ioc_subset_Icc_self he))).le)
      ⟨x,⟨le_rfl,ht.le⟩,hp _ ⟨hx.le,ht.le.trans hy.le⟩⟩
  · intro hs
    rw [← hz]
    exact short_legal hR g hf hp hx.le hy.le ht hs
  · intro hs he
    have d (a b : ℝ) : f y*a - f x*b = (1-W.e)*(a-b) := by
      apply touch hf hz
      exact Or.inr ((sm hs a b).mono (fun h hh => by linarith [hh.2.2.1]))
    have p : f y = 1-W.e := by linarith [d 1 0]
    have q : f x = 1-W.e := by linarith [d 0 1]
    simp only [p,q,clip_lower,and_self]
  · intro hs he
    have d (a b : ℝ) : f y*a - f x*b = (1+W.e)*(a-b) := by
      apply touch hf hz
      exact Or.inl ((sm hs a b).mono (fun h hh => by linarith [hh.2.2.2]))
    have p : f y = 1+W.e := by linarith [d 1 0]
    have q : f x = 1+W.e := by linarith [d 0 1]
    simp only [p,q,clip_upper,and_self]
  · intro hs
    rw [← hz]
    exact long_legal g hf hx.le hy.le hs
  · intro hs he
    have d (a b : ℝ) (hm : W.L < y-x ∨ a=b) : f y*a - f x*b = (1-W.e)*(a-b) := by
      apply touch hf hz
      exact Or.inr ((move_long g hf hx hy hs hm).mono (fun h hh => by linarith [hh.1]))
    have hh : f y = f x := by linarith [d 1 1 (Or.inr rfl)]
    refine ⟨congrArg W.clipped hh,fun h => ?_⟩
    rw [show f y = 1-W.e by linarith [d 1 0 (Or.inl h)],clip_lower]
  · intro hs he
    have d (a b : ℝ) (hm : W.L < y-x ∨ a=b) : f y*a - f x*b = (1+W.e)*(a-b) := by
      apply touch hf hz
      exact Or.inl ((move_long g hf hx hy hs hm).mono (fun h hh => by linarith [hh.2]))
    have hh : f y = f x := by linarith [d 1 1 (Or.inr rfl)]
    refine ⟨congrArg W.clipped hh,fun h => ?_⟩
    rw [show f y = 1+W.e by linarith [d 1 0 (Or.inl h)],clip_upper]

theorem force {ι : Type*} {X Y : ι → ℝ} (hR : 3*W.L ≤ 2*R)
    (g : W.allLong.Admits R f) (hf : Continuous f)
    (hp : ∀ s ∈ Icc (-R) R, 0 < f s) (hx : ∀ i, X i ∈ Ioo (-R) R)
    (he : ∀ i j, (∫ t in X j..X i, f t) = Y i - Y j) :
    W.Tangent X Y (fun i => W.clipped (f (X i))) := by
  refine ⟨fun i => W.clip_range (hp _ (Ioo_subset_Icc_self (hx i))), ?_, ?_⟩
  · intro i j h
    have p := he i j
    rw [h,intervalIntegral.integral_same] at p
    exact ⟨sub_eq_zero.mp p.symm, by rw [h]⟩
  · intro i j ht
    apply contacts hR g hf hp (hx j).1 (hx i).2 ht
    rw [primitive_diff hf,he]

#print axioms contacts
#print axioms force
end Gravity.Windows.Widths
