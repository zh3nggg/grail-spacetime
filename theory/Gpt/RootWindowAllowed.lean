import Gpt.RootWindowAttain
import Gpt.RootWindowLocal

/-!
Sharp open and closed faces for strictly positive data.
No compactness or differentiability is needed for the forward estimate.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory intervalIntegral

variable {W : Widths} {R a b x t z : ℝ} {f : ℝ → ℝ}

theorem allowed (g : W.Admits R f) (hf : ContinuousOn f (Icc (-R) R))
    (hp : ∀ s ∈ Icc (-R) R, 0 < f s) (ht : 0 < t) (hs : t < W.L)
    (hm : W.L+t ∈ W.S) (ha : -R ≤ x) (hb : x+t ≤ R)
    (side : -R ≤ x-W.L ∨ x+t+W.L ≤ R) :
    W.Allowed t (∫ y in x..x+t,f y) := by
  have int {a b : ℝ} (hl : -R ≤ a) (hm : a ≤ b) (hu : b ≤ R) :
      IntervalIntegrable f volume a b :=
    (hf.mono (Icc_subset_Icc hl hu)).intervalIntegrable_of_Icc hm
  have pos {a b : ℝ} (hl : -R ≤ a) (hm : a < b) (hu : b ≤ R) :
      0 < ∫ y in a..b, f y :=
    integral_pos hm (hf.mono (Icc_subset_Icc hl hu))
      (fun s he => (hp s (Icc_subset_Icc hl hu (Ioc_subset_Icc_self he))).le)
      ⟨a,⟨le_rfl,hm.le⟩,hp _ ⟨hl,hm.le.trans hu⟩⟩
  have i := int ha (by linarith : x ≤ x+t) hb
  obtain ⟨hl,hu⟩ := bounds g hf (fun s he => (hp s he).le) ht hs hm ha hb side
  refine ⟨pos ha (by linarith) hb,?_,(le_max_right _ _).trans hl,hu.trans (min_le_right _ _)⟩
  rcases side with h₁|h₂
  · have cap := (g.segment (by linarith : -R ≤ x+t-W.L) hb W.first (by ring)).2
    have split := integral_add_adjacent_intervals
      (int (by linarith : -R ≤ x+t-W.L) (by linarith : x+t-W.L ≤ x) (by linarith)) i
    have p := pos (by linarith : -R ≤ x+t-W.L) (by linarith : x+t-W.L < x) (by linarith)
    linarith
  · have cap := (g.segment ha (by linarith : x+W.L ≤ R) W.first rfl).2
    have split := integral_add_adjacent_intervals i
      (int (by linarith) (by linarith : x+t ≤ x+W.L) (by linarith))
    have p := pos (by linarith) (by linarith : x+t < x+W.L) (by linarith)
    linarith

theorem achieved_iff (ht : 0 < t) (hs : t < W.L) (hm : W.L+t ∈ W.S) :
    W.Achieved t z ↔ W.Allowed t z := by
  refine ⟨?_,attain ht hs⟩
  rintro ⟨f,g,_,hp,rfl⟩
  have h : W.Admits (W.L+t) f := fun l hl x _ _ => g.2.2 l hl x
  have k := allowed h g.1.continuousOn (fun s _ => hp s) ht hs hm
    (by linarith : -(W.L+t) ≤ 0) (by linarith) (Or.inl (by linarith))
  simpa only [zero_add] using k

#print axioms allowed
#print axioms achieved_iff
end Gravity.Windows.Widths
