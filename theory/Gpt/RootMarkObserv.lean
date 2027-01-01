import Gpt.RootMarkPrice

/-!
The finite family of observed lengths can be fixed in advance from the
positions of the marks. A positive gap below L needs its translate by L.
A longer gap is observed directly. Each such window is tested wherever
it fits in the slab.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Parallel Matrix Set Plane MeasureTheory intervalIntegral Marks
open scoped Matrix.Norms.Operator ContDiff

variable {ι : Type*} {W : Widths} {α R x y t z : ℝ} {D B : ℝ → Mat 2} {X Y : ι → ℝ}

structure Survey (W : Widths) (R : ℝ) (X : ι → ℝ) : Prop where
  size : W.L ≤ 2*R
  inside : ∀ i, X i ∈ Icc (-R) R
  direct : ∀ i j, W.L ≤ X i-X j → X i-X j ∈ W.S
  short : ∀ i j, X j < X i → X i-X j < W.L →
    W.L+(X i-X j) ∈ W.S ∧ (-R ≤ X j-W.L ∨ X i+W.L ≤ R)

def Records (W : Widths) (α R : ℝ) (X Y : ι → ℝ) :=
  ∃ B D, Sandwich R B D ∧ W.Admits R (measured α B) ∧
    ∀ i j, (∫ t in X j..X i, measured α B t) = Y i - Y j

theorem positive_fare (ht : 0 < t) (hs : t < W.L) (p : W.Allowed t z) :
    z ≤ W.fare t ∧ -z ≤ W.fare (-t) := by
  have hn : ¬ t ≤ -W.L := by linarith
  have hu : ¬ W.L ≤ -t := by linarith
  have hb : ¬ -t ≤ -W.L := by linarith
  simp only [fare,ite_eq_right (not_le.mpr hs),ite_eq_right hn,ite_eq_left ht,ite_eq_right hu,ite_eq_right hb,
    ite_eq_right (show ¬ 0 < -t by linarith),leftPrice,reversePrice,le_min_iff]
  obtain ⟨hl,hh,h₁,h₂⟩ := p
  refine ⟨⟨hh.le,h₂⟩,⟨by linarith,by linarith⟩⟩

theorem long_fare (ht : W.L ≤ t) (p : (1-W.e)*t ≤ z ∧ z ≤ (1+W.e)*t) :
    z ≤ W.fare t ∧ -z ≤ W.fare (-t) := by
  have hu : ¬ W.L ≤ -t := by linarith [W.pos]
  simp only [fare,ite_eq_left ht,ite_eq_right hu,ite_eq_left (neg_le_neg ht)]
  exact ⟨p.2,by linarith [p.1]⟩

theorem Records.enclosed (h : W.Records α R X Y) (ha : 0 < α) (s : W.Survey R X) :
    ∀ i j, Y i - Y j ≤ W.fare (X i - X j) := by
  obtain ⟨B,D,p,g,hw⟩ := h
  have aux (i j : ι) (hij : X j < X i) :
      Y i-Y j ≤ W.fare (X i-X j) ∧ -(Y i-Y j) ≤ W.fare (-(X i-X j)) := by
    by_cases h : W.L ≤ X i-X j
    · apply long_fare h
      rw [← hw i j]
      exact g.segment (s.inside j).1 (s.inside i).2 (s.direct i j h) (by ring)
    obtain ⟨hm,side⟩ := s.short i j hij (lt_of_not_ge h)
    have hs := allowed g (p.toVacuumSlab.power_cont.div_const α)
      (fun u hu => div_pos (p.positivePower u hu) ha) (sub_pos.mpr hij) (lt_of_not_ge h)
      hm (s.inside j).1 (by linarith [(s.inside i).2]) (by rw [show X j+(X i-X j) = X i by ring];exact side)
    rw [show X j+(X i-X j) = X i by ring,hw] at hs
    exact positive_fare (sub_pos.mpr hij) (lt_of_not_ge h) hs
  intro i j
  rcases lt_trichotomy (X j) (X i) with h|h|h
  · exact (aux i j h).1
  · rw [← hw i j,h,integral_same,sub_self,fare_zero]
  · simpa only [neg_sub] using (aux j i h).2

theorem Records.of_smooth (ha : 0 < α) (hr : W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2)
    (hx : ∀ i, X i ∈ Icc (-R) R) (h : Realizes W.allLong.tests X Y) :
    W.Records α R X Y := by
  obtain ⟨f,g,hf,hp,hz⟩ := h
  have h' := reads_iff.mpr g
  obtain ⟨B,D,p,eq⟩ := long_smooth ha hr hs h' hf hp
  refine ⟨B,D,p,?_,?_⟩
  · intro l hl u h₁ h₂
    have hh := W.pos.trans_le (W.least hl)
    rw [intervalIntegral.integral_congr (eq.mono (uIcc_subset_Icc
      (show u ∈ Icc (-R) R from ⟨h₁,by linarith⟩) (show u+l ∈ Icc (-R) R from ⟨by linarith,h₂⟩)))]
    exact long_admits (W:=W) h' l hl u h₁ h₂
  intro i j
  rw [intervalIntegral.integral_congr (eq.mono (uIcc_subset_Icc (hx j) (hx i))),hz]

#print axioms Records.enclosed
#print axioms Records.of_smooth
end Gravity.Windows.Widths
