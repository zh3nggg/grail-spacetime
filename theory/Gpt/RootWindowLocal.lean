import Gpt.RootWindowRealize

/-!
Windows are recorded only when they fit in the slab. The target may
touch either boundary. It suffices that a length L is available beside
it on at least one side. A slab of length 2L+t works at every location.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Parallel Matrix Set Plane MeasureTheory intervalIntegral
open scoped Matrix.Norms.Operator ContDiff

def Admits (W : Widths) (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ h ∈ W.S, ∀ x, -R ≤ x → x+h ≤ R →
    |(∫ y in x..x+h, f y)-h| ≤ W.e*h

variable {W : Widths} {α R a b t x : ℝ} {D B : ℝ → Mat 2} {f : ℝ → ℝ}

theorem long_admits (g : W.allLong.Reads f) : W.Admits R f := by
  intro h hm x _ _
  exact g.2.2 h (mem_Ici.mpr (W.least hm)) x

theorem Admits.segment (g : W.Admits R f) (ha : -R ≤ a) (hb : b ≤ R)
    {h : ℝ} (hm : h ∈ W.S) (eq : b = a+h) :
    (1-W.e)*h ≤ (∫ y in a..b,f y) ∧ (∫ y in a..b,f y) ≤ (1+W.e)*h := by
  subst b
  obtain ⟨hl,hu⟩ := abs_le.mp (g h hm a ha hb)
  constructor <;> linarith

theorem bounds (g : W.Admits R f) (hf : ContinuousOn f (Icc (-R) R))
    (hp : ∀ s ∈ Icc (-R) R, 0 ≤ f s) (ht : 0 < t) (hs : t < W.L)
    (hm : W.L+t ∈ W.S) (ha : -R ≤ x) (hb : x+t ≤ R)
    (side : -R ≤ x-W.L ∨ x+t+W.L ≤ R) :
    max 0 ((1-W.e)*t-2*W.e*W.L) ≤ (∫ y in x..x+t,f y) ∧
      (∫ y in x..x+t,f y) ≤ W.leftPrice t := by
  have int {a b : ℝ} (hl : -R ≤ a) (hm : a ≤ b) (hu : b ≤ R) :
      IntervalIntegrable f volume a b :=
    (hf.mono (Icc_subset_Icc hl hu)).intervalIntegrable_of_Icc hm
  have pos {a b : ℝ} (hl : -R ≤ a) (hm : a ≤ b) (hu : b ≤ R) :
      0 ≤ ∫ y in a..b, f y :=
    integral_nonneg hm (fun s he => hp s (Icc_subset_Icc hl hu he))
  have p := pos ha (by linarith : x ≤ x+t) hb
  have i := int ha (by linarith : x ≤ x+t) hb
  unfold leftPrice
  rcases side with hl|hr
  · have far := g.segment hl hb hm (by ring)
    have near := g.segment hl (by linarith : x ≤ R) W.first (by ring)
    have split := integral_add_adjacent_intervals
      (int hl (by linarith [W.pos] : x-W.L ≤ x) (by linarith)) i
    have cap := (g.segment (by linarith : -R ≤ x+t-W.L) hb W.first (by ring)).2
    have split' := integral_add_adjacent_intervals
      (int (by linarith : -R ≤ x+t-W.L) (by linarith : x+t-W.L ≤ x) (by linarith)) i
    have p' := pos (by linarith : -R ≤ x+t-W.L) (by linarith : x+t-W.L ≤ x) (by linarith)
    exact ⟨max_le p (by linarith [far.1,near.2]),
      le_min (by linarith) (by linarith [far.2,near.1])⟩
  · have far := g.segment ha hr hm (by ring)
    have near := g.segment (by linarith : -R ≤ x+t) hr W.first rfl
    have split := integral_add_adjacent_intervals i
      (int (by linarith) (by linarith [W.pos] : x+t ≤ x+t+W.L) hr)
    have cap := (g.segment ha (by linarith : x+W.L ≤ R) W.first rfl).2
    have split' := integral_add_adjacent_intervals i
      (int (by linarith) (by linarith : x+t ≤ x+W.L) (by linarith))
    have p' := pos (by linarith) (by linarith : x+t ≤ x+W.L) (by linarith)
    exact ⟨max_le p (by linarith [far.1,near.2]),
      le_min (by linarith) (by linarith [far.2,near.1])⟩

theorem measured_bounds (s : VacuumSlab R B D) (hα : 0 < α) (g : W.Admits R (measured α B))
    (ht : 0 < t) (hs : t < W.L) (hm : W.L+t ∈ W.S)
    (ha : -R ≤ x) (hb : x+t ≤ R) (size : 2*W.L+t ≤ 2*R) :
    max 0 ((1-W.e)*t-2*W.e*W.L) ≤ (∫ y in x..x+t,measured α B y) ∧
      (∫ y in x..x+t,measured α B y) ≤ W.leftPrice t := by
  apply bounds g (s.power_cont.div_const α) (fun _ hz => div_nonneg (s.nonneg hz) hα.le)
    ht hs hm ha hb
  by_cases h : -R ≤ x-W.L
  · exact Or.inl h
  · exact Or.inr (by linarith)

#print axioms bounds
#print axioms measured_bounds
end Gravity.Windows.Widths
