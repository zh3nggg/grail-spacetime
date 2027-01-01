import Gpt.RootMarkObserv

/-!
Sharp admissible polytope for cumulative readings in vacuum sandwich
waves, normalized at a common vertex. Interior here means the ability to
perturb *each* marked value independently, even if the labels repeat.
The closure statement also works when the polytope has empty interior.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set Marks

variable {ι : Type*} {W : Widths} {α R : ℝ} {X Y : ι → ℝ}

def Stable (W : Widths) (α R : ℝ) (X Y : ι → ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ Z : ι → ℝ, (∀ i, |Z i - Y i| ≤ ε) → W.Records α R X Z

def LimitData (W : Widths) (α R : ℝ) (X Y : ι → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ Z : ι → ℝ, W.Records α R X Z ∧ ∀ i, |Z i - Y i| ≤ ε

theorem Stable.strict (h : W.Stable α R X Y) (ha : 0 < α) (s : W.Survey R X) :
    ∀ i j, i ≠ j → Y i-Y j < W.fare (X i-X j) := by
  classical
  obtain ⟨ε,he,k⟩ := h
  intro i j hij
  let Z := fun i' => Y i' + if i'=i then ε else 0
  have hd (a : ι) : |Z a - Y a| ≤ ε := by
    by_cases hw : a=i
    · simp [Z,hw,abs_of_pos he]
    simp [Z,hw,he.le]
  have hu := (k Z hd).enclosed ha s i j
  simp [Z,hij.symm] at hu
  linarith

theorem LimitData.weak (h : W.LimitData α R X Y) (ha : 0 < α) (s : W.Survey R X) :
    ∀ i j, Y i - Y j ≤ W.fare (X i-X j) := by
  intro i j
  by_contra! h'
  obtain ⟨Z,hz,he⟩ := h ((Y i-Y j - W.fare (X i-X j))/3) (by linarith)
  linarith [hz.enclosed ha s i j,(abs_le.mp (he i)).1,(abs_le.mp (he j)).2]

variable [Finite ι] [Nonempty ι]

theorem stable_iff (ha : 0 < α) (scale : (1+W.e)*α*R^2 < 2) (s : W.Survey R X) :
    W.Stable α R X Y ↔ ∀ i j, i ≠ j → Y i-Y j < W.fare (X i-X j) := by
  refine ⟨fun h => h.strict ha s,fun h => ?_⟩
  have p : OpenPairs W.allLong.tests X Y := by
    intro i j hij
    rw [fare_iff]
    exact not_le.mpr (h i j hij)
  obtain ⟨ε,he,hz⟩ := p.robust
  exact ⟨ε,he,fun Z he' => Records.of_smooth ha s.size scale s.inside (hz Z he')⟩

theorem limit_iff (ha : 0 < α) (scale : (1+W.e)*α*R^2 < 2) (s : W.Survey R X) :
    W.LimitData α R X Y ↔ ∀ i j, Y i-Y j ≤ W.fare (X i-X j) := by
  refine ⟨fun h => h.weak ha s,fun h => ?_⟩
  have p : ClosedPairs W.allLong.tests X Y := by
    intro i j c hc
    exact (h i j).trans ((fare_iff W _ _).mp hc)
  intro ε he
  obtain ⟨Z,hz,hb⟩ := p.approximable ε he
  refine ⟨Z,Records.of_smooth ha s.size scale s.inside hz,fun i => ?_⟩
  exact abs_le.mpr ⟨by linarith [(hb i).1],by linarith [(hb i).2]⟩

#print axioms stable_iff
#print axioms limit_iff
end Gravity.Windows.Widths
