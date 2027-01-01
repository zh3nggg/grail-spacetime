import Gpt.RootWindowRange

/-! A calibrated example. The inequalities include both endpoints. -/
noncomputable section
namespace Gravity.Windows.Widths
open Set Parallel MeasureTheory
open scoped Matrix.Norms.Operator

def percent : Widths where
  S := Ici 1
  L := 1
  pos := zero_lt_one
  first := mem_Ici.mpr le_rfl
  least := fun h => mem_Ici.mp h
  e := 1/100
  lo := by norm_num
  hi := by norm_num

theorem example_range (x m : ℝ) (hx : -(21/20) ≤ x) (hx' : x+1/10 ≤ 21/20) :
    (∃ B D, Sandwich (21/20) B D ∧ percent.Admits (21/20) (measured 1 B) ∧
       (∫ y in x..x+1/10, measured 1 B y)/(1/10) = m) ↔
    79/100 ≤ m ∧ m ≤ 121/100 := by
  have he : (∃ B D, Sandwich (21/20) B D ∧ percent.Admits (21/20) (measured 1 B) ∧
       (∫ y in x..x+1/10, measured 1 B y)/(1/10) = m) ↔
      percent.Realizable 1 (21/20) x (1/10) (m*(1/10)) := by
    unfold Realizable
    simp only [div_eq_iff (by norm_num : (1:ℝ)/10 ≠ 0)]
  rw [he,sandwich_iff (by norm_num) (by norm_num [percent]) (by norm_num)
    (by norm_num [percent]) (by norm_num [percent]) hx hx' (by
      change -(21/20) ≤ x-1 ∨ x+1/10+1 ≤ 21/20
      by_cases h : -(21/20) ≤ x-1
      · exact Or.inl h
      · exact Or.inr (by linarith))]
  unfold Allowed percent
  dsimp only
  constructor
  · intro h
    exact ⟨by linarith [h.2.2.1],by linarith [h.2.2.2]⟩
  rintro ⟨l,u⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms example_range
end Gravity.Windows.Widths
