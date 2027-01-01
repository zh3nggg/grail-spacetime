import Gpt.RootDichotomy

/-!
Sample dilation by a one-sided variation budget. No topological or
measurability hypotheses on either the endpoint relation or the set A
are needed in the protected-set lemma.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set

def reach (W : ℝ → ℝ) (d x y : ℝ) := x < y ∧ (∫ t in x..y, W t) < d

def protectedSet (W : ℝ → ℝ) (A : Set ℝ) (d : ℝ) :=
  {x : ℝ | ∀ y, x < y → (∫ t in x..y, W t) < d → y ∈ A}

theorem protected_closed {W : ℝ → ℝ} (hw : Continuous W) (A : Set ℝ) (d : ℝ) :
    IsClosed (protectedSet W A d) := by
  have he : protectedSet W A d =
      ⋂ y : ℝ, {x : ℝ | x < y → (∫ t in x..y, W t) < d → y ∈ A} := by
    ext x
    simp only [protectedSet,mem_ofPred_eq,mem_iInter]
  rw [he]
  refine isClosed_iInter ?_
  intro y
  by_cases hy : y ∈ A
  · simp [hy]
  have hc : Continuous (fun x => ∫ t in x..y, W t) := by
    have h : (fun x => ∫ t in x..y, W t) = (fun x => -(∫ t in y..x, W t)) := by
      funext x
      rw [intervalIntegral.integral_symm]
    rw [h]
    exact (primitive_cont hw y).neg
  have eq : {x : ℝ | x < y → (∫ t in x..y, W t) < d → y ∈ A} =
      Ici y ∪ {x : ℝ | d ≤ ∫ t in x..y, W t} := by
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_Ici,hy,imp_false,not_lt]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun h' => h (lt_of_not_ge h'),
      fun h h' => h.resolve_left h'.not_ge⟩
  rw [eq]
  exact isClosed_Ici.union (isClosed_le continuous_const hc)

theorem protected_grid {A : Set ℝ} {W : ℝ → ℝ} {C c : ℝ}
    (hw : Continuous W) (hn : ∀ t, 0 ≤ W t)
    (hb : UnitBudget W C) (hc : 0 < c) (hm : volume A ≠ ⊤) :
    ∃ (K : ℕ) (g : Grid K), ∀ x : ℝ, 0 ≤ x → x ∈ protectedSet W A (2*c) → g.hits x := by
  let V (n : ℕ) (x : ℝ) := ∫ t in (n:ℝ)..x, W t
  obtain ⟨K,hK⟩ := exists_nat_gt (C / c)
  let S (n : ℕ) (j : Fin K) := Icc (n:ℝ) (n+1) ∩
    (protectedSet W A (2*c) ∩
      (V n ⁻¹' Icc ((j.val:ℝ)*c) ((j.val:ℝ)*c+c)))
  have hs : ∀ n j, IsClosed (S n j) := by
    intro n j
    exact isClosed_Icc.inter ((protected_closed hw _ _).inter
      (isClosed_Icc.preimage (primitive_cont hw n)))
  have sub : ∀ n j, S n j ⊆ Icc (n:ℝ) (n+1) := fun _ _ => inter_subset_left
  have bridge : ∀ n j, ∀ x ∈ S n j, ∀ y ∈ S n j, Ioo x y ⊆ A := by
    rintro n j x ⟨_,hx,hxv⟩ y ⟨_,_,hyv⟩ t ⟨ht,ht'⟩
    have vx : (j.val:ℝ)*c ≤ ∫ s in (n:ℝ)..x, W s := hxv.1
    have vy : (∫ s in (n:ℝ)..y, W s) ≤ (j.val:ℝ)*c+c := hyv.2
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable (n:ℝ) x (μ:=volume)) (hw.intervalIntegrable x t)
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable (n:ℝ) t (μ:=volume)) (hw.intervalIntegrable t y)
    have h₃ := intervalIntegral.integral_nonneg (μ:=volume) ht'.le (fun z _ => hn z)
    exact hx t ht (by linarith)
  obtain ⟨g,hg⟩ := grid_envelope hm S hs sub bridge
  refine ⟨K,g,?_⟩
  intro x hx hhigh
  let n := ⌊x⌋₊
  have hl : (n:ℝ) ≤ x := Nat.floor_le hx
  have hu : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : 0 ≤ V n x := intervalIntegral.integral_nonneg hl (fun t _ => hn t)
  have hc' : V n x ≤ C := hb n x hl (by linarith)
  have hp := div_nonneg hv hc.le
  let j : Fin K := ⟨⌊V n x / c⌋₊,(Nat.floor_lt hp).mpr
    (lt_of_le_of_lt (div_le_div_of_nonneg_right hc' hc.le) hK)⟩
  have h1 : (j.val:ℝ) * c ≤ V n x := (le_div_iff₀ hc).mp (Nat.floor_le hp)
  have h2 : V n x < ((j.val:ℝ)+1)*c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
  exact hg n j x ⟨⟨hl,hu.le⟩,hhigh,h1, by change V n x ≤ _; linarith⟩

#print axioms protected_grid
end Gravity
