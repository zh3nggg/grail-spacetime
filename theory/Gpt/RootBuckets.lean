import Gpt.RootGrid

/-!
Partition marked points in a unit cell by how much negative variation
has been spent before reaching them. Filling gaps in a bucket then
costs at most half the threshold. No bound on positive variation enters.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set

def Downslope (F W : ℝ → ℝ) : Prop :=
  ∀ x y, x ≤ y → F x - F y ≤ ∫ t in x..y, W t

theorem bounded_grid {F W : ℝ → ℝ} {a c C : ℝ} (hf : Continuous F)
    (hw : Continuous W) (hn : ∀ t, 0 ≤ W t)
    (hb : UnitBudget W C) (hdec : Downslope F W)
    (hc : 0 < c) (hm : volume {x | a ≤ x ∧ c ≤ F x} ≠ ⊤) :
    ∃ (K : ℕ) (g : Grid K), ∀ x : ℝ, 0 ≤ x → a ≤ x → 2*c ≤ F x → g.hits x := by
  let V (n : ℕ) (x : ℝ) := ∫ t in (n:ℝ)..x, W t
  obtain ⟨K,hK⟩ := exists_nat_gt (C / c)
  let S (n : ℕ) (j : Fin K) := Icc (n:ℝ) (n+1) ∩
    ({x : ℝ | a ≤ x ∧ 2*c ≤ F x} ∩
      (V n ⁻¹' Icc ((j.val:ℝ)*c) ((j.val:ℝ)*c+c)))
  have hs : ∀ n j, IsClosed (S n j) := by
    intro n j
    exact isClosed_Icc.inter ((isClosed_Ici.inter (isClosed_le continuous_const hf)).inter
      (isClosed_Icc.preimage (primitive_cont hw n)))
  have sub : ∀ n j, S n j ⊆ Icc (n:ℝ) (n+1) := fun _ _ => inter_subset_left
  have bridge : ∀ n j, ∀ x ∈ S n j, ∀ y ∈ S n j, Ioo x y ⊆ {t | a ≤ t ∧ c ≤ F t} := by
    rintro n j x ⟨_,⟨hx,hx'⟩,hxv⟩ y ⟨_,_,hyv⟩ t ⟨ht,ht'⟩
    have vx : (j.val:ℝ)*c ≤ ∫ s in (n:ℝ)..x, W s := hxv.1
    have vy : (∫ s in (n:ℝ)..y, W s) ≤ (j.val:ℝ)*c+c := hyv.2
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable (n:ℝ) x (μ:=volume)) (hw.intervalIntegrable x t)
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable (n:ℝ) t (μ:=volume)) (hw.intervalIntegrable t y)
    have h₃ := intervalIntegral.integral_nonneg (μ:=volume) ht'.le (fun z _ => hn z)
    exact ⟨hx.trans ht.le, by linarith [hdec x t ht.le]⟩
  obtain ⟨g,hg⟩ := grid_envelope hm S hs sub bridge
  refine ⟨K,g,?_⟩
  intro x hx ha hhigh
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
  exact hg n j x ⟨⟨hl,hu.le⟩,⟨ha,hhigh⟩,h1, by change V n x ≤ _; linarith⟩

#print axioms bounded_grid
end Gravity
