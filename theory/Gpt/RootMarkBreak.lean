import Gpt.RootMarkPin

/-! Any missing label separates the end pins. -/
noncomputable section
namespace Gravity.Windows.Widths.Chain
open Set
open Triple (observation)
variable {N i j k : ℕ} {u v t z : ℝ}

def slope (k i : ℕ) := if i<k then 1+observation.e else 1-observation.e

theorem slope_range (k i : ℕ) : observation.Slopes (slope k i) := by
  unfold slope
  split <;> norm_num [Slopes,observation]

theorem wide (ht : 1 ≤ t)
    (lo : (1-observation.e)*t ≤ z) (hi : z ≤ (1+observation.e)*t)
    (p : z = (1-observation.e)*t → v = u ∧ (1 < t → v = 1-observation.e))
    (q : z = (1+observation.e)*t → v = u ∧ (1 < t → v = 1+observation.e)) :
    observation.Contacts t z v u := by
  have hn : ¬ t < observation.L := not_lt.mpr ht
  exact ⟨by norm_num [observation] at lo;linarith,fun h => False.elim (hn h),
    fun h => False.elim (hn h),fun h => False.elim (hn h),fun _ => ⟨lo,hi⟩,fun _ => p,fun _ => q⟩

theorem Edge.inner (h : 0 < i) (hj : i+1<N) (v : ℝ) : Edge N i (i+1) v v := by
  obtain ⟨hl,hy⟩ := step h hj
  unfold Edge
  rw [hl]
  rcases hy with he|he <;> rw [he] <;> apply wide le_rfl <;> norm_num [observation]

theorem Edge.first (h : 2 ≤ N) : Edge N 0 1 (1+observation.e) (1+observation.e) := by
  obtain ⟨hl,hy⟩ := start h
  unfold Edge
  rw [hl,hy]
  apply wide <;> norm_num [observation]

theorem Edge.last (h : 2 ≤ N) (he : N%2 = 0) :
    Edge N (N-1) N (1-observation.e) (1-observation.e) := by
  obtain ⟨hl,hy⟩ := finish h he
  unfold Edge
  rw [hl,hy]
  apply wide <;> norm_num [observation]

theorem Edge.jump (h : i+2 ≤ j) (hj : j ≤ N) (u v : ℝ) : Edge N i j u v := by
  obtain ⟨lo,hi⟩ := remote h hj
  exact wide (spacing (by omega) hj) lo.le hi.le (fun e => False.elim (lo.ne' e))
    (fun e => False.elim (hi.ne e))

theorem after_cut (h : 2 ≤ N) (he : N%2 = 0) (hk : k≤N)
    (hi : i < j) (hj : j ≤ N) (h₁ : i ≠ k) (h₂ : j ≠ k) :
    Edge N i j (slope k i) (slope k j) := by
  by_cases hu : i+2 ≤ j
  · exact Edge.jump hu hj _ _
  have hx : j=i+1 := by omega
  by_cases h0 : i=0
  · subst i
    have hh : j=1 := by omega
    subst j
    rw [slope,slope,ite_eq_left (show 0<k by omega),ite_eq_left (show 1<k by omega)]
    exact Edge.first h
  by_cases hn : j=N
  · rw [hn]
    have hh : i=N-1 := by omega
    rw [slope,slope,ite_eq_right (show ¬i<k by omega),ite_eq_right (not_lt.mpr hk),hh]
    exact Edge.last h he
  have hs : slope k j = slope k i := by unfold slope;split_ifs <;> first | rfl | omega
  rw [hs,hx]
  exact Edge.inner (by omega) (by omega) _

#print axioms after_cut
end Gravity.Windows.Widths.Chain
