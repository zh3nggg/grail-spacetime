import Gpt.RootRow

/-! The train has a uniform mass bound on arbitrary intervals and
a uniform total variation bound on each interval of length at most one. -/
noncomputable section
namespace Gravity.Grid
open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {K : ℕ} (g : Grid K) (j : Fin K)

def rowCost := (∑' n, g.radius j n) * area

lemma rowCost_nn : 0 ≤ g.rowCost j :=
  mul_nonneg (tsum_nonneg (fun n => (g.radius_pos j n).le)) area_nonneg

lemma row_mass {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, g.row j x) ≤ g.rowCost j := by
  let S := Finset.range (⌊b+4⌋₊+1)
  have he : EqOn (g.row j) (fun x => ∑ n ∈ S, g.wave j n x) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    apply tsum_eq_sum
    intro n hn
    by_contra h
    have hh := (g.wave_pos j h).1
    have he : n ≤ ⌊b+4⌋₊ := Nat.le_floor (by linarith [hx.2])
    exact hn (Finset.mem_range.mpr (by omega))
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finsetSum
    (f:=g.wave j) (fun n _ => (g.wave_smooth j n).continuous.intervalIntegrable a b)]
  calc
    _ ≤ ∑ n ∈ S, g.radius j n * area := Finset.sum_le_sum
      (fun n _ => pulse_mass (g.radius_pos j n) (g.left n j) hab)
    _ ≤ g.rowCost j := by
      rw [← Finset.sum_mul,rowCost]
      exact mul_le_mul_of_nonneg_right
        ((g.radius_sum j).sum_le_tsum S (fun n _ => (g.radius_pos j n).le)) area_nonneg

lemma row_deriv {a x : ℝ} (hx : x ∈ Icc a (a+1)) :
    deriv (g.row j) x = ∑ n ∈ cells a, deriv (g.wave j n) x := by
  rw [(g.local_row j hx).deriv_eq]
  exact (HasDerivAt.fun_sum (A:=g.wave j)
    (A':=fun n => deriv (g.wave j n) x) (u:=cells a)
    (fun n _ => (((g.wave_smooth j n).differentiable (by simp)) x).hasDerivAt)).deriv

lemma row_variation : UnitBudget (fun t => |deriv (g.row j) t|) (13*variation) := by
  intro a b hab hab'
  let F (n : ℕ) (x : ℝ) := |deriv (g.wave j n) x|
  have hc (n : ℕ) : Continuous (F n) :=
    ((g.wave_smooth j n).continuous_deriv (by simp)).abs
  have hh : Continuous (fun x => ∑ n ∈ cells a, F n x) :=
    continuous_finsetSum _ (fun n _ => hc n)
  have hl := ((g.row_smooth j).continuous_deriv (by simp)).abs
  have hle : (∫ t in a..b, |deriv (g.row j) t|) ≤ ∫ t in a..b, ∑ n ∈ cells a, F n t := by
    apply intervalIntegral.integral_mono_on hab (hl.intervalIntegrable a b)
      (hh.intervalIntegrable a b)
    intro x hx
    rw [g.row_deriv j (a:=a) ⟨hx.1,by linarith [hx.2]⟩]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [intervalIntegral.integral_finsetSum
    (f:=F) (fun n _ => (hc n).intervalIntegrable a b)] at hle
  refine hle.trans ?_
  calc
    _ ≤ ∑ _n ∈ cells a, variation := Finset.sum_le_sum
      (fun n _ => pulse_variation (g.radius_pos j n) (g.left n j) hab)
    _ ≤ 13*variation := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cells_size a) variation_nonneg

#print axioms row_mass
#print axioms row_variation
end Gravity.Grid
