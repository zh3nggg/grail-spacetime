import Gpt.RootRowBounds

/-! Superpose the finitely many rows of admissible windows. -/
noncomputable section
namespace Gravity.Grid
open MeasureTheory Set Filter
open scoped ContDiff

variable {K : ℕ} (g : Grid K)

def train (x : ℝ) := ∑ j : Fin K, g.row j x
def price := ∑ j : Fin K, g.rowCost j

lemma price_nn : 0 ≤ g.price := Finset.sum_nonneg fun _ _ => g.rowCost_nn _

lemma train_smooth : ContDiff ℝ ∞ g.train :=
  ContDiff.sum (fun j _ => g.row_smooth j)

lemma train_range (x : ℝ) : 0 ≤ g.train x ∧ g.train x ≤ K*13 := by
  refine ⟨Finset.sum_nonneg fun j _ => (g.row_range j x).1,?_⟩
  have hh : g.train x ≤ ∑ _j : Fin K, (13:ℝ) :=
    Finset.sum_le_sum (fun j _ => (g.row_range j x).2)
  simpa using hh

lemma train_zero {x : ℝ} (hx : x ≤ -4) : g.train x = 0 :=
  Finset.sum_eq_zero fun j _ => g.row_zero j hx

lemma train_covers {x : ℝ} (hx : g.hits x) : 1 ≤ g.train x := by
  obtain ⟨n,j,hx⟩ := hx
  exact (g.row_covers j hx).trans (Finset.single_le_sum (f:=fun i => g.row i x)
    (fun i _ => (g.row_range i x).1) (Finset.mem_univ _))

lemma train_mass {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, g.train x) ≤ g.price := by
  unfold train
  rw [intervalIntegral.integral_finsetSum
    (f:=g.row) (fun j _ => (g.row_smooth j).continuous.intervalIntegrable a b)]
  exact Finset.sum_le_sum (fun j _ => g.row_mass j hab)

lemma train_deriv (x : ℝ) : deriv g.train x = ∑ j, deriv (g.row j) x :=
  (HasDerivAt.fun_sum (A:=g.row) (A':=fun j => deriv (g.row j) x)
    (u:=Finset.univ) (fun j _ => (((g.row_smooth j).differentiable (by simp)) x).hasDerivAt)).deriv

lemma train_variation :
    UnitBudget (fun t => |deriv g.train t|) (K*(13*variation)) := by
  intro a b hab hl
  let F (j : Fin K) (x : ℝ) := |deriv (g.row j) x|
  have hc (j : Fin K) : Continuous (F j) :=
    ((g.row_smooth j).continuous_deriv (by simp)).abs
  have hh : Continuous (fun x => ∑ j, F j x) :=
    continuous_finsetSum _ (fun j _ => hc j)
  have he : (∫ t in a..b, |deriv g.train t|) ≤ ∫ t in a..b, ∑ j, F j t := by
    apply intervalIntegral.integral_mono_on hab
      ((g.train_smooth.continuous_deriv (by simp)).abs.intervalIntegrable a b)
      (hh.intervalIntegrable a b)
    intro x _
    rw [g.train_deriv x]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [intervalIntegral.integral_finsetSum
    (f:=F) (fun j _ => (hc j).intervalIntegrable a b)] at he
  refine he.trans ?_
  have hi : (∑ j, ∫ t in a..b, F j t) ≤ ∑ _j : Fin K, 13*variation :=
    Finset.sum_le_sum fun j _ => g.row_variation j a b hab hl
  simpa using hi

#print axioms train_mass
#print axioms train_variation
end Gravity.Grid
