import Gpt.GrailQBorderSites

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

def mass (S : Tensor) (p : Chart) := ∑ i, ∑ j, |elt S i j p|
def point (S : Tensor) (p : Chart) :=
  (p.1⁻¹ • p.2, (mass S p)⁻¹ • S (flat p))

lemma mass_cont (h : C1 S) : Continuous (mass S) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (Gap.reg h i j).continuous.abs

lemma point_meas (h : C1 S) : Measurable (point S) := by
  have he : Continuous (fun p : Chart => S (flat p)) :=
    continuous_pi fun i => continuous_pi fun j => (Gap.reg h i j).continuous
  exact (measurable_fst.inv.smul measurable_snd).prodMk ((mass_cont h).measurable.inv.smul he.measurable)

lemma mass_nonneg (S : Tensor) (p : Chart) : 0 ≤ mass S p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma mass_bound (S : Tensor) (p : Chart) (i j : Fin 4) :
    |S (flat p) i j| ≤ mass S p := by
  exact (Finset.single_le_sum (f:=fun k => |elt S i k p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun i => ∑ j, |elt S i j p|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma active (hh : S (flat p) ≠ 0) : 0 < mass S p := by
  by_contra! h
  apply hh
  ext i j
  exact abs_nonpos_iff.mp ((mass_bound _ _ _ _).trans h)

lemma mass_size (S : Tensor) (p : Chart) : mass S p = size S 0 p := by
  have he : chart p.2 0 p.1 = flat p := by
    ext i
    cases i using Fin.cases <;> simp [chart]
  simp [mass,size,elt,he]

lemma embedded (ht : p.1 ≠ 0) : p = p.1 • ((1,p.1⁻¹ • p.2) : Chart) := by
  exact Prod.ext (by simp) (by simp [smul_inv_smul₀ ht])

lemma rescaled (D : Chart →L[ℝ] Vel) (ht : p.1 ≠ 0) :
    D p = p.1 • D (1,p.1⁻¹ • p.2) :=
  (congrArg D (embedded ht)).trans (map_smul D _ _)

namespace Lab
variable (A : Lab S v)

lemma membership (ht : A.N ≤ |p.1|) (hh : S (flat p) ≠ 0) : point S p ∈ A.sites := by
  have hb := A.hn.trans ht
  have hx := zero_lt_one.trans_le hb
  have hy := abs_pos.mp hx
  refine ⟨?_,?_,?_,?_⟩
  · have he := A.out _ hh
    change norm3 p.2 ≤ A.c*|p.1|+A.L at he
    apply (norm3_sup _).trans
    change norm3 (p.1⁻¹ • p.2) ≤ A.c+A.L
    rw [norm3_mul, abs_inv, inv_mul_le_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right hb A.hl]
  · have hm := active hh
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    simp only [point,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hm]
    rw [inv_mul_le_iff₀ hm,mul_one]
    exact mass_bound _ _ _ _
  · intro i j
    simp only [point,Pi.smul_apply,A.sy (flat p) i j]
  · by_contra! hq
    have hu := A.empty _ hq _ ht
    simp only [point,smul_inv_smul₀ hy] at hu
    exact hh hu

def pull (f : C(A.Points,ℝ)) (z : Vel × Form) := by
  classical
  exact if hz : z ∈ A.sites then f ⟨z,hz⟩ else 0

lemma pull_meas (f : C(A.Points,ℝ)) : Measurable (A.pull f) := by
  classical
  exact f.continuous.measurable.dite (measurable_const (a:= (0:ℝ))) A.compact.measurableSet

lemma pull_mem (f : C(A.Points,ℝ)) {z : Vel × Form} (hz : z ∈ A.sites) :
    A.pull f z = f ⟨z,hz⟩ := by simp [pull,hz]

lemma pull_bound (f : C(A.Points,ℝ)) (z : Vel × Form) : |A.pull f z| ≤ ‖f‖ := by
  by_cases hz : z ∈ A.sites
  · rw [A.pull_mem f hz,←Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _
  simp [pull,hz]

end Lab
end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

def tab (S : Tensor) (l r : ℝ) := account S 0 (exp (r-l)) (exp l)

lemma tab_in (ht : p.1 ∈ bracket l r) (S : Tensor) : tab S l r p = mass S p := by
  rw [tab,account,indicator_of_mem (show p ∈ zone (exp (r-l)) (exp l) ×ˢ (univ : Set Vel)
    from ⟨ht,mem_univ _⟩),mass_size]

lemma tab_zero (ht : p.1 ∉ bracket l r) (S : Tensor) : tab S l r p = 0 := by
  rw [tab,account,indicator_of_notMem]
  exact fun h => ht h.1

lemma tab_nonneg (S : Tensor) (l r : ℝ) (p : Chart) : 0 ≤ tab S l r p := by
  by_cases ht : p.1 ∈ bracket l r
  · rw [tab_in ht];exact mass_nonneg _ _
  rw [tab_zero ht]

lemma step_support (hl : l ≤ r) (ht : step l r (t^2) ≠ 0) :
    t ∈ bracket (l-1) r := by
  rw [mem_bracket]
  constructor
  · by_contra! h
    exact ht (early hl (by simpa using (pow_le_pow_left₀ (abs_nonneg t) h.le 2))).1
  by_contra! h
  exact ht (late hl (by simpa using (pow_le_pow_left₀ (Real.exp_pos r).le h.le 2))).1

lemma step_during (hl : l ≤ r) (ht : step l r (t^2) ≠ 0) (hk : 1 ≤ K) :
    t ∈ bracket (l-K) (r+K) := by
  obtain ⟨ha,hb⟩ := mem_bracket.mp (step_support hl ht)
  exact mem_bracket.mpr
    ⟨(Real.exp_le_exp.mpr (by linarith)).trans ha,hb.trans (Real.exp_le_exp.mpr (by linarith))⟩

namespace Lab
variable (A : Lab S v)

include A in
lemma tab_int (l r : ℝ) : Integrable (tab S l r) :=
  account_int A.reg A.out A.hp 0 _ _

include A in
lemma tab_paid (l r : ℝ) : (∫ p, tab S l r p) = cost S l r := by
  rw [cost,←ledger_total A.reg A.out A.hp 0]
  exact integral_prod_symm _ (A.tab_int l r)

def test (f : C(A.Points,ℝ)) (l r : ℝ) (p : Chart) :=
  step l r (p.1^2) * mass S p * A.pull f (point S p)

lemma test_bound {K : ℝ} (hk : 1 ≤ K) (f : C(A.Points,ℝ)) (hl : l ≤ r) (p : Chart) :
    ‖A.test f l r p‖ ≤ tab S (l-K) (r+K) p * ‖f‖ := by
  rw [test,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (step_bounds hl _).1,
    abs_of_nonneg (mass_nonneg _ _)]
  by_cases ht : step l r (p.1^2) = 0
  · rw [ht,zero_mul,zero_mul]
    exact mul_nonneg (tab_nonneg _ _ _ _) (norm_nonneg _)
  rw [tab_in (step_during hl ht hk)]
  exact mul_le_mul (mul_le_of_le_one_left (mass_nonneg _ _) (step_bounds hl _).2)
    (A.pull_bound _ _) (abs_nonneg _) (mass_nonneg _ _)

lemma test_int (f : C(A.Points,ℝ)) (hl : l ≤ r) : Integrable (A.test f l r) := by
  apply ((A.tab_int (l-1) (r+1)).mul_const ‖f‖).mono'
  · exact ((((step_reg hl).continuous.comp
      (continuous_fst.pow 2)).mul (mass_cont A.reg)).measurable.mul
        ((A.pull_meas f).comp (point_meas A.reg))).aestronglyMeasurable
  exact Eventually.of_forall (A.test_bound le_rfl f hl)

lemma test_sum (f g : C(A.Points,ℝ)) (hl : l ≤ r) :
    (∫ p, A.test (f+g) l r p) = (∫ p, A.test f l r p)+(∫ p, A.test g l r p) := by
  rw [←integral_add (A.test_int f hl) (A.test_int g hl)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hz : point S p ∈ A.sites <;> simp [test,pull,hz,mul_add]

lemma test_scale (f : C(A.Points,ℝ)) (l r x : ℝ) :
    (∫ p, A.test (x • f) l r p) = x * (∫ p, A.test f l r p) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hz : point S p ∈ A.sites <;> simp [test,pull,hz,mul_left_comm x]

end Lab
end Gravity.QEI.Border
