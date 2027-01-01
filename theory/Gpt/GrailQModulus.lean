import Gpt.GrailQSeries

/-!
A genuine continuous, subadditive and nondecreasing modulus on positive
distances separates the liminf and the every-scale criterion. Its graph
touches the square root at infinitely many scales.
-/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}

def grid : ℕ → ℝ
  | 0 => 11
  | i+1 => (grid i)^2

lemma grid_low (i : ℕ) : 11 ≤ grid i := by
  induction i with
  | zero => rw [grid]
  | succ i hi =>
    rw [grid]
    nlinarith

lemma grid_growth : Growth grid := by
  refine ⟨by norm_num [grid],?_⟩
  intro i
  rw [grid]
  nlinarith [grid_low i]

def tooth (R t : ℝ) := min (1/R) (R*|t|)

def modulus (t : ℝ) := sSup (Set.range (fun i => tooth (grid i) t))

lemma tooth_le (hr : 0 < R) (t : ℝ) : tooth R t ≤ √|t| := by
  rcases le_total (1/R) (√|t|) with h|h
  · exact min_le_of_left_le h
  have hh : √|t| * R ≤ 1 := (le_div_iff₀ hr).mp h
  refine min_le_of_right_le ?_
  have he := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg |t|)
  rw [mul_right_comm,← sq,Real.sq_sqrt (abs_nonneg _),one_mul,mul_comm] at he
  exact he

lemma tooth_subadditive (hr : 0 < R) (x y : ℝ) :
    tooth R (x+y) ≤ tooth R x + tooth R y := by
  unfold tooth
  have hx : 0 ≤ min (1/R) (R*|x|) := by positivity
  have hy : 0 ≤ min (1/R) (R*|y|) := by positivity
  rcases le_total (1/R) (R*|x|) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hy)
  rcases le_total (1/R) (R*|y|) with k|k
  · rw [min_eq_left k]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left hx)
  rw [min_eq_right h,min_eq_right k,← mul_add]
  exact min_le_of_right_le (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr.le)

lemma modulus_spec (i : ℕ) (t : ℝ) : tooth (grid i) t ≤ modulus t := by
  apply le_csSup _ (Set.mem_range_self i)
  exact ⟨√|t|,by rintro _ ⟨j,rfl⟩; exact tooth_le (grid_growth.pos _) _⟩

lemma modulus_le {t C : ℝ} (h : ∀ i, tooth (grid i) t ≤ C) : modulus t ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i,rfl⟩
  exact h i

lemma modulus_upper (t : ℝ) : modulus t ≤ √|t| :=
  modulus_le (fun _ => tooth_le (grid_growth.pos _) _)

lemma modulus_nonneg (t : ℝ) : 0 ≤ modulus t := by
  refine le_trans ?_ (modulus_spec 0 t)
  unfold tooth
  have hp := grid_growth.pos 0
  positivity

lemma modulus_mono : MonotoneOn modulus (Ioi 0) := by
  intro x hx y _ hxy
  have hp : 0 < x := hx
  refine modulus_le (fun i => le_trans ?_ (modulus_spec i y))
  unfold tooth
  rw [abs_of_pos hp,abs_of_pos (hp.trans_le hxy)]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hxy (grid_growth.pos _).le)

lemma modulus_subadditive (x y : ℝ) : modulus (x+y) ≤ modulus x + modulus y :=
  modulus_le (fun i => (tooth_subadditive (grid_growth.pos i) x y).trans
    (add_le_add (modulus_spec _ _) (modulus_spec _ _)))

lemma modulus_continuous : UniformContinuous modulus := by
  have hl (x y : ℝ) : modulus x - modulus y ≤ √|x-y| := by
    refine le_trans ?_ (modulus_upper _)
    have he := modulus_subadditive (x-y) y
    rw [sub_add_cancel] at he
    linarith
  rw [Metric.uniformContinuous_iff]
  intro ε he
  refine ⟨ε^2,by positivity,?_⟩
  intro x y hxy
  rw [Real.dist_eq] at hxy ⊢
  have ht := Real.sqrt_lt' he |>.mpr hxy
  rw [abs_lt]
  have hw := hl y x
  rw [abs_sub_comm y x] at hw
  exact ⟨by linarith,(hl _ _).trans_lt ht⟩

lemma modulus_hits (i : ℕ) : Admits modulus κ 1 (grid i) := by
  intro z hz _
  have hp := grid_growth.pos i
  have he : 1/grid i ≤ grid i * |z| := by
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hz),div_le_iff₀ hp]
    linarith only [(div_le_iff₀ (by positivity : 0 < (grid i)^2)).mp hz]
  exact (le_min le_rfl he).trans (modulus_spec i z)

lemma modulus_gap (i : ℕ) : modulus (1/(grid i)^3) ≤ 1/(grid i)^2 := by
  have hp := grid_growth.pos i
  refine modulus_le (fun j => ?_)
  rcases le_or_gt j i with h|h
  · refine min_le_of_right_le ?_
    rw [abs_of_pos (by positivity : 0 < 1/(grid i)^3)]
    refine (mul_le_mul_of_nonneg_right (grid_growth.mono.monotone h)
      (by positivity : 0 ≤ 1/(grid i)^3)).trans ?_
    field_simp
    exact le_rfl
  have he := grid_growth.mono.monotone (show i+1 ≤ j from h)
  rw [grid] at he
  exact min_le_of_left_le (one_div_le_one_div_of_le (by positivity) he)

#print axioms modulus_continuous
#print axioms modulus_hits
#print axioms modulus_gap

end Blocks
end Gravity.QEI

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}

lemma choose_grid (hd : 0 < t) (hd' : 0 < c) :
    ∃ i, 1/(grid i)^2 ≤ t ∧ 1/(grid i)^3 ≤ t ∧
      1/(grid i)^2 ≤ c*√(1/(grid i)^3) := by
  obtain ⟨i,hi⟩ := (grid_growth.tendsto.eventually
    (eventually_ge_atTop (max (1/t) (1/c^2)))).exists
  have hp := grid_growth.pos i
  have hx : 1/t ≤ grid i := (le_max_left _ _).trans hi
  have hy : 1/c^2 ≤ grid i := (le_max_right _ _).trans hi
  have hw : 1/grid i ≤ t := (one_div_le_one_div_of_le (by positivity) hx).trans_eq
    (one_div_one_div _)
  have he (n : ℕ) (hn : 1 ≤ n) : 1/(grid i)^n ≤ t := by
    refine le_trans (one_div_le_one_div_of_le hp ?_) hw
    exact (pow_one (grid i)).symm.le.trans (pow_le_pow_right₀ (grid_growth.one _) hn)
  refine ⟨i,he 2 (by decide),he 3 (by decide),?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [(div_le_iff₀ (by positivity : 0 < c^2)).mp hy]

theorem modulus_thin : Thin modulus := by
  intro c κ hc hk
  obtain ⟨i,_,ht,he⟩ := choose_grid hk hc
  have hp := grid_growth.pos i
  exact ⟨1/(grid i)^3,by positivity,ht,(modulus_gap i).trans he⟩

lemma modulus_exact (h : 0 < κ) :
    ∃ t, 0 < t ∧ t ≤ κ ∧ modulus t = √t := by
  obtain ⟨i,ht,_⟩ := choose_grid h one_pos
  have hp := grid_growth.pos i
  have hx : 0 < 1/(grid i)^2 := by positivity
  refine ⟨_,hx,ht,le_antisymm ?_ ?_⟩
  · have hu := modulus_upper (1/(grid i)^2)
    rw [abs_of_pos hx] at hu
    exact hu
  have he := modulus_hits (κ := κ) i _ le_rfl ht
  exact le_trans (Real.sqrt_le_iff.mpr ⟨by positivity,by rw [div_pow,one_pow]⟩) he

theorem modulus_not_refined : ¬ Refined modulus := by
  intro h
  obtain ⟨r,hr,hf⟩ := h.little_of_mono modulus_mono (1/2) (by norm_num)
  obtain ⟨t,ht,hh,he⟩ := modulus_exact hr
  have hp : 0 < √t := by positivity
  linarith [hf t ht hh]

#print axioms modulus_thin
#print axioms modulus_exact
#print axioms modulus_not_refined

end Blocks
end Gravity.QEI
