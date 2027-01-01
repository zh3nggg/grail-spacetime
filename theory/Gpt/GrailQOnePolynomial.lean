import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed

/-! Endpoint coefficients controlled by an interval bound and an iterated
polynomial cutoff separating two closed intervals of opposite sign. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter Polynomial
open scoped Topology
variable {d m l : ℕ} {P Q : ℝ[X]} {α M x y : ℝ}

lemma cheb_le (h : l ≤ d) :
    (derivative^[l] (Chebyshev.T ℝ d)).eval 1 ≤ ((d:ℝ)^2)^l := by
  induction l with
  | zero => simp [Chebyshev.T_eval_one]
  | succ l ih =>
    have hld : (l:ℝ) ≤ d := by exact_mod_cast Nat.le_of_succ_le h
    have hl := ih (Nat.le_of_succ_le h)
    have he := Chebyshev.iterate_derivative_T_eval_one_recurrence (R := ℝ) (d : ℤ) l
    push_cast at he
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*l+1 by positivity)
    rw [he, pow_succ _ l]
    calc
      _ ≤ ((d:ℝ)^2 - l^2) * ((d:ℝ)^2)^l := by
        exact mul_le_mul_of_nonneg_left hl (by nlinarith)
      _ ≤ _ := by
        rw [show (2*(l:ℝ)+1) * ((d^2)^l * d^2) = ((2*l+1)*d^2) * (d^2)^l by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (show (0:ℝ) ≤ l by positivity) (sq_nonneg (d:ℝ))]) (by positivity)

lemma endpoint (hl : l ≤ d) (hp : P.natDegree ≤ d) (hm : 0 < M)
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, |P.eval x| ≤ M) :
    |(derivative^[l] P).eval 1| ≤ M * ((d:ℝ)^2)^l := by
  have aux : ∀ R : ℝ[X], R.natDegree ≤ d →
      (∀ x ∈ Icc (-1:ℝ) 1, |R.eval x| ≤ M) →
      (derivative^[l] R).eval 1 ≤ M * ((d:ℝ)^2)^l := by
    intro R hr hb'
    have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := l) (n := d) (P := C M⁻¹ * R) (le_refl 1)
      (degree_le_of_natDegree_le (natDegree_C_mul_le _ _ |>.trans hr)) (by
        intro x hx
        rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hm, inv_mul_le_iff₀ hm, mul_one]
        exact hb' x hx)
    rw [iterate_derivative_C_mul, eval_mul, eval_C] at h
    exact (inv_mul_le_iff₀ hm).mp <| h.trans (cheb_le hl)
  have hn := aux (-P) (by simpa using hp) (fun x hx => by simpa using hb x hx)
  rw [iterate_derivative_neg, eval_neg] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, aux _ hp hb⟩

lemma slope_eval (P : ℝ[X]) (α : ℝ) (l : ℕ) :
    (derivative^[l] (P.comp (C α * (X-1)))).eval 1 =
    α^l * ((l.factorial:ℝ) * P.coeff l) := by
  have aux : derivative^[l] (P.comp (C α * (X-1))) =
      C (α^l) * (derivative^[l] P).comp (C α * (X-1)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp,
          Function.iterate_succ_apply', pow_succ α, map_mul C, mul_assoc]
      simp
  rw [aux, eval_mul, eval_C, eval_comp]
  simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, sub_self, mul_zero,
    ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

lemma coeff_le (hl : l ≤ d) (hp : P.natDegree ≤ d) (hm : 0 < M)
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, |P.eval (α*(x-1))| ≤ M) :
    |α|^l * l.factorial * |P.coeff l| ≤ M * ((d:ℝ)^2)^l := by
  have hd : (P.comp (C α * (X-1))).natDegree ≤ d := by
    refine natDegree_comp_le.trans (le_trans ?_ (show P.natDegree * 1 ≤ d from by simpa using hp))
    exact Nat.mul_le_mul_left _ <| (natDegree_C_mul_le _ _).trans <|
      (natDegree_sub_le _ _).trans (by simp)
  have h := endpoint hl hd hm (fun x hx => by simpa [eval_comp] using hb x hx)
  rw [slope_eval, abs_mul, abs_pow, abs_mul, Nat.abs_cast, ← mul_assoc] at h
  exact h

lemma paired_le (hl : l ≤ d) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hm : 0 < M)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, |Q.eval x| ≤ M)
    (hb : ∀ x ∈ Icc (-1:ℝ) 0, |Q.eval x - P.eval x| ≤ M) :
    (1/2:ℝ)^l * l.factorial * |P.coeff l| ≤ 2 * M * ((d:ℝ)^2)^l := by
  have h₁ := coeff_le (α := -1/2) hl hq hm fun x hx =>
    ha _ (by rcases hx with ⟨h,h'⟩; constructor <;> linarith)
  have h₂ := coeff_le (α := 1/2) hl
    ((natDegree_sub_le Q P).trans (max_le hq hp)) hm fun x hx => by
      rw [eval_sub]
      exact hb _ (by rcases hx with ⟨h,h'⟩; constructor <;> linarith)
  rw [coeff_sub] at h₂
  norm_num at h₁ h₂
  have ht := abs_sub (Q.coeff l) (Q.coeff l - P.coeff l)
  rw [sub_sub_cancel] at ht
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by linarith)

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter Polynomial
open scoped Topology
variable {d m l : ℕ} {P Q : ℝ[X]} {α M x y : ℝ}

def bumpStep (x : ℝ) := x^2 * (3 - 2*x)

def cut : ℕ → ℝ[X]
  | 0 => C (1/2) * (1-X)
  | j+1 => (cut j)^2 * (C 3 - C 2 * cut j)

lemma cut_order (j : ℕ) : (cut j).natDegree ≤ 3^j := by
  induction j with
  | zero =>
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  | succ j ih =>
    rw [cut, pow_succ (3:ℕ)]
    refine natDegree_mul_le.trans ?_
    have h : (C 3 - C 2 * cut j).natDegree ≤ 3^j :=
      (natDegree_sub_le _ _).trans <| max_le (by simp) ((natDegree_C_mul_le _ _).trans ih)
    rw [natDegree_pow]
    omega

lemma bump_order (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    bumpStep x ≤ bumpStep y := by
  have ha : 0 ≤ 3*(y+x)-2*(y^2+x*y+x^2) := by
    nlinarith [sq_nonneg (x-y),
      mul_nonneg hx (sub_nonneg.mpr (hxy.trans hy)),
      mul_nonneg (hx.trans hxy) (sub_nonneg.mpr hy)]
  unfold bumpStep
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) ha]

lemma cut_succ (j : ℕ) (x : ℝ) : (cut (j+1)).eval x = bumpStep ((cut j).eval x) := by
  simp [cut, bumpStep]

lemma cut_reflect (j : ℕ) (x : ℝ) : (cut j).eval (-x) = 1 - (cut j).eval x := by
  induction j with
  | zero => simp [cut]; ring
  | succ j ih => rw [cut_succ, ih, cut_succ]; unfold bumpStep; ring

lemma bump_bound (hx : 0 ≤ x) (hx' : x ≤ 1/2) : 0 ≤ bumpStep x ∧ bumpStep x ≤ x := by
  unfold bumpStep
  have hf : 0 ≤ 3 - 2*x := by linarith
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg hx (show 0 ≤ (1-2*x)*(1-x) from
    mul_nonneg (by linarith) (by linarith))]

lemma cut_bound (j : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ (cut j).eval x ∧ (cut j).eval x ≤ (1-x)/2 := by
  induction j with
  | zero => simp [cut]; constructor <;> linarith
  | succ j ih =>
    rw [cut_succ]
    obtain ⟨ha,hb⟩ := bump_bound ih.1 (by linarith [ih.2])
    exact ⟨ha, hb.trans ih.2⟩

lemma cut_anti (j : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (cut j).eval y ≤ (cut j).eval x := by
  induction j with
  | zero => simp [cut]; linarith
  | succ j ih =>
    rw [cut_succ, cut_succ]
    exact bump_order (cut_bound j (hx.trans hxy) hy).1 ih
      (by linarith [(cut_bound j hx (hxy.trans hy)).2])

lemma cut_pos (j : ℕ) (hx : 0 < x) (hx' : x < 1) : 0 < (cut j).eval x := by
  induction j with
  | zero => simp [cut]; linarith
  | succ j ih =>
    rw [cut_succ, bumpStep]
    have := (cut_bound j hx.le hx'.le).2
    exact mul_pos (by positivity) (by linarith)

lemma cut_limit (hx : 0 < x) (hx' : x < 1) :
    Tendsto (fun j => (cut j).eval x) atTop (𝓝 0) := by
  let a := (1-x)/2
  have ha : a < 1/2 := by unfold a; linarith
  have ht : a * (3 - 2*a) < 1 := by nlinarith
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le ht
  filter_upwards with j
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (cut_pos _ hx hx'),
    abs_of_pos (cut_pos _ hx hx'), cut_succ, bumpStep]
  have h : (cut j).eval x ≤ a := (cut_bound j hx.le hx'.le).2
  have hu : (cut j).eval x * (3 - 2*(cut j).eval x) ≤ a * (3 - 2*a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3 - 2*(a+(cut j).eval x) by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hu (cut_pos j hx hx').le]

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter Polynomial
open scoped Topology
variable {d m l : ℕ} {P Q : ℝ[X]} {α M x y : ℝ}

lemma cut_scaled (hx : 0 < x) (hx' : x < 1) (l : ℕ) :
    Tendsto (fun j => (cut j).eval x * (((l+3^j:ℕ):ℝ)^2)^l) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
  have he := ((cut_limit hx hx').const_mul (3 * ((3:ℝ)^2)^l))
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with j hj
  let e := (cut j).eval x
  have hp : 0 < e := cut_pos _ hx hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos (cut_pos _ hx hx') (by positivity)),
    abs_of_pos (mul_pos (cut_pos _ hx hx') (by positivity)), cut_succ, bumpStep]
  have h : ((l+3^(j+1):ℕ):ℝ) ≤ 3 * ((l+3^j:ℕ):ℝ) := by
    push_cast
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ l by positivity]
  let d := ((l+3^j:ℕ):ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  calc
    _ ≤ (3 * e^2) * ((3*d)^2)^l := by
      exact mul_le_mul (by change e^2*(3-2*e) ≤ 3*e^2; nlinarith [pow_pos hp 3])
        (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) h _) _)
        (by positivity) (by positivity)
    _ = (3 * ((3:ℝ)^2)^l * e) * (e * (d^2)^l) := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hj.le (by positivity)

lemma paired_vanish (hx : 0 < x) (hx' : x < 1)
    (hp : P.natDegree ≤ l) (hm : 0 < M)
    (h : ∀ j : ℕ, ∃ Q : ℝ[X], Q.natDegree ≤ l + 3^j ∧
      (∀ r ∈ Icc (0:ℝ) 1, |Q.eval r| ≤ M * (cut j).eval x) ∧
      (∀ r ∈ Icc (-1:ℝ) 0, |Q.eval r - P.eval r| ≤ M * (cut j).eval x)) :
    P.coeff l = 0 := by
  have ht := (cut_scaled hx hx' l).const_mul (2*M)
  rw [mul_zero] at ht
  have hle : (1/2:ℝ)^l * l.factorial * |P.coeff l| ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
    filter_upwards with j
    obtain ⟨Q,hq,ha,hb⟩ := h j
    have hh := paired_le (Nat.le_add_right _ _) (hp.trans (Nat.le_add_right _ _)) hq
      (mul_pos hm (cut_pos j hx hx')) ha hb
    exact hh.trans (by apply le_of_eq; ring)
  by_contra hn
  have := Nat.factorial_pos l
  exact hle.not_gt (by positivity)

end Gravity.QEI.Forward
