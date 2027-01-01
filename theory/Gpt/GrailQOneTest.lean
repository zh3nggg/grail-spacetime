import Gpt.GrailQOnePolynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Compact rays at positive times for both signs of a large linear
intercept. Polynomiality of all intercept moments forces their
constant terms to vanish. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

/-- A one-parameter family of tested lines. `m` bounds the polynomial
growth of the absolute integral. `B` bounds the time of flight. -/
structure Panel (f : ℝ → ℝ → ℝ) (M B : ℝ) (m : ℕ) : Prop where
  pos : 0 < M
  width : 1 < B
  cont : ∀ s, Continuous (f s)
  compact : ∀ s, HasCompactSupport (f s)
  time : ∀ s, 1 ≤ |s| → ∀ t, f s t ≠ 0 → |s| ≤ t ∧ t ≤ B * |s|
  mass : ∀ s, 1 ≤ |s| → (∫ t, |f s t|) ≤ M * |s|^m
  poly : ∀ n : ℕ, ∃ P : ℝ[X], P.natDegree ≤ n + m ∧
    ∀ s : ℝ, P.eval s = ∫ t, t^n * f s t

def compress (f : ℝ → ℝ → ℝ) (B : ℝ) (m n : ℕ) (Q : ℝ[X]) (r : ℝ) : ℝ :=
  r^(n+m) * ∫ t, t^n * Q.eval (r*t/B) * f r⁻¹ t

lemma Panel.integrable (h : Panel f M B m) (n : ℕ) (Q : ℝ[X]) (r : ℝ) :
    Integrable (fun t => t^n * Q.eval (r*t/B) * f r⁻¹ t) := by
  apply Continuous.integrable_of_hasCompactSupport _ (h.compact r⁻¹).mul_left
  exact ((continuous_id.pow n).mul (Q.continuous.comp
    ((continuous_const.mul continuous_id).div_const B))).mul (h.cont _)

lemma swap (hr : r ≠ 0) (hp : P.natDegree ≤ n) :
    (P.reflect n).eval r = r^n * P.eval r⁻¹ := by
  let _ : Invertible (r⁻¹) := invertibleOfNonzero (inv_ne_zero hr)
  have he := eval₂_reflect_mul_pow (RingHom.id ℝ) (r⁻¹) n P hp
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at he
  rw [← he, inv_pow, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr), mul_one]

lemma Panel.polynomial (h : Panel f M B m) (n : ℕ) (hq : Q.natDegree ≤ k) :
    ∃ P : ℝ[X], P.natDegree ≤ n + m + k ∧ ∀ r : ℝ, r ≠ 0 →
      P.eval r = compress f B m n Q r := by
  refine induction_with_natDegree_le (fun Q => ∃ P : ℝ[X], P.natDegree ≤ n+m+k ∧
    ∀ r : ℝ, r ≠ 0 → P.eval r = compress f B m n Q r) k ?_ ?_ ?_ Q hq
  · exact ⟨0, by simp, fun r _ => by simp [compress]⟩
  · intro j c _ hj
    obtain ⟨R,hr,he⟩ := h.poly (n+j)
    refine ⟨C (c/B^j) * R.reflect (n+j+m), (natDegree_C_mul_le _ _).trans
      (natDegree_reflect_le.trans (max_le (by omega) (by omega))), ?_⟩
    intro r hr'
    rw [eval_mul, eval_C, swap hr' hr, he, compress]
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    have hi (t : ℝ) : t^n * (c * (r*t/B)^j) * f r⁻¹ t =
        (c/B^j * r^j) * (t^(n+j) * f r⁻¹ t) := by
      rw [div_pow,mul_pow,pow_add]; ring
    simp_rw [hi]
    rw [integral_const_mul,pow_add,pow_add,pow_add]; ring
  · intro Q R _ _ hq hr
    obtain ⟨P,hp,hp'⟩ := hq
    obtain ⟨T,ht,ht'⟩ := hr
    refine ⟨P+T,(natDegree_add_le _ _).trans (max_le hp ht),?_⟩
    intro r hne
    rw [eval_add,hp' r hne,ht' r hne,compress,compress,compress]
    simp only [eval_add,mul_add,add_mul]
    rw [integral_add (h.integrable n Q r) (h.integrable n R r),mul_add]

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

lemma above_scale (hr : r ≠ 0) (hr' : |r| ≤ 1) :
    1 ≤ |r⁻¹| := by
  rw [abs_inv]
  exact one_le_inv₀ (abs_pos.mpr hr) |>.mpr hr'

lemma Panel.band (h : Panel f M B m) (hr : r ≠ 0) (hr' : |r| ≤ 1)
    (ht : f r⁻¹ t ≠ 0) : B⁻¹ ≤ |r| * t/B ∧ |r| * t/B ≤ 1 := by
  obtain ⟨hl,hu⟩ := h.time _ (above_scale hr hr') _ ht
  have hp := abs_pos.mpr hr
  have he : |r| * |r⁻¹| = 1 := by rw [abs_inv,mul_inv_cancel₀ hp.ne']
  have hb : 0 < B := zero_lt_one.trans h.width
  rw [le_div_iff₀ hb, inv_mul_cancel₀ hb.ne',div_le_iff₀ hb,one_mul]
  constructor
  · exact he.symm.le.trans (mul_le_mul_of_nonneg_left hl hp.le)
  · exact (mul_le_mul_of_nonneg_left hu hp.le).trans (by rw [mul_left_comm,he,mul_one])

lemma Panel.cost (h : Panel f M B m) (n : ℕ) {E : ℝ} (he : 0 ≤ E)
    (hr : r ≠ 0) (hr' : |r| ≤ 1)
    (hq : ∀ t, f r⁻¹ t ≠ 0 → |Q.eval (r*t/B)| ≤ E) :
    |compress f B m n Q r| ≤ B^n * M * E := by
  have hs := above_scale hr hr'
  have hb : 0 < B := zero_lt_one.trans h.width
  have hi := ((h.cont r⁻¹).integrable_of_hasCompactSupport (μ := volume)
    (h.compact r⁻¹)).abs
  let A := (B * |r⁻¹|)^n * E
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : ‖∫ t, t^n * Q.eval (r*t/B) * f r⁻¹ t‖ ≤ ∫ t, A * |f r⁻¹ t| := by
    refine norm_integral_le_of_norm_le (hi.const_mul A) ?_
    filter_upwards with t
    by_cases hz : f r⁻¹ t = 0
    · simp [hz]
    obtain ⟨hl,hu⟩ := h.time _ hs _ hz
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg
      ((abs_nonneg _).trans hl)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ ((abs_nonneg _).trans hl) hu _) (hq _ hz)
        (abs_nonneg _) (by positivity)) (abs_nonneg _)
  rw [Real.norm_eq_abs,integral_const_mul] at ht
  rw [compress,abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left (h.mass _ hs) ha)) (by positivity)).trans ?_
  apply le_of_eq
  have hh : |r|^(n+m) * |r⁻¹|^(n+m) = 1 := by
    rw [← mul_pow,abs_inv,mul_inv_cancel₀ (abs_pos.mpr hr).ne',one_pow]
  calc
    _ = (|r|^(n+m) * |r⁻¹|^(n+m)) * (B^n * M * E) := by
      unfold A
      rw [mul_pow,pow_add,pow_add]; ring
    _ = _ := by rw [hh,one_mul]

lemma Panel.minus (h : Panel f M B m) (hr : r ≠ 0) (hp : P.natDegree ≤ n + m)
    (he : ∀ s : ℝ, P.eval s = ∫ t, t^n * f s t) (Q : ℝ[X]) :
    compress f B m n (Q-1) r =
      compress f B m n Q r - (P.reflect (n+m)).eval r := by
  rw [compress,compress,swap hr hp,he,← mul_sub]
  have hi : Integrable (fun t => t^n * f r⁻¹ t) :=
    ((continuous_id.pow n).mul (h.cont _)).integrable_of_hasCompactSupport
      (h.compact _).mul_left
  rw [← integral_sub (h.integrable n Q r) hi]
  simp only [eval_sub,eval_one,mul_sub,mul_one,sub_mul]

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

theorem Panel.unseen (h : Panel f M B m) (n : ℕ) : (∫ t, t^n * f 0 t) = 0 := by
  obtain ⟨P,hp,he⟩ := h.poly n
  have hb : 0 < B := zero_lt_one.trans h.width
  have hu : 0 < B⁻¹ := by positivity
  have hu' : B⁻¹ < 1 := (inv_lt_one₀ hb).mpr h.width
  have hh : (P.reflect (n+m)).coeff (n+m) = 0 := by
    refine paired_vanish hu hu' (natDegree_reflect_le.trans (max_le le_rfl hp))
      (mul_pos (pow_pos hb n) h.pos) ?_
    intro j
    obtain ⟨Q,hq,hq'⟩ := h.polynomial n (cut_order j)
    refine ⟨Q,hq,?_,?_⟩
    · have hcl := isClosed_le Q.continuous.abs
        (continuous_const (y := B^n * M * (cut j).eval B⁻¹))
      intro r hr
      apply closure_minimal _ hcl (show r ∈ closure (Ioc (0:ℝ) 1) by
        rwa [closure_Ioc zero_ne_one])
      intro r hr
      change |Q.eval r| ≤ _
      have hr' : |r| ≤ 1 := by rw [abs_of_pos hr.1]; exact hr.2
      rw [hq' r hr.1.ne']
      apply h.cost _ (cut_pos j hu hu').le hr.1.ne' hr'
      intro t ht
      obtain ⟨h₁,h₂⟩ := h.band hr.1.ne' hr' ht
      rw [abs_of_pos hr.1] at h₁ h₂
      rw [abs_of_nonneg (cut_bound j (hu.le.trans h₁) h₂).1]
      exact cut_anti j hu.le h₁ h₂
    · have hcl := isClosed_le (Q.continuous.sub (P.reflect (n+m)).continuous).abs
        (continuous_const (y := B^n * M * (cut j).eval B⁻¹))
      intro r hr
      apply closure_minimal _ hcl (show r ∈ closure (Ico (-1:ℝ) 0) by
        rwa [closure_Ico (by norm_num : (-1:ℝ) ≠ 0)])
      intro r hr
      change |Q.eval r - _| ≤ _
      have hr' : |r| ≤ 1 := by rw [abs_of_neg hr.2]; linarith [hr.1]
      rw [hq' r hr.2.ne, ← h.minus hr.2.ne hp he]
      apply h.cost _ (cut_pos j hu hu').le hr.2.ne hr'
      intro t ht
      obtain ⟨h₁,h₂⟩ := h.band hr.2.ne hr' ht
      have hy : r*t/B = -(|r| * t/B) := by rw [abs_of_neg hr.2]; ring
      rw [eval_sub,eval_one,hy,cut_reflect,sub_right_comm,sub_self,zero_sub,abs_neg,
        abs_of_nonneg (cut_bound j (hu.le.trans h₁) h₂).1]
      exact cut_anti j hu.le h₁ h₂
  rw [coeff_reflect,revAt_le le_rfl,tsub_self,coeff_zero_eq_eval_zero,he] at hh
  exact hh

end Gravity.QEI.Forward

/-! A differentiable function whose mixed differences of order
`d` vanish is a polynomial of degree strictly below `d`. -/

noncomputable section
namespace Gravity.QEI.Forward

open Polynomial
variable {d : ℕ} {P Q : ℝ[X]} {g : ℝ → ℝ}

lemma primitive (h : Q.degree < ↑d) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ derivative P = Q := by
  by_cases hz : Q = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  have hd := (natDegree_lt_iff_degree_lt hz).mpr h
  refine induction_with_natDegree_le (fun Q => ∃ P : ℝ[X], P.natDegree ≤ d ∧
    derivative P = Q) Q.natDegree ⟨0,by simp,by simp⟩ ?_ ?_ Q le_rfl
  · intro j c _ hj
    refine ⟨C (c/(j+1:ℕ)) * X^(j+1),
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega)),?_⟩
    rw [derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel,← mul_assoc,
      ← map_mul,div_mul_cancel₀ _ (by positivity)]
  · rintro p q _ _ ⟨P,hP,hP'⟩ ⟨Q,hQ,hQ'⟩
    exact ⟨P+Q,(natDegree_add_le _ _).trans (max_le hP hQ),by rw [map_add,hP',hQ']⟩

lemma sample (hp : P.degree < ↑d) (he : ∀ s, P.eval s = g s) (s : ℝ) :
    g s = ∑ i ∈ Finset.range d, g i *
      (Lagrange.basis (Finset.range d) (fun j : ℕ => (j:ℝ)) i).eval s := by
  have hi : Set.InjOn (fun i : ℕ => (i:ℝ)) (Finset.range d) :=
    (Nat.cast_injective (R := ℝ)).injOn
  have hs := Lagrange.eq_interpolate hi (f := P) (by rwa [Finset.card_range])
  have ht := congrArg (Polynomial.eval s) hs
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,he] using ht

lemma by_steps (hf : Differentiable ℝ g)
    (hh : ∀ h : ℝ, ∃ P : ℝ[X], P.degree < ↑d ∧ ∀ s, P.eval s = g (s+h)-g s) :
    ∃ Q : ℝ[X], Q.degree < ↑(d+1:ℕ) ∧ ∀ s, Q.eval s = g s := by
  let L := Lagrange.interpolate (Finset.range d) (fun i => (i:ℝ)) (fun i => deriv g i)
  have hl : L.degree < ↑d := by
    simpa [L] using Lagrange.degree_interpolate_lt (s := Finset.range d)
      (v := fun i : ℕ => (i:ℝ)) (fun i => deriv g i) (Nat.cast_injective (R := ℝ)).injOn
  have hd (s : ℝ) : HasDerivAt g (L.eval s) s := by
    have hu (x : ℝ) : HasDerivAt (fun h => g (x+h)-g x) (deriv g x) 0 :=
      (HasDerivAt.comp_const_add x 0 (by simpa using (hf x).hasDerivAt) (f := g)).sub_const _
    let B (i : ℕ) := (Lagrange.basis (Finset.range d) (fun i => (i:ℝ)) i).eval s
    have he : (fun h => g (s+h)-g s) = fun h =>
        ∑ i ∈ Finset.range d, (g (i+h)-g i) * B i := by
      ext h
      obtain ⟨P,hp,hp'⟩ := hh h
      exact sample hp hp' s
    have ht : HasDerivAt (fun h => g (s+h)-g s) (L.eval s) 0 := by
      rw [he]
      simp only [L,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
      exact HasDerivAt.fun_sum fun i _ => (hu _).mul_const (B i)
    rw [ht.unique (hu s)]
    exact (hf s).hasDerivAt
  obtain ⟨P,hp,hp'⟩ := primitive hl
  have he (s : ℝ) : HasDerivAt (fun x => g x - P.eval x) 0 s := by
    have h' := (hd s).sub (P.hasDerivAt s)
    rw [hp',sub_self] at h'
    exact h'
  refine ⟨P+C (g 0-P.eval 0),?_,?_⟩
  · exact (degree_le_of_natDegree_le ((natDegree_add_le _ _).trans
      (max_le hp (by simp)))).trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  intro s
  rw [eval_add,eval_C]
  have hu := is_const_of_deriv_eq_zero (fun x => (he x).differentiableAt)
    (fun x => (he x).deriv) s 0
  linarith

end Gravity.QEI.Forward
