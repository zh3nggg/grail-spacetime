import Gpt.RootFlashSwap

/-!
Second symmetric differences of the light-ray transform along a
transverse direction. The estimate is independent of the transverse
intercept. The proof uses integrable translates instead of taking
any derivatives under the four-dimensional convolution.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
variable {b v a : Space} {s : ℝ}

def diff (g : ℝ → ℝ) (s : ℝ) := g s+g (-s)-(g 0+g 0)

def quad (v b a : Space) (s : ℝ) :=
  exposure ⟪b+s • a,v⟫ (‖b+s • a‖^2)

theorem quad_diff (ha : ⟪a,v⟫ = 0) (b : Space) (s : ℝ) :
    diff (quad v b a) s = (2*‖a‖^2*s^2)/(1-⟪b,v⟫^2) := by
  simp only [diff,quad,inner_add_left,real_inner_smul_left,ha,mul_zero,add_zero,
    square_line,square,exposure,div_eq_mul_inv]
  ring

theorem quad_bound (ha : ⟪a,v⟫ = 0) (hb : |⟪b,v⟫| < 1) :
    2*‖a‖^2 ≤ diff (quad v b a) 1 := by
  have h : 0 < 1-⟪b,v⟫^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪b,v⟫]
  rw [quad_diff ha,one_pow,mul_one,le_div_iff₀ h]
  nlinarith [mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ⟪b,v⟫)]

theorem transverse (ha : ⟪a,v⟫ = 0) (hb : |⟪b,v⟫| < 1/2) (s : ℝ) :
    |⟪b+s • a,v⟫| < 1/2 := by
  rwa [inner_add_left,real_inner_smul_left,ha,mul_zero,add_zero]

namespace Mollifier
variable (K : Mollifier)

def traceFn (v b a : Space) (s : ℝ) := scan (K.avg shifted) v (b+s • a)

def integrand (v b a : Space) (s : ℝ) (q : Event) :=
  K.k q * quad v (impact v b q) a s

theorem representation (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0) (hb : |⟪b,v⟫| < 1/2) (s : ℝ) :
    Integrable (K.integrand v b a s) ∧ K.traceFn v b a s = ∫ q, K.integrand v b a s q := by
  have ht := (K.transfer shifted_input (stable_null hv (transverse ha hb s))).2
  have he : K.integrand v b a s = fun q => K.k q * scan shifted v (impact v (b+s • a) q) := by
    funext q
    unfold integrand
    by_cases hk : K.k q = 0
    · simp [hk]
    have hi : |⟪impact v (b+s • a) q,v⟫| < 1 :=
      (inner_impact hv (K.domain q hk) _).trans_lt (by linarith [transverse ha hb s])
    have e : impact v (b+s • a) q = impact v b q + s • a := by unfold impact; abel
    rw [scan,(raw_null hv hi).2,e]
    rfl
  rw [he]
  exact ht

def secondTerm (v b a : Space) (s : ℝ) (q : Event) :=
  K.k q * diff (quad v (impact v b q) a) s

theorem differences (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0) (hb : |⟪b,v⟫| < 1/2) (s : ℝ) :
    Integrable (K.secondTerm v b a s) ∧
    diff (K.traceFn v b a) s = ∫ q, K.secondTerm v b a s q := by
  let g := K.integrand v b a
  have I (r : ℝ) : Integrable (g r) := (K.representation hv ha hb r).1
  have h (r : ℝ) : K.traceFn v b a r = ∫ q, g r q := (K.representation hv ha hb r).2
  have eq : K.secondTerm v b a s =
      fun q => (g s q + g (-s) q) - (g 0 q + g 0 q) := by
    funext q
    simp only [secondTerm,diff,g,integrand,mul_add,mul_sub]
  rw [eq]
  refine ⟨((I s).add (I (-s))).sub ((I 0).add (I 0)),?_⟩
  have J (r : ℝ) : Integrable (fun q => g r q + g (-r) q) := (I r).add (I (-r))
  have Z : Integrable (fun q => g 0 q + g 0 q) := (I 0).add (I 0)
  rw [integral_sub (J s) Z,integral_add (I s) (I (-s)),
    integral_add (I 0) (I 0),diff,h,h,h]

theorem curvature (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0) (hb : |⟪b,v⟫| < 1/2) :
    2*‖a‖^2 ≤ diff (K.traceFn v b a) 1 ∧
    ∀ s, diff (K.traceFn v b a) s = s^2 * diff (K.traceFn v b a) 1 := by
  obtain ⟨h,e⟩ := K.differences hv ha hb 1
  rw [e]
  constructor
  · have eq : 2*‖a‖^2 = ∫ q, K.k q * (2*‖a‖^2) := by
      rw [integral_mul_const,K.unit,one_mul]
    rw [eq]
    apply integral_mono (K.integrable.mul_const _) h
    intro q
    by_cases hk : K.k q = 0
    · simp [secondTerm,hk]
    exact mul_le_mul_of_nonneg_left (quad_bound ha
      ((inner_impact hv (K.domain q hk) b).trans_lt (by linarith))) (K.nonneg q)
  intro s
  rw [(K.differences hv ha hb s).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [secondTerm,quad_diff ha]
  ring

#print axioms curvature
end Mollifier
end Gravity.Flash
