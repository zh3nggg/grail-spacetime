import Gpt.GrailQTheorem
import Mathlib.MeasureTheory.Group.Integral

/-! Translate and dilate compact tests from proper time to the chosen
affine coordinate. Both Jacobian factors are explicit. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
variable {T : Profile} {s : ℝ}

def move (a : ℝ) (g : ℝ → ℝ) (u : ℝ) := g (-a+u)

lemma Test.move_test (hg : Test g) (a : ℝ) : Test (move a g) := by
  refine ⟨hg.smooth.comp (contDiff_const.add contDiff_id),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (hg.compact.image (show Continuous (fun t : ℝ => a+t) by fun_prop))
  intro x hx
  exact ⟨-a+x,subset_tsupport _ hx,add_neg_cancel_left _ _⟩

lemma Test.move_deriv (hg : Test g) (a : ℝ) :
    deriv (move a g) = move a (deriv g) := by
  funext u
  have hh : HasDerivAt (fun x : ℝ => -a+x) 1 u := (hasDerivAt_id' u).const_add (-a)
  have he := ((hg.smooth.differentiable (by simp) _).hasDerivAt).comp u hh
  rw [mul_one] at he
  exact he.deriv

lemma Test.move_penalty (hg : Test g) (a : ℝ) : penalty (move a g) = penalty g := by
  unfold penalty
  rw [hg.move_deriv,hg.next.move_deriv]
  exact integral_add_left_eq_self (fun u => (deriv (deriv g) u)^2) (-a)

lemma recenter (f : ℝ → ℝ) (a : ℝ) (hs : 0 < s) :
    (∫ x, f x) = s * ∫ t, f (a+s*t) := by
  have hh := Measure.integral_comp_mul_left (fun x => f (a+x)) s
  rw [integral_add_left_eq_self f a,abs_of_pos (by positivity : 0 < s⁻¹),smul_eq_mul] at hh
  rw [hh,mul_inv_cancel_left₀ hs.ne']

def reading (T : Profile) (u v s t : ℝ) (g : ℝ → ℝ) :=
  ∫ τ, T (u+s*τ) (v+t*τ)*(g τ)^2

theorem affine_sample (u v t : ℝ) (hs : 0 < s) :
    sample T (v-t/s*u) (t/s) (move u (dilate s g)) = s * reading T u v s t g := by
  unfold sample reading
  rw [recenter _ u hs]
  apply congrArg (fun x : ℝ => s*x)
  apply integral_congr_ae
  filter_upwards with τ
  rw [move,neg_add_cancel_left,dilate,inv_mul_cancel_left₀ hs.ne',
    show v-t/s*u + t/s*(u+s*τ) = v+t*τ by field_simp; ring]

theorem Timelike.proper (h : Timelike K T) (hg : Test g)
    (u v : ℝ) (hs : 0 < s) (ht : 0 < t) :
    -(K/(s^3*t))*penalty g ≤ reading T u v s t g := by
  have hd := hg.dilate_test hs
  have he := h (v-t/s*u) (t/s) (by positivity) _ (hd.move_test u)
  rw [hd.move_penalty,hg.dilate_penalty hs,affine_sample u v t hs] at he
  apply le_of_mul_le_mul_left _ hs
  exact le_trans (le_of_eq (by field_simp)) he

#print axioms affine_sample
#print axioms Timelike.proper

end Gravity.QEI
