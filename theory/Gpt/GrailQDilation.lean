import Gpt.GrailQTest
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact changes of scale for compact real tests in affine time. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

def dilate (R : ℝ) (g : ℝ → ℝ) (u : ℝ) := g (R⁻¹*u)

def mass (g : ℝ → ℝ) := ∫ u, (g u)^2

lemma mass_pos (g : ℝ → ℝ) : 0 ≤ mass g :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma Test.dilate_test (hg : Test g) (hR : 0 < R) : Test (dilate R g) := by
  refine ⟨hg.smooth.comp (contDiff_const.mul contDiff_id),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (hg.compact.image (show Continuous (fun t : ℝ => R*t) by fun_prop))
  intro x hx
  refine ⟨R⁻¹*x,subset_tsupport _ hx,?_⟩
  exact mul_inv_cancel_left₀ hR.ne' x

lemma Test.dilate_deriv_at (hg : Test g) (R u : ℝ) :
    HasDerivAt (dilate R g) (R⁻¹ * deriv g (R⁻¹*u)) u := by
  have hh : HasDerivAt (fun x : ℝ => R⁻¹*x) R⁻¹ u := by
    simpa using (hasDerivAt_id' u).const_mul R⁻¹
  rw [mul_comm]
  exact ((hg.smooth.differentiable (by simp) _).hasDerivAt).comp u hh

lemma Test.dilate_deriv (hg : Test g) (R : ℝ) :
    deriv (dilate R g) = fun u => R⁻¹ * deriv g (R⁻¹*u) :=
  funext (fun x => (hg.dilate_deriv_at R x).deriv)

lemma Test.dilate_second (hg : Test g) (R : ℝ) :
    deriv (deriv (dilate R g)) = fun u => R⁻¹*(R⁻¹*deriv (deriv g) (R⁻¹*u)) := by
  rw [hg.dilate_deriv]
  exact funext (fun x => ((hg.next.dilate_deriv_at R x).const_mul R⁻¹).deriv)

lemma dilate_mass (hR : 0 < R) (g : ℝ → ℝ) : mass (dilate R g) = R * mass g := by
  unfold mass dilate
  rw [Measure.integral_comp_inv_mul_left (fun x => (g x)^2) R,abs_of_pos hR,smul_eq_mul]

lemma Test.dilate_first_energy (hg : Test g) (hR : 0 < R) :
    mass (deriv (dilate R g)) = mass (deriv g) / R := by
  rw [hg.dilate_deriv]
  unfold mass
  simp only [mul_pow]
  rw [integral_const_mul,
    Measure.integral_comp_inv_mul_left (fun x => (deriv g x)^2) R,abs_of_pos hR,smul_eq_mul]
  field_simp

lemma Test.dilate_penalty (hg : Test g) (hR : 0 < R) :
    penalty (dilate R g) = penalty g / R^3 := by
  unfold penalty
  rw [hg.dilate_second]
  simp only [mul_pow]
  rw [integral_const_mul,integral_const_mul,
    Measure.integral_comp_inv_mul_left (fun x => (deriv (deriv g) x)^2) R,
    abs_of_pos hR,smul_eq_mul]
  field_simp

structure Fixture (g : ℝ → ℝ) : Prop extends Test g where
  off : ∀ x, 1 ≤ |x| → g x = 0

lemma Fixture.support (hg : Fixture g) (hR : 0 < R) (hx : R ≤ |x|) :
    dilate R g x = 0 := by
  apply hg.off
  rw [abs_mul,abs_of_pos (by positivity : 0 < R⁻¹),le_inv_mul_iff₀ hR,mul_one]
  exact hx

#print axioms Test.dilate_first_energy
#print axioms Test.dilate_penalty

end Gravity.QEI
