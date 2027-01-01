import Gpt.GrailQTheorem
import Gpt.GravityOptical

/-! No absolute convergence of the forcing trace. The physically
boosted samples are paired directly with an optical representative. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Beam
variable {T : Profile} {m α : ℝ} {w θ Q F : ℝ → ℝ}

lemma square (hm : 0 < m) (hh : t^2 ≤ m*b) (x y : ℝ) :
    2*t*x*y ≤ b*x^2/2 + 2*m*y^2 := by
  apply le_of_mul_le_mul_left _ hm
  linarith only [sq_nonneg (t*x-2*m*y),mul_le_mul_of_nonneg_right hh (sq_nonneg x)]

lemma weighted (ho : Optical m θ Q F) (hg : Test g) (hR : 0 < R)
    (hl : g (-R) = 0) (hr : g R = 0) :
    (∫ t in -R..R, F t * (g t)^2) + (1/2)*(∫ t in -R..R, Q t * (g t)^2) ≤
      2*m*mass (deriv g) := by
  let d (t : ℝ) := -(F t+Q t)*(g t)^2+θ t*(2*g t*deriv g t)
  have hc : Continuous d := by
    have hc₁ := ho.ric
    have hc₂ := ho.bulk
    have hc₃ := ho.expansion
    have hc₄ := hg.continuous
    have hc₅ := hg.next.continuous
    unfold d
    fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x => θ x * (g x)^2) (d t) t := by
    have hh := (ho.ray t).mul (((hg.smooth.differentiable (by simp) t).hasDerivAt).pow 2)
    exact hh.congr_deriv (by simp [d])
  have hi := hc.intervalIntegrable (-R) R (μ := volume)
  have he : (∫ t in -R..R, d t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi,hl,hr]
    ring
  have h₁ : IntervalIntegrable (fun t => F t * (g t)^2) volume (-R) R :=
    (ho.ric.mul (hg.continuous.pow 2)).intervalIntegrable (-R) R (μ := volume)
  have h₂ : IntervalIntegrable (fun t => Q t * (g t)^2) volume (-R) R :=
    (ho.bulk.mul (hg.continuous.pow 2)).intervalIntegrable (-R) R (μ := volume)
  have h₃ : IntervalIntegrable (fun t => (deriv g t)^2) volume (-R) R :=
    (hg.next.continuous.pow 2).intervalIntegrable (-R) R (μ := volume)
  have hle : (∫ t in -R..R, F t*(g t)^2 + (1/2)*(Q t*(g t)^2)) ≤
      ∫ t in -R..R, 2*m*(deriv g t)^2 - d t := by
    refine intervalIntegral.integral_mono_on (neg_le_self hR.le)
      (h₁.add (h₂.const_mul _)) ((h₃.const_mul _).sub hi) ?_
    intro t _
    unfold d
    linarith only [square ho.dim (ho.trace t) (g t) (deriv g t)]
  rw [intervalIntegral.integral_add h₁ (h₂.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h₃.const_mul _) hi,he,sub_zero,
    intervalIntegral.integral_const_mul] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) ho.dim.le))
  rw [intervalIntegral.integral_of_le (neg_le_self hR.le)]
  exact setIntegral_le_integral hg.next.square (Eventually.of_forall (fun _ => sq_nonneg _))

lemma cost_le (ho : Optical m θ Q F) (ha : 0 < a) (hR : 2*a ≤ R) :
    cost Q a ≤ ∫ t in -R..R, Q t*(dilate R patch t)^2 := by
  have hp : 0 < R := by linarith
  have he : cost Q a = ∫ t in -a..a, Q t*(dilate R patch t)^2 := by
    unfold cost cut
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_le_self ha.le)]
    intro x hx
    have hv : |x| ≤ a := abs_le.mpr hx
    change Q x = Q x * (dilate R patch x)^2
    rw [patch_window hp (by linarith),mul_one]
  rw [he]
  refine intervalIntegral.integral_mono_interval (by linarith) (neg_le_self ha.le)
    (by linarith) (Eventually.of_forall fun x => mul_nonneg (ho.nonneg x) (sq_nonneg _)) ?_
  exact (ho.bulk.mul ((patch_fixture.toTest.dilate_test hp).continuous.pow 2)).intervalIntegrable _ _

lemma estimate (ho : Optical m θ Q (fun u => α*T u 0)) (ha : 0 < a) (hR : 2*a ≤ R) :
    α*center T R patch + cost Q a / 2 ≤ 2*m*mass (deriv patch) / R := by
  have hp : 0 < R := by linarith
  have hh := weighted ho (patch_fixture.toTest.dilate_test hp) hp
    (patch_fixture.support hp (by rw [abs_neg,abs_of_pos hp]))
    (patch_fixture.support hp (by rw [abs_of_pos hp]))
  have he : (∫ t in -R..R, α*T t 0 * (dilate R patch t)^2) = α*center T R patch := by
    rw [center_eq T patch_fixture hp,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun _ _ => mul_assoc _ _ _)
  rw [he,patch_fixture.toTest.dilate_first_energy hp] at hh
  rw [mul_div_assoc]
  linarith only [hh,cost_le ho ha hR]

#print axioms weighted
#print axioms estimate

end Beam
end Gravity.QEI

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Beam
variable {T : Profile} {m α : ℝ} {w θ Q F : ℝ → ℝ}

theorem often_rigid (hα : 0 < α) (ho : Optical m θ Q (fun u => α*T u 0))
    (hf : Often T patch) :
    (∀ u, Q u = 0) ∧ (∀ u, θ u = 0) ∧ (∀ u, T u 0 = 0) := by
  have hQ : ∀ u, Q u = 0 := by
    by_contra! hne
    obtain ⟨a,ha,hc⟩ := ho.nonzero_cost hne
    let A := max (2*a) (16*m*mass (deriv patch) / cost Q a)
    obtain ⟨R,hR,he⟩ := hf (cost Q a / (8*α)) A
      (by positivity) (lt_max_of_lt_left (by positivity))
    have hr : 2*a ≤ R := (le_max_left _ _).trans hR
    have hu : 16*m*mass (deriv patch) ≤ R * cost Q a :=
      (div_le_iff₀ hc).mp ((le_max_right _ _).trans hR)
    have hp : 0 < R := by linarith
    have ht : 2*m*mass (deriv patch)/R ≤ cost Q a / 8 :=
      (div_le_iff₀ hp).mpr (by linarith)
    rw [← neg_div,div_le_iff₀ (by positivity)] at he
    linarith only [he,(estimate ho ha hr).trans ht,hc]
  have hθ : ∀ u, θ u = 0 := by
    intro u
    have hs := ho.trace u
    rw [hQ,mul_zero] at hs
    exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
  refine ⟨hQ,hθ,?_⟩
  intro u
  have hz : HasDerivAt θ 0 u := by
    rw [show θ = fun _ => 0 from funext hθ]
    exact hasDerivAt_const _ _
  have he := (ho.ray u).unique hz
  rw [hQ,add_zero,neg_eq_zero,mul_eq_zero] at he
  exact he.resolve_left hα.ne'

theorem rigidity (hk : 0 < K) (hα : 0 < α) (hw : Thin w) (hc : ProfileContinuous T)
    (ht : Controlled w T) (hl : Local K T)
    (ho : Optical m θ Q (fun u => α*T u 0)) :
    (∀ u, Q u = 0) ∧ (∀ u, θ u = 0) ∧ (∀ u, T u 0 = 0) :=
  often_rigid hα ho (hw.often hk hc ht hl patch_fixture)

#print axioms often_rigid
#print axioms rigidity

end Beam
end Gravity.QEI
