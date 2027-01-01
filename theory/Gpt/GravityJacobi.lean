import Gpt.GravityWitness
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue

/-!
Scalar screen Jacobi equations, a global absence of two zeros, and
reconstruction of a positive Jacobi scale from an expansion profile.
-/

noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ContDiff

def Jacobi (k x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ ∀ t, HasDerivAt (deriv x) (k t * x t) t

def Disconjugate (k : ℝ → ℝ) : Prop :=
  ∀ x : ℝ → ℝ, Jacobi k x → ∀ u v, u < v → x u = 0 → x v = 0 → ∀ t, x t = 0

def tidal (m : ℝ) (R : ℝ → ℝ) (t : ℝ) := -R t / m

variable {a k θ : ℝ → ℝ} {m ε : ℝ}

theorem Jacobi.no_pair (ha : Jacobi k a) (hp : ∀ t, 0 < a t) : Disconjugate k := by
  intro x hx u v huv hu hv
  let W (t : ℝ) := deriv x t * a t - x t * deriv a t
  have hw : ∀ t, HasDerivAt W 0 t := by
    intro t
    have H := ((hx.2 t).mul (ha.1 t).hasDerivAt).sub ((hx.1 t).hasDerivAt.mul (ha.2 t))
    convert H using 1
    ring
  have hdiv : ∀ t, HasDerivAt (x/a) (W t / a t ^ 2) t := fun t =>
    (hx.1 t).hasDerivAt.div (ha.1 t).hasDerivAt (hp t).ne'
  have hc : Continuous (x/a) :=
    continuous_iff_continuousAt.mpr fun t => (hdiv t).continuousAt
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_zero (f' := fun t => W t / a t ^ 2)
    huv hc.continuousOn (by simp [hu, hv]) (fun t _ => hdiv t)
  have wz : W z = 0 := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (hp z).ne')
  have wall : ∀ t, W t = 0 := fun t =>
    (is_const_of_deriv_eq_zero (fun s => (hw s).differentiableAt)
      (fun s => (hw s).deriv) t z).trans wz
  have hzero : ∀ t, deriv (x/a) t = 0 := by
    intro t
    rw [(hdiv t).deriv, wall, zero_div]
  intro t
  have he := is_const_of_deriv_eq_zero (fun s => (hdiv s).differentiableAt) hzero t u
  simp only [Pi.div_apply, hu, zero_div] at he
  exact (div_eq_zero_iff.mp he).resolve_right (hp t).ne'

theorem free_disconjugate : Disconjugate (fun _ => 0) := by
  apply Jacobi.no_pair (a := fun _ => 1) _ (fun _ => zero_lt_one)
  exact ⟨differentiable_const _, fun t => by simpa using hasDerivAt_const t (0:ℝ)⟩

def scale (m : ℝ) (θ : ℝ → ℝ) (t : ℝ) := Real.exp ((∫ s in (0:ℝ)..t, θ s) / m)

theorem scale_pos (m : ℝ) (θ : ℝ → ℝ) (t : ℝ) : 0 < scale m θ t := Real.exp_pos _

theorem primitive_smooth (hθ : ContDiff ℝ ∞ θ) (u : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ s in u..t, θ s) := by
  have H := primitive_hasDeriv hθ.continuous u
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (H x).differentiableAt, ?_⟩
  rwa [show deriv (fun t => ∫ s in u..t, θ s) = θ from funext (fun t => (H t).deriv)]

theorem scale_smooth (hθ : ContDiff ℝ ∞ θ) (m : ℝ) : ContDiff ℝ ∞ (scale m θ) :=
  ((primitive_smooth hθ 0).div_const m).exp

theorem scale_hasDeriv (hθ : Continuous θ) (m t : ℝ) :
    HasDerivAt (scale m θ) (scale m θ t * (θ t / m)) t :=
  ((primitive_hasDeriv hθ 0 t).div_const m).exp

theorem scale_jacobi (hm : 0 < m) (hθ : ContDiff ℝ ∞ θ) :
    Jacobi (tidal m (isoR m θ)) (scale m θ) := by
  have hd := scale_hasDeriv hθ.continuous m
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  intro t
  have ha : deriv (scale m θ) = fun t => scale m θ t * (θ t / m) := funext fun s => (hd s).deriv
  rw [ha]
  convert (hd t).mul (((hθ.differentiable (by simp)) t).hasDerivAt.div_const m) using 1
  unfold tidal isoR isoQ
  field_simp
  ring

theorem scale_bounds (hm : 0 < m) (hi : Integrable θ) (ht : (∫ t, ‖θ t‖) < m * ε)
    (t : ℝ) : Real.exp (-ε) < scale m θ t ∧ scale m θ t < Real.exp ε := by
  have h0 : ‖∫ s in (0:ℝ)..t, θ s‖ < m * ε :=
    lt_of_le_of_lt (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _))) ht
  rw [Real.norm_eq_abs, abs_lt] at h0
  unfold scale
  rw [Real.exp_lt_exp, Real.exp_lt_exp, lt_div_iff₀ hm, div_lt_iff₀ hm]
  constructor <;> linarith

theorem isoR_smooth (hθ : ContDiff ℝ ∞ θ) (m : ℝ) : ContDiff ℝ ∞ (isoR m θ) :=
  ((contDiff_infty_iff_deriv.mp hθ).2.add ((hθ.pow 2).div_const m)).neg

end Gravity
