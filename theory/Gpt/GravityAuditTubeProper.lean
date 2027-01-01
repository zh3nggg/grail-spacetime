import Gpt.GravityAuditTubeScalar
import Gpt.GravityAuditTubeGeometry
import Gpt.GrailQProper

/-!
Projecting a unit-speed observer into optical height gives a
nonlinear graph. Both the lower slope and the powers of the
proper-time Jacobian are kept explicit.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis QEI Real Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {P V : ℝ → Point n} {W T f : ℝ → ℝ}
  {a s K : ℝ}

def Protected (W : ℝ → ℝ) (B : ℝ → Mat n) : Prop :=
  ∀ p : Point n, Inside W p → |height B p / 4| < W (p u)

def parameter (a s x : ℝ) := s⁻¹*(-a+x)

theorem parameter_right (hs : 0 < s) (a x : ℝ) : a + s * parameter a s x = x := by
  rw [parameter,mul_inv_cancel_left₀ hs.ne',add_neg_cancel_left]

theorem parameter_left (hs : 0 < s) (a t : ℝ) : parameter a s (a+s*t) = t := by
  rw [parameter,neg_add_cancel_left,inv_mul_cancel_left₀ hs.ne']

theorem support_pull {φ : ℝ → ℝ} (hφ : Continuous φ) (f : ℝ → ℝ) :
    tsupport (f ∘ φ) ⊆ φ ⁻¹' tsupport f :=
  closure_minimal (fun _ hx => subset_tsupport f hx) ((isClosed_tsupport f).preimage hφ)

theorem optical_slope (hb : WholeBeam B D) (h : UnitLine D P V)
    (hs : 0 < s) (hu : ∀ t, V t u = s) (a : ℝ) :
    let η := fun x => height B (P (parameter a s x)) / 4
    Continuous η ∧ Fast η (1 / (4*s^2)) := by
  let η (x : ℝ) := height B (P (parameter a s x)) / 4
  let d (t : ℝ) := slope D (P t) (V t) (B (P t u) *ᵥ trans (P t))
  have hd (x : ℝ) : HasDerivAt η (d (parameter a s x) * s⁻¹ / 4) x := by
    have hc : HasDerivAt (parameter a s) s⁻¹ x := by
      exact (((hasDerivAt_id' x).const_add (-a)).const_mul s⁻¹).congr_deriv (mul_one _)
    exact ((height_rate hb (h _).1.1).comp x hc).div_const 4
  have he (x : ℝ) : 1 / (4*s^2) ≤ deriv η x := by
    rw [(hd x).deriv]
    let t := parameter a s x
    let m := B (P t u) *ᵥ trans (P t)
    have h₁ := slope_identity D (P t) (V t) m
    rw [(h t).2.2,hu t] at h₁
    have h₂ : 1 ≤ s * d t := by
      change 1 ≤ s * slope D (P t) (V t) m
      linarith [self_nonneg (trans (V t) - s • m)]
    field_simp
    exact h₂
  have hc : Differentiable ℝ η := fun x => (hd x).differentiableAt
  refine ⟨hc.continuous,?_⟩
  intro x y hxy
  rcases hxy.eq_or_lt with rfl|hl
  · simp
  obtain ⟨z,_,hz⟩ := exists_deriv_eq_slope η hl hc.continuous.continuousOn hc.differentiableOn
  have hh := he z
  rw [hz] at hh
  exact (le_div_iff₀ (sub_pos.mpr hl)).mp hh

theorem GraphLaw.proper (h : GraphLaw W T K) (hp : Protected W B)
    (hb : WholeBeam B D) (hl : UnitLine D P V)
    (hs : 0 < s) (hu : ∀ t, V t u = s) (ha : ∀ t, P t u = a + s*t)
    (hf : Supported W P f) :
    -(4*K/s^2) * penalty f ≤ ∫ t, T (P t u) * f t ^ 2 := by
  let η (x : ℝ) := height B (P (parameter a s x)) / 4
  obtain ⟨hc,hη⟩ := optical_slope hb hl hs hu a
  let F := move a (dilate s f)
  have ht := hf.1.dilate_test hs
  have hφ : Continuous (parameter a s) := continuous_const.mul (continuous_const.add continuous_id)
  have hw (x : ℝ) (hx : x ∈ tsupport F) : |η x| < W x := by
    have hh := hp _ (hf.2 _ (support_pull hφ f hx))
    rw [ha,parameter_right hs] at hh
    exact hh
  have hi := h _ (by positivity : 0 < 1 / (4*s^2)) η hc hη F (ht.move_test a) hw
  have he (t : ℝ) : F (a+s*t) = f t := congrArg f (parameter_left hs a t)
  rw [show penalty F = penalty f/s^3 from (ht.move_penalty a).trans (hf.1.dilate_penalty hs),
    recenter _ a hs] at hi
  simp only [he] at hi
  simp only [ha]
  apply le_of_mul_le_mul_left _ hs
  exact le_trans (le_of_eq (by field_simp)) hi

end Gravity.Tube
