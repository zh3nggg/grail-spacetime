import Gpt.GravityAuditTubeProper
import Gpt.GrailQAxis

/-!
Physical normalizations on the actual curved central plane. The
Christoffel symbols vanish there. The supported tests are pulled
back from arbitrary offsets and slopes, with affine variable u.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis QEI Real Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {W T f : ℝ → ℝ} {β δ s : ℝ}

def central (n : ℕ) (β δ s t : ℝ) : Point n := co (s*t) (β+δ*(s*t)) 0
def longitudinal (n : ℕ) (δ s : ℝ) : Point n := co s (δ*s) 0

theorem central_connection (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (u₀ v₀ : ℝ) (X Y : Point n) :
    connection (g D) (inverse D) (co u₀ v₀ 0) X Y = 0 := by
  funext i
  cases i with
  | u => exact connection_u hd hs _ _ _
  | v => simp [connection_v hd hs,trans_co]
  | w i => simp [connection_w hd hs,trans_co]

theorem central_line (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (β : ℝ) (hp : 0 < s) (hδ : 0 < δ) (he : s^2 = 1/(2*δ)) :
    UnitLine D (central n β δ s) (fun _ => longitudinal n δ s) ∧
    ParallelNull D (central n β δ s) (fun _ => longitudinal n δ s) (fun _ => tangent n) := by
  constructor
  · intro t
    refine ⟨⟨?_,?_⟩,hp,?_⟩
    · have h₁ : HasDerivAt (fun z : ℝ => s*z) s t :=
        ((hasDerivAt_id' t).const_mul s).congr_deriv (mul_one _)
      exact point_rate_iff.mpr ⟨h₁,(h₁.const_mul δ).const_add β,hasDerivAt_const t (0 : FieldVec n)⟩
    · unfold central
      rw [central_connection hd hs,neg_zero]
      exact hasDerivAt_const _ _
    · have hm := (eq_div_iff (by positivity : 2*δ ≠ 0)).mp he
      simp only [pair_formula,profile,central,longitudinal,trans_co,co,zero_dotProduct]
      linarith
  · intro t
    refine ⟨?_,?_⟩
    · unfold central
      rw [central_connection hd hs,neg_zero]
      exact hasDerivAt_const _ _
    · simp [pair_formula,profile,central,tangent,trans_co,co]

theorem central_support (_hw : ∀ t, 0 < W t) (hs : 0 < s)
    (hf : Test f) (hi : ∀ x ∈ tsupport f, |β + δ*x| < W x) (n : ℕ) :
    Supported W (central n β δ s) (dilate s⁻¹ f) := by
  refine ⟨hf.dilate_test (by positivity),fun t ht => ?_⟩
  have hh : dilate s⁻¹ f = f ∘ (fun t => s*t) := by ext; simp [dilate]
  rw [hh] at ht
  have hx : s*t ∈ tsupport f :=
    support_pull (continuous_const.mul continuous_id) f ht
  have h₁ := hi (s*t) hx
  have h₂ := pow_lt_pow_left₀ h₁ (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at h₂
  simpa only [Inside,central,co,trans_co,zero_dotProduct,add_zero] using h₂

theorem central_read (T : ℝ → ℝ) (n : ℕ) (β δ : ℝ) (hs : 0 < s) (f : ℝ → ℝ)
    (X : Point n) :
    integrate (radiation T) (central n β δ s) (fun _ => X) (dilate s⁻¹ f) =
      (X u)^2 * (s⁻¹ * ∫ t, T t * f t^2) := by
  have he := Measure.integral_comp_mul_left (fun x => T x * f x ^ 2) s
  rw [abs_of_pos (by positivity : 0 < s⁻¹),smul_eq_mul] at he
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [radiation_pair,central,co,dilate,inv_inv]
  ring

theorem NullLaw.axis (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hw : ∀ t, 0 < W t) (h : NullLaw W D (radiation T)) :
    AxisLaw W T QEI.Flat.constant := by
  intro β δ hδ f hf hi
  obtain ⟨s,hp,_,he⟩ := QEI.Flat.choose_boost hδ
  obtain ⟨hl,hk⟩ := central_line hd hs β hp hδ he
  have hh := h _ _ hl _ hk _ (central_support hw hp hf hi n) 0
  have hv : pair (g D) (central n β δ s 0) (tangent n) (longitudinal n δ s) =
      -(δ*s) := by simp [pair_formula,profile,central,tangent,longitudinal,co,trans_co]
  rw [hv,central_read T n β δ hp,
    hf.dilate_penalty (by positivity : 0 < s⁻¹),show tangent n u = 1 from rfl,one_pow,one_mul] at hh
  have hh' := mul_le_mul_of_nonneg_left hh hp.le
  rw [mul_inv_cancel_left₀ hp.ne'] at hh'
  refine le_trans (le_of_eq ?_) hh'
  have he' : s^6 = (1/(2*δ))^3 := by rw [← he,← pow_mul]
  unfold QEI.Flat.constant
  field_simp
  have hi' := (eq_div_iff (by positivity : (2*δ)^3 ≠ 0)).mp
    (by simpa only [div_pow,one_pow] using he' : s^6=1/(2*δ)^3)
  linarith only [congrArg (fun z => z*penalty f) hi']

theorem EnergyLaw.axis (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hw : ∀ t, 0 < W t) (h : EnergyLaw W D (radiation T)) :
    AxisLaw W T (1/(32*π^2)) := by
  intro β δ hδ f hf hi
  obtain ⟨s,hp,_,he⟩ := QEI.Flat.choose_boost hδ
  obtain ⟨hl,_⟩ := central_line hd hs β hp hδ he
  have hh := h _ _ hl _ (central_support hw hp hf hi n)
  rw [central_read T n β δ hp,hf.dilate_penalty (by positivity : 0 < s⁻¹),
    show longitudinal n δ s u = s from rfl,← mul_assoc,
    show s^2*s⁻¹ = s by field_simp] at hh
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (le_of_eq ?_) hh
  have hm := (eq_div_iff (by positivity : 2*δ ≠ 0)).mp he
  field_simp
  linarith only [congrArg (fun z => z*s*penalty f) hm,congrArg (fun z => z*penalty f) hm]

end Gravity.Tube
