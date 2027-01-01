import Gpt.GravityArrival

/-!
The causal threshold with two arbitrary transverse endpoints. We
only use the order relation on events in the definition. The
Jacobi boundary action and its polarization are consequences.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y Z : ℝ → FieldVec n}
  {a b : ℝ} {x z : FieldVec n}

abbrev Times (n : ℕ) := ℝ → ℝ → FieldVec n → FieldVec n → ℝ

def flight (R : Point n → Point n → Prop) : Times n :=
  fun a b x z => sInf {c | R (co a 0 x) (co b c z)}

theorem reach_threshold (hd : Continuous D) (hb : WholeBeam B D)
    (hy : GlobalField D Y) (hab : a < b) (hx : Y a = x) (hz : Y b = z) (v w : ℝ) :
    Reach (g D) (co a v x) (co b w z) ↔
      (z ⬝ᵥ deriv Y b - x ⬝ᵥ deriv Y a)/2 ≤ w - v := by
  rw [reach_unequal_u hd hb hy hab hx hz]
  simp only [offset,trans_co,co]
  constructor <;> intro h <;> linarith

theorem flight_action (hd : Continuous D) (hb : WholeBeam B D)
    (hy : GlobalField D Y) (hab : a < b) (hx : Y a = x) (hz : Y b = z) :
    flight (Reach (g D)) a b x z = (z ⬝ᵥ deriv Y b - x ⬝ᵥ deriv Y a)/2 := by
  unfold flight
  simp only [reach_threshold hd hb hy hab hx hz,sub_zero]
  exact csInf_Ici

theorem flight_iff (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b)
    (x z : FieldVec n) (v w : ℝ) :
    Reach (g D) (co a v x) (co b w z) ↔ flight (Reach (g D)) a b x z ≤ w - v := by
  obtain ⟨Y,hy,hx,hz⟩ := field_endpoints hd hab (ha _ _) x z
  rw [flight_action hd hb hy hab hx hz,reach_threshold hd hb hy hab hx hz]

theorem flight_wronskian (hs : ∀ t, (D t).IsSymm) (hy : GlobalField D Y)
    (hz : GlobalField D Z) (a b : ℝ) :
    Y a ⬝ᵥ deriv Z a - Z a ⬝ᵥ deriv Y a =
      Y b ⬝ᵥ deriv Z b - Z b ⬝ᵥ deriv Y b := by
  let W (t : ℝ) := Y t ⬝ᵥ deriv Z t - Z t ⬝ᵥ deriv Y t
  have he (t : ℝ) : HasDerivAt W 0 t := by
    have d₁ := (hy.1.differentiable (by norm_num) t).hasDerivAt
    have d₂ := (hz.1.differentiable (by norm_num) t).hasDerivAt
    apply ((dot_deriv d₁ (hz.2 t)).fun_sub (dot_deriv d₂ (hy.2 t))).congr_deriv
    rw [dotProduct_neg,dotProduct_neg,symm_dot (hs t) (Y t) (Z t),
        dotProduct_comm (deriv Y t),dotProduct_comm (_ *ᵥ _),sub_self]
  exact is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) a b

theorem flight_polarization (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (hy : GlobalField D Y) (hz : GlobalField D Z) (hab : a < b) :
    flight (Reach (g D)) a b (Y a + Z a) (Y b + Z b) -
      flight (Reach (g D)) a b (Y a - Z a) (Y b - Z b) =
      2 * (Z b ⬝ᵥ deriv Y b - Z a ⬝ᵥ deriv Y a) := by
  have hm : GlobalField D (fun t => Y t - Z t) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using hy.add (hz.smul (-1))
  have hp := hy.add hz
  have he := flight_wronskian hs hy hz a b
  rw [flight_action hd hb hp hab rfl rfl,flight_action hd hb hm hab rfl rfl]
  have dp (t : ℝ) : deriv (fun s => Y s + Z s) t = deriv Y t + deriv Z t :=
    (((hy.1.differentiable (by norm_num) t).hasDerivAt).fun_add
      (hz.1.differentiable (by norm_num) t).hasDerivAt).deriv
  have dm (t : ℝ) : deriv (fun s => Y s - Z s) t = deriv Y t - deriv Z t :=
    (((hy.1.differentiable (by norm_num) t).hasDerivAt).fun_sub
      (hz.1.differentiable (by norm_num) t).hasDerivAt).deriv
  simp only [dp,dm,add_dotProduct,sub_dotProduct,dotProduct_sub,dotProduct_add]
  linarith

theorem flight_difference (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hy : GlobalField D Y) (hab : a < b) (x z : FieldVec n) :
    flight (Reach (g D)) a b (Y a + x) (Y b + z) -
      flight (Reach (g D)) a b (Y a - x) (Y b - z) =
      2 * (z ⬝ᵥ deriv Y b - x ⬝ᵥ deriv Y a) := by
  obtain ⟨Z,hz,hx,he⟩ := field_endpoints hd hab (ha _ _) x z
  simpa only [hx,he] using flight_polarization hd hs hb hy hz hab

end Gravity.Plane
