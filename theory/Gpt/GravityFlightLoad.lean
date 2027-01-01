import Gpt.GravityFlightMesh

/-!
The four readings from each of the pairs 0, eᵢ and 0, eⱼ give a
cross-term. Acting on x, the resulting matrix is minus the initial
velocity of the Jacobi solution with endpoints 0 and x. Inverting
one such matrix propagates a zero-vertex solution from b to c.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y Z : ℝ → FieldVec n}
  {a b c : ℝ} {x z : FieldVec n}

def coupler (F : Times n) (a b : ℝ) : Mat n :=
  Matrix.of fun i j => crossDelay F (basis i) (basis j) a b

def advance (F : Times n) (a b c : ℝ) (x : FieldVec n) :=
  (coupler F a c)⁻¹ *ᵥ (coupler F a b *ᵥ x)

theorem sub_global (hy : GlobalField D Y) (hz : GlobalField D Z) :
    GlobalField D (fun t => Y t - Z t) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hy.add (hz.smul (-1))

theorem sub_velocity (hy : GlobalField D Y) (hz : GlobalField D Z) (t : ℝ) :
    deriv (fun s => Y s - Z s) t = deriv Y t - deriv Z t :=
  (((hy.1.differentiable (by norm_num) t).hasDerivAt).fun_sub
    (hz.1.differentiable (by norm_num) t).hasDerivAt).deriv

theorem coupler_apply (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (i : Fin n) (x : FieldVec n) :
    (coupler (flight (Reach (g D))) a b *ᵥ x) i =
      crossDelay (flight (Reach (g D))) (basis i) x a b := by
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) (basis i) 0
  simp only [coupler,Matrix.mulVec,Matrix.of_apply,
    cross_velocity hd hs hb ha hy hab h₀ h₁,basis_dot]
  exact dotProduct_comm _ _

theorem cross_initial (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D Y)
    (hab : a < b) (h₀ : Y a = 0) (h₁ : Y b = x) (z : FieldVec n) :
    crossDelay (flight (Reach (g D))) z x a b = -(z ⬝ᵥ deriv Y a) := by
  obtain ⟨Z,hz,ha',hb'⟩ := field_endpoints hd hab (ha _ _) z 0
  rw [cross_velocity hd hs hb ha hz hab ha' hb']
  have he := flight_wronskian hs hy hz a b
  simp only [h₀,h₁,ha',hb',zero_dotProduct] at he
  linarith

theorem coupler_initial (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hy : GlobalField D Y) (hab : a < b) (h₀ : Y a = 0) (h₁ : Y b = x) :
    coupler (flight (Reach (g D))) a b *ᵥ x = -deriv Y a := by
  ext i
  rw [coupler_apply hd hs hb ha hab,cross_initial hd hs hb ha hy hab h₀ h₁,basis_dot]
  rfl

theorem coupler_injective (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) :
    Function.Injective (fun w => coupler (flight (Reach (g D))) a b *ᵥ w) := by
  intro x z hh
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) 0 x
  obtain ⟨Z,hz,h₂,h₃⟩ := field_endpoints hd hab (ha _ _) 0 z
  dsimp only at hh
  rw [coupler_initial hd hs hb ha hy hab h₀ h₁,coupler_initial hd hs hb ha hz hab h₂ h₃,
    neg_inj] at hh
  have he := (sub_global hy hz).vanish (s := a) hd (by rw [h₀,h₂,sub_self])
    (by rw [sub_velocity hy hz,hh,sub_self])
  simpa only [h₁,h₃,Pi.zero_apply,sub_eq_zero] using congrFun he b

theorem coupler_regular (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) :
    IsUnit (coupler (flight (Reach (g D))) a b).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hh
  obtain ⟨x,hx,h₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hh
  exact hx (coupler_injective hd hs hb ha hab (h₀.trans (Matrix.mulVec_zero _).symm))

theorem advance_eq (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D Y) (hab : a < b) (hbc : b < c)
    (h₀ : Y a = 0) (h₁ : Y b = x) :
    advance (flight (Reach (g D))) a b c x = Y c := by
  have hac := hab.trans hbc
  rw [advance,coupler_initial hd hs hb ha hy hab h₀ h₁,
    ← coupler_initial hd hs hb ha hy hac h₀ rfl]
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (coupler_regular hd hs hb ha hac),
    Matrix.one_mulVec]

end Gravity.Plane
