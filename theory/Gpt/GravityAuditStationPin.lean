import Gpt.GravityFlightRelay

/-!
Equality in the causal potential pins the transverse endpoint.
Variation runs through all global Jacobi fields and uses only
the linear term of the resulting quadratic inequality.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y Z : ℝ → FieldVec n}
  {p q : Point n}

theorem barrier_variation (hb : WholeBeam B D)
    (hy : GlobalField D Y) (hz : GlobalField D Z) (p : Point n) (c : ℝ) :
    barrier B (fun t => Y t + c • Z t) p =
      barrier B Y p +
      c * (2 * ((Y (p u) - trans p) ⬝ᵥ Parallel.residual B Z (p u))
        - (Y (p u) ⬝ᵥ deriv Z (p u) - Z (p u) ⬝ᵥ deriv Y (p u))) +
      c^2 * (Z (p u) ⬝ᵥ Parallel.residual B Z (p u)) := by
  have hd (s : ℝ) : deriv (fun t => Y t + c • Z t) s = deriv Y s + c • deriv Z s :=
    (((hy.1.differentiable (by norm_num) s).hasDerivAt).fun_add
      ((hz.1.differentiable (by norm_num) s).hasDerivAt.const_smul c)).deriv
  have hr (s : ℝ) : Parallel.residual B (fun t => Y t + c • Z t) s =
      Parallel.residual B Y s + c • Parallel.residual B Z s := by
    simp only [Parallel.residual,hd,Matrix.mulVec_add,Matrix.mulVec_smul,smul_sub]
    abel
  have hw (s : ℝ) : Y s ⬝ᵥ deriv Z s - Z s ⬝ᵥ deriv Y s =
      Y s ⬝ᵥ Parallel.residual B Z s - Z s ⬝ᵥ Parallel.residual B Y s := by
    simp only [Parallel.residual,dotProduct_sub]
    rw [symm_dot (hb s).1 (Y s) (Z s),dotProduct_comm (Z s) (B s *ᵥ Y s)]
    ring
  rw [hw]
  simp only [barrier,hr,dotProduct_add,add_dotProduct,sub_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem barrier_pins (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (hy : GlobalField D Y)
    (hp : Y (p u) = trans p) (hr : Reach (g D) p q)
    (he : barrier B Y p = barrier B Y q) : Y (q u) = trans q := by
  let x := trans q - Y (q u)
  obtain ⟨Z,hz,hez,hvz⟩ := field_initial hd (q u) 0 x
  let C := Z (p u) ⬝ᵥ Parallel.residual B Z (p u)
  have hw := flight_wronskian hs hy hz (p u) (q u)
  have hz' : Parallel.residual B Z (q u) = x := by simp [Parallel.residual,hez,hvz]
  have hneg : Y (q u) - trans q = -x := (neg_sub _ _).symm
  have bound (c : ℝ) : 2*c*(x ⬝ᵥ x) ≤ c^2 * (-C) := by
    have hh := hr.barrier_le hd hb (hy.add (hz.smul c))
    rw [barrier_variation hb hy hz p c,barrier_variation hb hy hz q c,he,hw,
      hp,hneg,hz',hez] at hh
    simp only [sub_self,zero_dotProduct,neg_dotProduct] at hh
    unfold C
    linarith
  by_contra hn
  have hx : 0 < x ⬝ᵥ x := self_pos (sub_ne_zero.mpr (Ne.symm hn))
  let c := (x ⬝ᵥ x)/(|C|+1)
  have hc : 0 < c := div_pos hx (by positivity)
  have hv : c*(|C|+1) = x ⬝ᵥ x := div_mul_cancel₀ _ (by positivity)
  have hbound : 2*(x ⬝ᵥ x) ≤ c*(-C) := le_of_mul_le_mul_left
    (by nlinarith only [bound c] : c*(2*(x ⬝ᵥ x)) ≤ c*(c*(-C))) hc
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs C) hc.le]

end Gravity.Plane
