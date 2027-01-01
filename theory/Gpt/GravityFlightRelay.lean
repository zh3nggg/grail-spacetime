import Gpt.GravityFlight

/-!
Two order-based measurements. In a split leg the two possible
intermediate transverse positions are x+z and x-z, and the initial
and final transverse positions both equal x. Clock offsets at each
event fiber cancel exactly. A second four-point measurement recovers
the reciprocal short-leg duration to leading order.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y Z : ℝ → FieldVec n}
  {a b c : ℝ} {x z : FieldVec n}

def reset (F : Times n) (ψ : ℝ → FieldVec n → ℝ) : Times n :=
  fun a b x y => F a b x y + ψ b y - ψ a x

def splitDelay (F : Times n) (x z : FieldVec n) (a b c : ℝ) :=
  ((F a b x (x-z) + F b c (x-z) x) - (F a b x (x+z) + F b c (x+z) x))/2

def crossDelay (F : Times n) (x z : FieldVec n) (a b : ℝ) :=
  F a b x z - F a b x 0 - F a b 0 z + F a b 0 0

def tick (F : Times n) (x : FieldVec n) (a b : ℝ) :=
  -(crossDelay F x x a b)⁻¹

theorem split_reset (F : Times n) (ψ : ℝ → FieldVec n → ℝ)
    (x z : FieldVec n) (a b c : ℝ) :
    splitDelay (reset F ψ) x z a b c = splitDelay F x z a b c := by
  unfold splitDelay reset
  ring

theorem cross_reset (F : Times n) (ψ : ℝ → FieldVec n → ℝ)
    (x z : FieldVec n) (a b : ℝ) :
    crossDelay (reset F ψ) x z a b = crossDelay F x z a b := by
  unfold crossDelay reset
  ring

theorem tick_reset (F : Times n) (ψ : ℝ → FieldVec n → ℝ) (x : FieldVec n) (a b : ℝ) :
    tick (reset F ψ) x a b = tick F x a b := by
  rw [tick,tick,cross_reset]

theorem split_velocity (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D Y) (hz : GlobalField D Z)
    (hab : a < b) (hbc : b < c) (h₀ : Y a = x) (h₁ : Y b = x)
    (h₂ : Z b = x) (h₃ : Z c = x) (z : FieldVec n) :
    splitDelay (flight (Reach (g D))) x z a b c = z ⬝ᵥ deriv Z b - z ⬝ᵥ deriv Y b := by
  have he := flight_difference hd hs hb ha hy hab 0 z
  have hf := flight_difference hd hs hb ha hz hbc z 0
  simp only [h₀,h₁,h₂,h₃,zero_dotProduct,add_zero,sub_zero] at he hf
  unfold splitDelay
  linarith

theorem cross_velocity (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D Y)
    (hab : a < b) (h₀ : Y a = x) (h₁ : Y b = 0) (z : FieldVec n) :
    crossDelay (flight (Reach (g D))) x z a b = z ⬝ᵥ deriv Y b := by
  obtain ⟨Z,hz,ha',hb'⟩ := field_endpoints hd hab (ha _ _) 0 z
  have hj : GlobalField D (fun _ => 0) := by simpa using hy.smul 0
  have hm := hy.add hz
  have hp : (fun t => Y t + Z t) a = x := by simp [h₀,ha']
  have hq : (fun t => Y t + Z t) b = z := by simp [h₁,hb']
  have dp (t : ℝ) : deriv (fun s => Y s + Z s) t = deriv Y t + deriv Z t :=
    (((hy.1.differentiable (by norm_num) t).hasDerivAt).fun_add
      (hz.1.differentiable (by norm_num) t).hasDerivAt).deriv
  have he := flight_wronskian hs hy hz a b
  rw [crossDelay,flight_action hd hb hm hab hp hq,flight_action hd hb hy hab h₀ h₁,
    flight_action hd hb hz hab ha' hb',flight_action hd hb hj hab rfl rfl]
  simp only [h₀,h₁,ha',hb',dp,zero_dotProduct,dotProduct_add] at he ⊢
  linarith

def basis (i : Fin n) : FieldVec n := Pi.single i 1

theorem basis_dot (i : Fin n) (z : FieldVec n) : basis i ⬝ᵥ z = z i := by
  simp [basis,single_dotProduct]

theorem basis_norm (i : Fin n) : ‖basis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j = i <;> simp [basis,h]

end Gravity.Plane
