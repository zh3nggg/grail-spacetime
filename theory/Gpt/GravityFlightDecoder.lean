import Gpt.GravityFlightLimit
import Gpt.GravityFlightLabels
import Gpt.GravityAffineSpectrum

/-!
The reconstruction maps take flight values as their only dynamical
input. They do not use the metric, a Jacobi solution, a choice of
clock origins, or the physical distances between labels.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {a b : ℝ} {ψ : ℝ → FieldVec n → ℝ} {H : Times n}

def spanRead (H : Times n) (i : Fin n) (a b : ℝ) :=
  limUnder (meshes a b) (elapsed H i)

def blockRead (H : Times n) (a b : ℝ) : Mat n :=
  Matrix.of fun i j => limUnder (meshes a b) (relay H i j)

def intervalRead (H : Times n) (a b : ℝ) : Mat n :=
  if a < b then blockRead H a b else if b < a then -blockRead H b a else 0

def clockRead (H : Times n) (i : Fin n) (s : ℝ) : ℝ :=
  if 0 < s then spanRead H i 0 s else if s < 0 then -spanRead H i s 0 else 0

def labelAt (H : Times n) (i : Fin n) : ℝ → ℝ := Function.invFun (clockRead H i)

def cutRead (H : Times n) (i : Fin n) (u v : ℝ) : Mat n :=
  intervalRead H (labelAt H i (-u)) (labelAt H i v)

theorem Fits.read_limits (hf : Fits H (flight (Reach (g D))) φ ψ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (i j : Fin n) :
    Tendsto (elapsed H i) (meshes a b) (𝓝 (φ b - φ a)) ∧
    Tendsto (relay H i j) (meshes a b) (𝓝 (tidalEntry D i j (φ a) (φ b))) := by
  obtain ⟨h₀,h₁⟩ := flight_limits hd hs ha (φ.strictMono hab) i j
  exact hf.limits φ.continuous φ.strictMono i j h₀ h₁

theorem Fits.span_eq (hf : Fits H (flight (Reach (g D))) φ ψ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (hab : a < b) :
    spanRead H i a b = φ b - φ a := by
  have := meshes_neBot hab
  exact (hf.read_limits hd hs ha hab i i).1.limUnder_eq

theorem Fits.block_eq (hf : Fits H (flight (Reach (g D))) φ ψ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) :
    blockRead H a b = ∫ s in φ a..φ b, D s := by
  have := meshes_neBot hab
  ext i j
  have he := (eval i j).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (hd.intervalIntegrable (φ a) (φ b))
  exact (hf.read_limits hd hs ha hab i j).2.limUnder_eq.trans he

theorem Fits.interval_eq (hf : Fits H (flight (Reach (g D))) φ ψ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (a b : ℝ) :
    intervalRead H a b = ∫ s in φ a..φ b, D s := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp only [intervalRead,ite_eq_left h,hf.block_eq hd hs ha h]
  · simp [intervalRead]
  · simp only [intervalRead,ite_eq_right h.not_gt,ite_eq_left h,hf.block_eq hd hs ha h]
    exact (intervalIntegral.integral_symm _ _).symm

theorem Fits.clock_eq (hf : Fits H (flight (Reach (g D))) φ ψ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (s : ℝ) :
    clockRead H i s = φ s - φ 0 := by
  rcases lt_trichotomy 0 s with h|h|h
  · simp only [clockRead,ite_eq_left h,hf.span_eq hd hs ha i h]
  · subst s; simp [clockRead]
  · simp only [clockRead,ite_eq_right h.not_gt,ite_eq_left h,hf.span_eq hd hs ha i h,neg_sub]

theorem Fits.label_eq (hf : Fits H (flight (Reach (g D))) φ ψ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (t : ℝ) :
    φ (labelAt H i t) = t + φ 0 := by
  have hh : Function.Surjective (clockRead H i) := by
    intro x
    refine ⟨φ.symm (x+φ 0),?_⟩
    rw [hf.clock_eq hd hs ha,φ.apply_symm_apply,add_sub_cancel_right]
  have he : clockRead H i (labelAt H i t) = t := Function.rightInverse_invFun hh t
  rw [hf.clock_eq hd hs ha] at he
  exact sub_eq_iff_eq_add.mp he

theorem Fits.cut_eq (hf : Fits H (flight (Reach (g D))) φ ψ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (u v : ℝ) :
    cutRead H i u v = mCut (changeClock 1 (φ 0) D) u v := by
  rw [cutRead,hf.interval_eq hd hs ha,hf.label_eq hd hs ha,hf.label_eq hd hs ha,
      changeClock_cut D one_ne_zero]
  simp [changeEnds,mCut,add_comm]

end Gravity.Plane
