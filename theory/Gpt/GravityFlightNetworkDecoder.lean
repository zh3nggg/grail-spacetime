import Gpt.GravityFlightScale
import Gpt.GravityFlightDecoder

/-!
Only the n+1 transverse labels 0 and eᵢ are used by these decoders.
The vertical unit A is recovered up to the unavoidable common
rescaling of an affine parameter. Finite interval integrals need no
differentiation of observations.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {a b A : ℝ} {H F : Times n}

def networkBlock (H : Times n) (a b : ℝ) : Mat n :=
  Matrix.of fun i j => limUnder (meshes a b) (network H i j)

def networkInterval (H : Times n) (a b : ℝ) : Mat n :=
  if a < b then networkBlock H a b else if b < a then -networkBlock H b a else 0

def networkCut (H : Times n) (i : Fin n) (u v : ℝ) : Mat n :=
  networkInterval H (labelAt H i (-u)) (labelAt H i v)

def networkTide (H : Times n) (i : Fin n) : ℝ → Mat n :=
  deriv (networkCut H i 0)

theorem Rescaled.span_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (hab : a < b) :
    spanRead H i a b = A⁻¹ * (φ b - φ a) := by
  have := meshes_neBot hab
  exact (hf.readings hA hd hs ha φ.continuous φ.strictMono hab i i).1.limUnder_eq

theorem Rescaled.block_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) :
    networkBlock H a b = A • ∫ s in φ a..φ b, D s := by
  have := meshes_neBot hab
  ext i j
  have he : tidalEntry D i j (φ a) (φ b) = (∫ s in φ a..φ b, D s) i j :=
    (eval i j).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      (hd.intervalIntegrable (φ a) (φ b))
  exact (hf.readings hA hd hs ha φ.continuous φ.strictMono hab i j).2.limUnder_eq.trans
    (congrArg (A * ·) he)

theorem Rescaled.interval_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (a b : ℝ) :
    networkInterval H a b = A • ∫ s in φ a..φ b, D s := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp only [networkInterval,ite_eq_left h,hf.block_eq hA hd hs ha h]
  · simp [networkInterval]
  · simp only [networkInterval,ite_eq_right h.not_gt,ite_eq_left h,hf.block_eq hA hd hs ha h]
    rw [intervalIntegral.integral_symm,smul_neg,neg_neg]

theorem Rescaled.clock_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (s : ℝ) :
    clockRead H i s = A⁻¹ * (φ s - φ 0) := by
  rcases lt_trichotomy 0 s with h|h|h
  · simp only [clockRead,ite_eq_left h,hf.span_eq hA hd hs ha i h]
  · subst s; simp [clockRead]
  · simp only [clockRead,ite_eq_right h.not_gt,ite_eq_left h,hf.span_eq hA hd hs ha i h]
    ring

theorem Rescaled.label_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (t : ℝ) :
    φ (labelAt H i t) = A*t + φ 0 := by
  have hh : Function.Surjective (clockRead H i) := by
    intro x
    refine ⟨φ.symm (A*x+φ 0),?_⟩
    rw [hf.clock_eq hA hd hs ha,φ.apply_symm_apply,add_sub_cancel_right,
      inv_mul_cancel_left₀ hA.ne']
  have he : clockRead H i (labelAt H i t) = t := Function.rightInverse_invFun hh t
  rw [hf.clock_eq hA hd hs ha] at he
  have hw := congrArg (A * ·) he
  rw [mul_inv_cancel_left₀ hA.ne'] at hw
  exact sub_eq_iff_eq_add.mp hw

theorem Rescaled.cut_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) (u v : ℝ) :
    networkCut H i u v = mCut (changeClock A (φ 0) D) u v := by
  rw [networkCut,hf.interval_eq hA hd hs ha,hf.label_eq hA hd hs ha,hf.label_eq hA hd hs ha,
      changeClock_cut D hA.ne']
  simp [changeEnds,mCut,abs_of_pos hA,hA,add_comm]

private theorem integral_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ → E} (h : Continuous G) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, G r) (G t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem Rescaled.tide_eq (hf : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (i : Fin n) :
    networkTide H i = changeClock A (φ 0) D := by
  have he := funext (hf.cut_eq hA hd hs ha i 0)
  rw [networkTide,he]
  have hc : Continuous (changeClock A (φ 0) D) :=
    (continuous_const (y := A^2)).smul (hd.comp (show Continuous (fun t => A*t + φ 0) by fun_prop))
  exact funext fun t => (integral_rate hc (-0) t).deriv

end Gravity.Plane
