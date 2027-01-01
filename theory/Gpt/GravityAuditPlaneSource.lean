import Gpt.GravityPlaneCurvature

/-!
Coordinate Einstein tensor for the Brinkmann metric on the whole
chart. The signed coefficient is tr D. Smoothness is recorded so
the total coordinate derivative cannot hide an undefined operation.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n}

def coefficients (D : ℝ → Mat n) (p : Point n) : Axis n → Axis n → Axis n → ℝ
  | v,u,u => -profile (deriv D) p / 2
  | v,w i,u | v,u,w i | w i,u,u => (D (p u) *ᵥ trans p) i
  | _,_,_ => 0

theorem gamma_profile (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i j l : Axis n) :
    gamma (g D) (inverse D) p i j l = coefficients D p i j l := by
  cases i <;> cases j <;> cases l <;>
    simp [gamma,sumN,metric_partial hd hs,inverse,grad,coefficients,profile,ite_mul]
  ring

theorem trans_mul_smooth (hd : ContDiff ℝ ∞ D) (i : Fin n) :
    ContDiff ℝ ∞ (fun p : Point n => (D (p u) *ᵥ trans p) i) := by
  have he (j : Fin n) : ContDiff ℝ ∞ (fun p : Point n => D (p u) i j) :=
    (eval i j).toContinuousLinearMap.contDiff.comp
      (hd.comp (show ContDiff ℝ ∞ (fun p : Point n => p u) by fun_prop))
  simp only [trans,Matrix.mulVec,dotProduct]
  exact ContDiff.sum fun j _ => (he j).mul (contDiff_apply ℝ (fun _ : Axis n => ℝ) (w j))

theorem gamma_smooth (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (i j l : Axis n) :
    ContDiff ℝ ∞ (fun p => gamma (g D) (inverse D) p i j l) := by
  have hd' : ContDiff ℝ ∞ (deriv D) := (contDiff_infty_iff_deriv.mp hd).2
  simp only [gamma_profile (hd.differentiable (by simp)) hs]
  cases i <;> cases j <;> cases l <;> simp only [coefficients] <;>
    first | exact contDiff_const | exact trans_mul_smooth hd _
          | exact (profile_smooth hd').neg.div_const 2

def contracted (D : ℝ → Mat n) (p : Point n) : Axis n → Axis n → Axis n → ℝ
  | w i,u,u => D (p u) i i
  | _,_,_ => 0

theorem diagonal_riemann (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i j l : Axis n) :
    riemann (g D) (inverse D) p i j i l = contracted D p i j l := by
  cases i <;> cases j <;> cases l <;>
    simp [riemann,sumN,gamma_profile hd hs,coefficients,contracted,dcoord,
      profile,trans_update_v]
  rename_i i
  exact (hasDerivAt_pi.mp (trans_product_deriv p i (D (p u))) i).deriv

def radiation (ρ : ℝ → ℝ) (p : Point n) : Axis n → Axis n → ℝ
  | u,u => ρ (p u)
  | _,_ => 0

theorem ricci_profile (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i j : Axis n) :
    ricci (g D) (inverse D) p i j = radiation (fun t => (D t).trace) p i j := by
  cases i <;> cases j <;> simp [ricci,sumN,diagonal_riemann hd hs,contracted,
    radiation,Matrix.trace]

def scalarCurv (G inv : MetricField n) (p : Point n) : ℝ :=
  sumN fun i => sumN fun j => inv p i j * ricci G inv p i j

def einstein (G inv : MetricField n) (p : Point n) (i j : Axis n) : ℝ :=
  ricci G inv p i j - (scalarCurv G inv p / 2) * G p i j

theorem scalar_vanish (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) :
    scalarCurv (g D) (inverse D) p = 0 := by
  simp [scalarCurv,sumN,ricci_profile hd hs,radiation,inverse]

theorem einstein_profile (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i j : Axis n) :
    einstein (g D) (inverse D) p i j = radiation (fun t => (D t).trace) p i j := by
  simp [einstein,scalar_vanish hd hs,ricci_profile hd hs]

theorem vacuum_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    (∀ p i j, einstein (g D) (inverse D) p i j = 0) ↔ ∀ t, (D t).trace = 0 := by
  simp only [einstein_profile hd hs]
  constructor
  · intro h t
    exact h (axis n t) u u
  · intro h p i j
    cases i <;> cases j <;> simp [radiation,h]

/-- The nonzero parallel null direction is ∂v, with metric dual -du. -/
def generator (n : ℕ) : Point n := co 0 1 0

theorem generator_ne_zero (n : ℕ) : generator n ≠ 0 := by
  intro h
  have hh := congrFun h v
  simp [generator,co] at hh

theorem generator_lower (D : ℝ → Mat n) (p a : Point n) :
    pair (g D) p (generator n) a = -a u := by
  simp [pair_formula,generator,trans_co,co]

theorem generator_null (D : ℝ → Mat n) (p : Point n) :
    pair (g D) p (generator n) (generator n) = 0 := by
  rw [generator_lower]
  simp [generator,co]

theorem generator_parallel (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i j : Axis n) :
    dcoord j (fun _ => generator n i) p +
      sumN (fun l => gamma (g D) (inverse D) p i j l * generator n l) = 0 := by
  cases i <;> cases j <;> simp [gamma_profile hd hs,coefficients,generator,co,sumN,dcoord]

theorem radiation_pair (ρ : ℝ → ℝ) (p a b : Point n) :
    pair (radiation ρ) p a b = ρ (p u) * a u * b u := by
  simp [pair,sumN,radiation]

theorem pure_radiation (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p a b : Point n) :
    pair (einstein (g D) (inverse D)) p a b =
      (D (p u)).trace * pair (g D) p (generator n) a * pair (g D) p (generator n) b := by
  have he : einstein (g D) (inverse D) = radiation (fun t => (D t).trace) :=
    funext fun p => funext fun i => funext fun j => einstein_profile hd hs p i j
  rw [he,radiation_pair,generator_lower,generator_lower]
  ring

/-- Zero cosmological constant. No sign hypothesis on the density. -/
theorem source_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (κ : ℝ) (hκ : κ ≠ 0) (T : MetricField n) :
    (∀ p i j, einstein (g D) (inverse D) p i j = κ * T p i j) ↔
      T = radiation (fun t => (D t).trace / κ) := by
  simp only [einstein_profile hd hs]
  constructor
  · intro h
    funext p i j
    apply mul_left_cancel₀ hκ
    rw [← h]
    cases i <;> cases j <;> simp [radiation]
    field_simp
  · rintro rfl p i j
    cases i <;> cases j <;> simp [radiation]
    field_simp

def NullNonnegative (G T : MetricField n) (p : Point n) : Prop :=
  ∀ a : Point n, a ≠ 0 → pair G p a a = 0 → 0 ≤ pair T p a a

theorem radiation_nec_iff (D : ℝ → Mat n) (ρ : ℝ → ℝ) (p : Point n) :
    NullNonnegative (g D) (radiation ρ) p ↔ 0 ≤ ρ (p u) := by
  constructor
  · intro h
    let a : Point n := co 1 (profile D p / 2) 0
    have ha : a ≠ 0 := by
      intro he
      have hh := congrFun he u
      simp [a,co] at hh
    have hn : pair (g D) p a a = 0 := by
      simp [pair_formula,a,co,trans_co]
      ring
    simpa [radiation_pair,a,co] using h a ha hn
  · intro h a _ _
    rw [radiation_pair,mul_assoc]
    exact mul_nonneg h (mul_self_nonneg _)

theorem einstein_nec_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) :
    NullNonnegative (g D) (einstein (g D) (inverse D)) p ↔
      0 ≤ (D (p u)).trace := by
  have he : einstein (g D) (inverse D) = radiation (fun t => (D t).trace) :=
    funext fun p => funext fun i => funext fun j => einstein_profile hd hs p i j
  rw [he,radiation_nec_iff]

theorem vacuum_at_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) (p : Point n) :
    (∀ i j, einstein (g D) (inverse D) p i j = 0) ↔ (D (p u)).trace = 0 := by
  simp only [einstein_profile hd hs]
  constructor
  · intro h
    exact h u u
  · intro h i j
    cases i <;> cases j <;> simp [radiation,h]

theorem vacuum_on_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) (S : Set ℝ) :
    (∀ p : Point n, p u ∈ S → ∀ i j, einstein (g D) (inverse D) p i j = 0) ↔
      ∀ t ∈ S, (D t).trace = 0 := by
  simp only [vacuum_at_iff hd hs]
  exact ⟨fun h t ht => h (axis n t) ht,fun h p hp => h _ hp⟩

end Gravity.Plane
