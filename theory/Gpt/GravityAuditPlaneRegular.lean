import Gpt.GravityAuditPlaneSource

/-! Regularity and conservation for the coordinate Einstein tensor. -/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n}

theorem slice_hasDerivAt {f : Point n → ℝ} (hf : Differentiable ℝ f)
    (p : Point n) (i : Axis n) :
    HasDerivAt (fun s => f (Function.update p i s)) (dcoord i f p) (p i) := by
  have hh : HasDerivAt (fun s => Function.update p i s) (Pi.single i (1:ℝ)) (p i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases h : j = i
    · subst j
      simpa using hasDerivAt_id' (p i)
    · simpa [Function.update_of_ne,h] using hasDerivAt_const (p i) (p j)
  exact ((hf _).comp (p i) hh.differentiableAt).hasDerivAt

theorem trans_mul_C {m : WithTop ℕ∞} (hd : ContDiff ℝ m D) (i : Fin n) :
    ContDiff ℝ m (fun p : Point n => (D (p u) *ᵥ trans p) i) := by
  have he (j : Fin n) : ContDiff ℝ m (fun p : Point n => D (p u) i j) :=
    (eval i j).toContinuousLinearMap.contDiff.comp
      (hd.comp (show ContDiff ℝ m (fun p : Point n => p u) by fun_prop))
  simp only [trans,Matrix.mulVec,dotProduct]
  exact ContDiff.sum fun j _ => (he j).mul (contDiff_apply ℝ (fun _ : Axis n => ℝ) (w j))

theorem profile_C {m : WithTop ℕ∞} (hd : ContDiff ℝ m D) : ContDiff ℝ m (profile D) := by
  unfold profile
  simp only [dotProduct]
  exact ContDiff.neg (ContDiff.sum fun i _ =>
    (contDiff_apply ℝ (fun _ : Axis n => ℝ) (w i)).mul (trans_mul_C hd i))

theorem metric_C {m : WithTop ℕ∞} (hd : ContDiff ℝ m D) (i j : Axis n) :
    ContDiff ℝ m (fun p => g D p i j) := by
  cases i <;> cases j <;> simp only [g] <;> first | exact profile_C hd | exact contDiff_const

theorem inverse_C {m : WithTop ℕ∞} (hd : ContDiff ℝ m D) (i j : Axis n) :
    ContDiff ℝ m (fun p => inverse D p i j) := by
  cases i <;> cases j <;> simp only [inverse] <;>
    first | exact (profile_C hd).neg | exact contDiff_const

theorem gamma_C1 (hd : ContDiff ℝ 2 D) (hs : ∀ t, (D t).IsSymm) (i j l : Axis n) :
    ContDiff ℝ 1 (fun p => gamma (g D) (inverse D) p i j l) := by
  have hd1 : ContDiff ℝ 1 D := hd.of_le (by norm_num)
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv] at hd
  simp only [gamma_profile hd.1 hs]
  cases i <;> cases j <;> cases l <;> simp only [coefficients] <;>
    first | exact contDiff_const | exact trans_mul_C hd1 _
          | exact (profile_C hd.2.2).neg.div_const 2

def AllPartials (G inv : MetricField n) : Prop :=
  (∀ p : Point n, ∀ i j k, HasDerivAt (fun s => G (Function.update p i s) j k)
    (dcoord i (fun z => G z j k) p) (p i)) ∧
  (∀ p : Point n, ∀ i j k l, HasDerivAt (fun s => gamma G inv (Function.update p i s) j k l)
    (dcoord i (fun z => gamma G inv z j k l) p) (p i))

theorem all_partials (hd : ContDiff ℝ 2 D) (hs : ∀ t, (D t).IsSymm) :
    AllPartials (g D) (inverse D) := by
  exact ⟨fun p i j k => slice_hasDerivAt ((metric_C hd j k).differentiable (by norm_num)) p i,
    fun p i j k l => slice_hasDerivAt ((gamma_C1 hd hs j k l).differentiable (by simp)) p i⟩

theorem vacuum_regular_iff (hd : ContDiff ℝ 2 D) (hs : ∀ t, (D t).IsSymm)
    (S : Set ℝ) :
    (AllPartials (g D) (inverse D) ∧
      ∀ p : Point n, p u ∈ S → ∀ i j, einstein (g D) (inverse D) p i j = 0) ↔
      ∀ t ∈ S, (D t).trace = 0 := by
  rw [and_iff_right (all_partials hd hs),vacuum_on_iff (hd.differentiable (by norm_num)) hs]

def covPartial (G inv T : MetricField n) (p : Point n) (i j k : Axis n) :=
  dcoord i (fun z => T z j k) p -
    sumN (fun l => gamma G inv p l i j * T p l k + gamma G inv p l i k * T p j l)

def divergence (G inv T : MetricField n) (p : Point n) (k : Axis n) :=
  sumN fun i => sumN fun j => inv p i j * covPartial G inv T p i j k

theorem radiation_parallel_form (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (ρ : ℝ → ℝ) (p : Point n) (i j k : Axis n) :
    covPartial (g D) (inverse D) (radiation ρ) p i j k =
      if i = u ∧ j = u ∧ k = u then deriv ρ (p u) else 0 := by
  cases i <;> cases j <;> cases k <;>
    simp [covPartial,sumN,gamma_profile hd hs,coefficients,radiation,dcoord]

theorem radiation_conserved (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (ρ : ℝ → ℝ) (p : Point n) (k : Axis n) :
    divergence (g D) (inverse D) (radiation ρ) p k = 0 := by
  simp [divergence,sumN,radiation_parallel_form hd hs,inverse]

theorem source_smooth (hd : ContDiff ℝ ∞ D) (κ : ℝ) (i j : Axis n) :
    ContDiff ℝ ∞ (fun p : Point n => radiation (fun t => (D t).trace / κ) p i j) := by
  have ht : ContDiff ℝ ∞ (fun t => (D t).trace) :=
    (traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.contDiff.comp hd
  cases i <;> cases j <;> simp only [radiation] <;> try exact contDiff_const
  exact (ht.comp (show ContDiff ℝ ∞ (fun p : Point n => p u) by fun_prop)).div_const κ

theorem source_regular (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ T : MetricField n,
      (∀ i j, ContDiff ℝ ∞ (fun p => T p i j)) ∧
      (∀ p i j, einstein (g D) (inverse D) p i j = κ * T p i j) ∧
      (∀ p k, divergence (g D) (inverse D) T p k = 0) ∧
      (∀ p, NullNonnegative (g D) T p ↔ 0 ≤ (D (p u)).trace) ∧
      ∀ S : MetricField n, (∀ p i j, einstein (g D) (inverse D) p i j = κ * S p i j) → S = T := by
  have hd' := hd.differentiable (by simp)
  refine ⟨_,source_smooth hd κ,(source_iff hd' hs κ hκ.ne' _).mpr rfl,
    radiation_conserved hd' hs _,?_,fun S => (source_iff hd' hs κ hκ.ne' S).mp⟩
  intro p
  rw [radiation_nec_iff]
  rw [le_div_iff₀ hκ,zero_mul]

end Gravity.Plane
