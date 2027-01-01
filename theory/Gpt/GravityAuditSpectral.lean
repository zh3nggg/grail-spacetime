import Gpt.GravityParallel
import Gpt.GravityLagrange
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
Matrix endpoint estimate in affine length. For historical comparison,
Coles and Kinyon, Rocky Mountain J. Math. 24 (1994), proof of Theorem 2.3,
(16)--(18) use an inverse-trace estimate for weighted one-end means.
Here the high set uses the unaveraged primitive on a finite interval.
The witness direction is free to vary from point to point.
-/

noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-- A Rayleigh quotient at least c. No normalization is required. -/
def MatrixHigh (c : ℝ) (M : Mat n) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)

theorem frobenius_mulVec_le (A : Mat n) (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (Aᵀ * A).trace * (x ⬝ᵥ x) := by
  rw [trace_mul_comm, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [Matrix.mulVec, dotProduct, Matrix.diag_apply, Matrix.mul_apply,
    transpose_apply, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

theorem spectral_trace_bound {Z F : Mat n} (hz : Z.PosDef) (hf : F.IsSymm)
    (h : ¬ (Z - F).PosDef) :
    1 ≤ (Z⁻¹ * (F * F) * Z⁻¹).trace := by
  have hh : (Z - F).IsHermitian := hz.isHermitian.sub (by
    change Fᴴ = F
    simpa using hf.eq)
  obtain ⟨i, hi⟩ := not_forall.mp (mt hh.posDef_iff_eigenvalues_pos.mpr h)
  let x := (hh.eigenvectorBasis i).ofLp
  have hx : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| hh.eigenvectorBasis.orthonormal.ne_zero i
  have ha : 0 ≤ -hh.eigenvalues i := neg_nonneg.mpr (le_of_not_gt hi)
  have he : F *ᵥ x = Z *ᵥ x + (-hh.eigenvalues i) • x := by
    have hh' := hh.mulVec_eigenvectorBasis i
    rw [Matrix.sub_mulVec] at hh'
    rw [neg_smul, ← sub_eq_add_neg, ← hh', sub_sub_cancel]
  have hp : 0 < x ⬝ᵥ (Z *ᵥ x) := by simpa using hz.dotProduct_mulVec_pos hx
  have hn : 0 < (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg ((Z *ᵥ x) i)) ?_
    intro he'
    have hzx := dotProduct_self_eq_zero.mp he'.symm
    rw [hzx, dotProduct_zero] at hp
    exact lt_irrefl _ hp
  have hl : (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) ≤ (F *ᵥ x) ⬝ᵥ (F *ᵥ x) := by
    rw [he, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_comm (Z *ᵥ x) x]
    simp only [smul_eq_mul]
    have hn' : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg ha hp.le))
      (add_nonneg (mul_nonneg ha hp.le) (mul_nonneg ha (mul_nonneg ha hn')))
  have hi' := frobenius_mulVec_le (F * Z⁻¹) (Z *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit), Matrix.mul_one,
      transpose_mul, hz.inv.isHermitian.isSymm.eq, hf.eq] at hi'
  have he' : (Z⁻¹ * F) * (F * Z⁻¹) = Z⁻¹ * (F * F) * Z⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [he'] at hi'
  exact (mul_le_mul_iff_left₀ hn).mp (by rw [one_mul]; exact hl.trans hi')

private def testLinear (x : Fin n → ℝ) : Mat n →ₗ[ℝ] ℝ where
  toFun M := x ⬝ᵥ (M *ᵥ x)
  map_add' A B := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

theorem integral_psd {P : ℝ → Mat n} {t : ℝ} (ht : 0 ≤ t)
    (hp : Continuous P) (hs : ∀ s ∈ Icc 0 t, (P s).PosSemidef) :
    (∫ s in 0..t, P s).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have he := (flipLinear n).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) (hp.intervalIntegrable 0 t)
    change (∫ s in 0..t, (P s)ᵀ) = (∫ s in 0..t, P s)ᵀ at he
    have hh : (∫ s in 0..t, P s)ᵀ = (∫ s in 0..t, P s) := by
      rw [← he]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      exact fun s h => (hs s h).isHermitian.isSymm.eq
    change (∫ s in 0..t, P s)ᴴ = _
    simpa using hh
  · intro x
    have he := (testLinear x).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) (hp.intervalIntegrable 0 t)
    change (∫ s in 0..t, x ⬝ᵥ (P s *ᵥ x)) = x ⬝ᵥ ((∫ s in 0..t, P s) *ᵥ x) at he
    rw [star_trivial, ← he]
    apply intervalIntegral.integral_nonneg ht
    exact fun s h => by simpa using (hs s h).dotProduct_mulVec_nonneg x

private theorem mul_self_psd {F : Mat n} (hs : F.IsSymm) : (F * F).PosSemidef := by
  have he : Fᴴ = F := by simpa using hs.eq
  simpa only [he] using (Matrix.posSemidef_conjTranspose_mul_self F)

private theorem reg_trace {c : ℝ} (hc : 0 < c) :
    ((c • (1 : Mat n))⁻¹).trace = n / c := by
  let _ : Invertible c := invertibleOfNonzero hc.ne'
  rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, Matrix.trace_smul]
  simp [div_eq_mul_inv, mul_comm]

private theorem diff_high {Z F : Mat n} {c : ℝ} (h : MatrixHigh c (F - Z)) :
    ¬ (c • (1 : Mat n) + Z - F).PosDef := by
  obtain ⟨x, hx, hr⟩ := h
  intro hp
  have hh := hp.dotProduct_mulVec_pos hx
  rw [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at hh
  rw [Matrix.sub_mulVec, dotProduct_sub] at hr
  linarith

private theorem integral_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : ℝ → E} (hp : Continuous P) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in 0..x, P s) (P t) t :=
  intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt

/-- Closed superlevel cover. The derivative of the negative inverse
trace controls the high set without selecting a continuous eigenvector. -/
theorem matrix_high_cover_continuous {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    {F : ℝ → Mat n} (hF : Continuous F) (hs : ∀ t, (F t).IsSymm) :
    ∃ S : Set ℝ, IsClosed S ∧ S ⊆ Icc 0 L ∧ volume S ≤ ENNReal.ofReal ((n : ℝ) / c) ∧
      ∀ t ∈ Icc 0 L, MatrixHigh c (F t - ∫ s in 0..t, F s * F s) → t ∈ S := by
  let Q : ℝ → Mat n := fun t => F t * F t
  have hQ : Continuous Q := hF.mul hF
  have hps : ∀ t, (Q t).PosSemidef := fun t => mul_self_psd (hs t)
  let Z (t : ℝ) := c • (1 : Mat n) + ∫ s in 0..t, Q s
  have Zp : ∀ t, 0 ≤ t → (Z t).PosDef := by
    intro t ht
    exact (Matrix.PosDef.one.smul hc).add_posSemidef
      (integral_psd ht hQ (fun s _ => hps s))
  have Zd : ∀ t, HasDerivAt Z (Q t) t := fun t =>
    (integral_diff hQ t).const_add (c • (1 : Mat n))
  have Ii : ContinuousOn (fun t => (Z t)⁻¹) (Icc 0 L) := fun t ht =>
    (inv_deriv (Zd t) (Zp t ht.1).isUnit).continuousAt.continuousWithinAt
  let g (t : ℝ) := ((Z t)⁻¹ * Q t * (Z t)⁻¹).trace
  have hg : ContinuousOn g (Icc 0 L) :=
    (traceLinearMap (Fin n) ℝ ℝ).continuous_of_finiteDimensional.comp_continuousOn
      ((Ii.mul hQ.continuousOn).mul Ii)
  have gp : ∀ t ∈ Icc 0 L, 0 ≤ g t := by
    intro t ht
    have hh := ((hps t).conjTranspose_mul_mul_same (Z t)⁻¹).trace_nonneg
    rw [(Zp t ht.1).inv.isHermitian.eq] at hh
    exact hh
  have gd : ∀ t ∈ uIcc 0 L, HasDerivAt (fun s => -((Z s)⁻¹).trace) (g t) t := by
    rw [uIcc_of_le hL]
    intro t ht
    have h := (trace_deriv (inv_deriv (Zd t) (Zp t ht.1).isUnit)).neg
    rw [trace_neg, neg_neg] at h
    exact h
  let S := {t ∈ Icc 0 L | 1 ≤ g t}
  have sub : S ⊆ Icc 0 L := fun _ h => h.1
  have cl : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const hg
  refine ⟨S, cl, sub, ?_, fun t ht h => ⟨ht, spectral_trace_bound (Zp t ht.1) (hs t)
    (diff_high h)⟩⟩
  have fin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono sub) measure_Icc_lt_top).ne
  have hi : IntegrableOn g (Icc 0 L) volume := hg.integrableOn_Icc
  have base : (volume S).toReal ≤ n / c := by
    calc
      _ = ∫ _ in S, (1 : ℝ) := by simp [measureReal_def]
      _ ≤ ∫ t in S, g t := setIntegral_mono_on (integrableOn_const fin) (hi.mono_set sub)
        cl.measurableSet (fun _ h => h.2)
      _ ≤ ∫ t in Icc 0 L, g t := setIntegral_mono_set hi
        (ae_restrict_of_forall_mem measurableSet_Icc gp) (Eventually.of_forall sub)
      _ = ∫ t in (0 : ℝ)..L, g t := by
        rw [intervalIntegral.integral_of_le hL, integral_Icc_eq_integral_Ioc]
      _ = -((Z L)⁻¹).trace - -((Z 0)⁻¹).trace :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt gd (hg.intervalIntegrable_of_Icc hL)
      _ ≤ n / c := by
        have hz : Z 0 = c • (1 : Mat n) := by simp [Z]
        rw [hz, reg_trace hc]
        linarith [(Zp L hL).inv.posSemidef.trace_nonneg]
  exact (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal base)

theorem matrix_high_cover {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    {F : ℝ → Mat n} (hF : ContinuousOn F (Icc 0 L)) (hs : ∀ t ∈ Icc 0 L, (F t).IsSymm) :
    ∃ S : Set ℝ, IsClosed S ∧ S ⊆ Icc 0 L ∧ volume S ≤ ENNReal.ofReal ((n : ℝ) / c) ∧
      ∀ t ∈ Icc 0 L, MatrixHigh c (F t - ∫ s in 0..t, F s * F s) → t ∈ S := by
  let G : ℝ → Mat n := fun t => F (projIcc 0 L hL t)
  have hg : Continuous G := hF.comp_continuous continuous_projIcc.subtypeVal
    (fun t => (projIcc 0 L hL t).property)
  have hgs : ∀ t, (G t).IsSymm := fun t => hs _ (projIcc 0 L hL t).property
  have he : EqOn G F (Icc 0 L) := by
    intro t ht
    simp [G, projIcc_of_mem hL ht]
  obtain ⟨S, hcl, hsub, hvol, hcov⟩ := matrix_high_cover_continuous hL hc hg hgs
  refine ⟨S, hcl, hsub, hvol, fun t ht h => hcov t ht ?_⟩
  have hi : (∫ s in 0..t, G s * G s) = (∫ s in 0..t, F s * F s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hst
    simp only [he (Icc_subset_Icc_right ht.2 hst)]
  rw [hi, he ht]
  exact h

theorem matrix_high_volume {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    {F : ℝ → Mat n} (hF : ContinuousOn F (Icc 0 L)) (hs : ∀ t ∈ Icc 0 L, (F t).IsSymm) :
    volume {t ∈ Icc 0 L | MatrixHigh c (F t - ∫ s in 0..t, F s * F s)} ≤
      ENNReal.ofReal ((n : ℝ) / c) := by
  obtain ⟨_, _, _, hvol, hcov⟩ := matrix_high_cover hL hc hF hs
  exact le_trans (measure_mono (fun t ht => hcov t ht.1 ht.2)) hvol

end Gravity.Parallel

