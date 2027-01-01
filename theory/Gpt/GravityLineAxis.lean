import Gpt.GravityPointFrame
import Gpt.GravityLineRate
import Mathlib.Analysis.Matrix.Spectrum

/-!
Prescribing the gap up to an overall positive scalar requires
only a constant negative diagonal model in an orthogonal frame.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b : ℝ} {M Q : Mat n} {d x : FieldVec n}

theorem real_diagonalization (hs : M.IsSymm) :
    ∃ (Q : Mat n) (r : FieldVec n), Qᵀ * Q = 1 ∧ M = Qᵀ * diagonal r * Q := by
  let h := Matrix.isHermitian_iff_isSymm.mpr hs
  let U : Mat n := h.eigenvectorUnitary
  have he : star U = Uᵀ := by ext i j; simp
  refine ⟨Uᵀ,h.eigenvalues,?_,?_⟩
  · rw [transpose_transpose,← he]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  · rw [transpose_transpose,← he]
    have hh := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] at hh
    exact hh

theorem positive_diagonalization (hs : M.IsSymm)
    (hp : ∀ x : FieldVec n, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    ∃ (Q : Mat n) (r : FieldVec n), Qᵀ * Q = 1 ∧
      M = Qᵀ * diagonal r * Q ∧ ∀ i, 0 < r i := by
  obtain ⟨Q,r,hQ,hM⟩ := real_diagonalization hs
  refine ⟨Q,r,hQ,hM,?_⟩
  intro i
  have he : Q *ᵥ (Qᵀ *ᵥ basis i) = basis i := by
    rw [mulVec_mulVec,mul_eq_one_comm.mp hQ,one_mulVec]
  have hn : Qᵀ *ᵥ basis i ≠ 0 := by
    intro hh
    rw [hh,mulVec_zero] at he
    have hi := congrFun he i
    simp [basis] at hi
  have hh := hp _ hn
  rw [hM,inFrame_dot,he,basis_dot,mulVec_diagonal] at hh
  simpa [basis] using hh

theorem simultaneous_channels {r : FieldVec n} (hr : ∀ i, 0 < r i) :
    ∃ (k : ℝ) (d : FieldVec n), 0 < k ∧ (∀ i, 1 ≤ d i) ∧
      ∀ i, channelRate (d i) 1 - channelRate (d i) 2 = k * r i := by
  let k := channelGap 1 / (1 + ‖r‖)
  have hk : 0 < k := div_pos channel_one_pos (by positivity)
  have hh (i : Fin n) : k * r i ≤ channelGap 1 := by
    have he : r i ≤ 1 + ‖r‖ := by
      have hi := norm_le_pi_norm r i
      rw [Real.norm_eq_abs,abs_of_pos (hr i)] at hi
      linarith
    have hf := mul_le_mul_of_nonneg_left he hk.le
    rwa [show k * (1 + ‖r‖) = channelGap 1 from div_mul_cancel₀ _ (by positivity)] at hf
  choose d hd he using fun i => channel_calibrate (mul_pos hk (hr i)) (hh i)
  exact ⟨k,d,hk,hd,he⟩

end Gravity.Plane
