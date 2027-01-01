import Gpt.GravityMatrixInt
import Gpt.GravityBand
import Gpt.GravityConjugate

/-!
A fixed component of D x on a short interval charges the quadratic
energy in direction x. No sign requirement on xᵀ D x is imposed.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a L t r c C : ℝ} {D B : ℝ → Mat n} {x : Fin n → ℝ}

def charge (c r : ℝ) : ℝ :=
  min (r * ((c/2)*r/4)^2 / 1) ((c/2)*r/4)

theorem charge_pos (hc : 0 < c) (hr : 0 < r) : 0 < charge c r := by
  unfold charge
  positivity

theorem scalar_charge {f Q W : ℝ → ℝ}
    (hc : 0 < c) (hr : 0 < r) (ht : -a ≤ t) (ht' : t+3*r ≤ a)
    (hQ : Continuous Q) (hp : ∀ s, 0 ≤ Q s)
    (hf : ∀ s ∈ Icc (-a) a, f s ^ 2 ≤ Q s ∧ DifferentiableAt ℝ f s ∧
      |deriv f s + W s| ≤ c/2 + Q s)
    (hw : ∀ s ∈ Icc t (t+3*r), c ≤ W s) :
    charge c r ≤ cost Q a := by
  let W' (s : ℝ) := -deriv f s + Q s
  have hh : Probe 1 a Q f W' := by
    intro s hs
    obtain ⟨le, he, _⟩ := hf s hs
    refine ⟨by simpa only [one_mul], he, ?_⟩
    rw [show deriv f s + W' s = Q s by unfold W'; ring, abs_of_nonneg (hp s)]
  apply hh.local_bound zero_lt_one hQ hp le_rfl ht ht' (half_pos hc) hr
  intro s hs
  have hl := (abs_le.mp (hf s (Icc_subset_Icc ht ht' hs)).2.2).2
  unfold W'
  linarith [hw s hs]

theorem signed_charge {f Q W : ℝ → ℝ}
    (hc : 0 < c) (hr : 0 < r) (ht : -a ≤ t) (ht' : t+3*r ≤ a)
    (hQ : Continuous Q) (hp : ∀ s, 0 ≤ Q s)
    (hf : ∀ s ∈ Icc (-a) a, f s ^ 2 ≤ Q s ∧ DifferentiableAt ℝ f s ∧
      |deriv f s + W s| ≤ c/2 + Q s)
    (hw : (∀ s ∈ Icc t (t+3*r), c ≤ W s) ∨ ∀ s ∈ Icc t (t+3*r), c ≤ -W s) :
    charge c r ≤ cost Q a := by
  rcases hw with h | h
  · exact scalar_charge hc hr ht ht' hQ hp hf h
  · refine scalar_charge (f := -f) (W := -W) hc hr ht ht' hQ hp ?_ h
    intro s hs
    obtain ⟨le, hd, he⟩ := hf s hs
    exact ⟨by simpa only [Pi.neg_apply, neg_sq], hd.neg,
      by simpa only [deriv.neg, Pi.neg_apply, ← neg_add, abs_neg]⟩

def directional (B : ℝ → Mat n) (x : Fin n → ℝ) (s : ℝ) :=
  x ⬝ᵥ ((B s * B s) *ᵥ x)

theorem directional_eq {s : ℝ} (hs : (B s).IsSymm) :
    directional B x s = (B s *ᵥ x) ⬝ᵥ (B s *ᵥ x) := by
  rw [directional, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x (B s),
    ← Matrix.mulVec_transpose, hs.eq]

def formLin (x : Fin n → ℝ) : Mat n →ₗ[ℝ] ℝ where
  toFun A := x ⬝ᵥ (A *ᵥ x)
  map_add' A B := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

theorem Beam.directional_integral (h : Beam L B D) (ha : 0 ≤ a) (ha' : a ≤ L)
    (x : Fin n → ℝ) : cost (directional B x) a = x ⬝ᵥ (mEnergy B a *ᵥ x) := by
  have cc : ContinuousOn (fun s => B s * B s) (Icc (-a) a) :=
    (h.cont.mul h.cont).mono (Icc_subset_Icc (neg_le_neg ha') ha')
  exact (formLin x).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (cc.intervalIntegrable_of_Icc (by linarith))

theorem quadratic_cost {z q : ℝ} (hc : 0 < c) (hp : 0 ≤ q)
    (hz : z^2 ≤ C*q) : |z| ≤ c/2 + (1 + C/c)*q := by
  apply (mul_le_mul_iff_right₀ hc).mp
  have he : c * (c/2 + (1 + C/c) * q) = c^2/2 + c*q + C*q := by
    field_simp
    ring
  rw [he]
  nlinarith [sq_nonneg (|z| - c), sq_abs z, mul_nonneg hc.le hp]

theorem Beam.directional_point (h : Beam L B D) (ha' : a ≤ L)
    (hc : 0 < c) (hC : 0 < C)
    (hbound : ∀ s ∈ Icc (-a) a, ∀ y, (B s *ᵥ y) ⬝ᵥ (B s *ᵥ y) ≤ C * (y ⬝ᵥ y))
    (x : Fin n → ℝ) (i : Fin n) (s : ℝ) (hs : s ∈ Icc (-a) a) :
    (B s *ᵥ x) i ^ 2 ≤ (1+C/c) * directional B x s ∧
      DifferentiableAt ℝ (fun u => (B u *ᵥ x) i) s ∧
      |deriv (fun u => (B u *ᵥ x) i) s + (D s *ᵥ x) i| ≤ c/2 + (1+C/c) * directional B x s := by
  obtain ⟨sym, hd⟩ := h s (Icc_subset_Icc (neg_le_neg ha') ha' hs)
  have he := action_deriv hd x i
  rw [directional_eq sym]
  refine ⟨?_, he.differentiableAt, ?_⟩
  · have hh := pair_le_self (B s *ᵥ x) i i
    rw [abs_of_nonneg (mul_self_nonneg _), ← sq] at hh
    exact hh.trans (le_mul_of_one_le_left (self_nonneg _)
      (by linarith [div_pos hC hc] : 1 ≤ 1+C/c))
  · rw [he.deriv, Matrix.neg_mulVec, Matrix.add_mulVec, Pi.neg_apply, Pi.add_apply,
      ← Matrix.mulVec_mulVec, show ∀ u v : ℝ, -(u+v)+v = -u from by intros; ring,
      abs_neg]
    apply quadratic_cost hc (self_nonneg _)
    have hh := pair_le_self (B s *ᵥ (B s *ᵥ x)) i i
    rw [abs_of_nonneg (mul_self_nonneg _), ← sq] at hh
    exact hh.trans (hbound s hs _)

theorem Beam.charge_lower (h : Beam L B D) (ha : 0 ≤ a) (ha' : a ≤ L)
    (hc : 0 < c) (hC : 0 < C) (hr : 0 < r)
    (hbound : ∀ s ∈ Icc (-a) a, ∀ y, (B s *ᵥ y) ⬝ᵥ (B s *ᵥ y) ≤ C * (y ⬝ᵥ y))
    (i : Fin n) (ht : -a ≤ t) (ht' : t+3*r ≤ a)
    (hw : (∀ s ∈ Icc t (t+3*r), c ≤ (D s *ᵥ x) i) ∨ ∀ s ∈ Icc t (t+3*r), c ≤ -(D s *ᵥ x) i) :
    charge c r / (1 + C/c) ≤ x ⬝ᵥ (mEnergy B a *ᵥ x) := by
  let k := 1 + C/c
  have hk : 0 < k := by unfold k; positivity
  let π := projIcc (-a) a (by linarith : -a ≤ a)
  let q (s : ℝ) := k * directional B x (π s)
  have he : ∀ s ∈ Icc (-a) a, q s = k * directional B x s := by
    intro s hs
    simp [q, π, projIcc_of_mem _ hs]
  have cc : ContinuousOn (directional B x) (Icc (-a) a) :=
    (formLin x).continuous_of_finiteDimensional.comp_continuousOn
      ((h.cont.mul h.cont).mono (Icc_subset_Icc (neg_le_neg ha') ha'))
  have cq : Continuous q := continuous_const.mul
    (cc.comp_continuous continuous_projIcc.subtypeVal fun s => (π s).property)
  have qp : ∀ s, 0 ≤ q s := by
    intro s
    have hs := (h _ (Icc_subset_Icc (neg_le_neg ha') ha' (π s).property)).1
    unfold q
    rw [directional_eq hs]
    exact mul_nonneg hk.le (self_nonneg _)
  have hi : cost q a = k * (x ⬝ᵥ (mEnergy B a *ᵥ x)) := by
    rw [← h.directional_integral ha ha', cost, cost, cut, cut, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : -a ≤ a)]
    exact fun s hs => he s hs
  rw [div_le_iff₀' hk, ← hi]
  refine signed_charge (f := fun s => (B s *ᵥ x) i) (W := fun s => (D s *ᵥ x) i)
    hc hr ht ht' cq qp ?_ hw
  intro s hs
  rw [he s hs]
  exact h.directional_point ha' hc hC hbound x i s hs

end Gravity.Parallel
