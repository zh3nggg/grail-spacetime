import Gpt.GravityFlightError
import Mathlib.Topology.Instances.RealVectorSpace

/-!
Large negative translations have arbitrarily fine differences.
An increasing bijection intertwining these translations must be
affine. This step requires no choice of numerical vertical labels.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {a b : ℝ} {W : ℝ ≃o ℝ}

def Shift (W : ℝ ≃o ℝ) (r : ℝ) : Prop :=
  ∀ x, W (x+r) = W x + W r - W 0

theorem Shift.sub (ha : Shift W a) (hb : Shift W b) : Shift W (a-b) := by
  intro x
  have he := hb (x+(a-b))
  have hf := hb (a-b)
  rw [show x+(a-b)+b = x+a by ring,ha] at he
  rw [sub_add_cancel] at hf
  linarith

theorem shift_closed (W : ℝ ≃o ℝ) : IsClosed {r | Shift W r} := by
  have he : {r | Shift W r} = ⋂ x : ℝ, {r | W (x+r) = W x + W r - W 0} := by
    ext r
    simp [Shift]
  rw [he]
  refine isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact W.continuous.comp (continuous_const.add continuous_id)
  · exact (continuous_const.add W.continuous).sub continuous_const

theorem affine_of_shifts {f : ℝ → ℝ}
    (ho : ∀ᶠ s in atTop, Shift W (f s))
    (hf : Tendsto (fun s => f s + s) atTop (𝓝 0)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, W x = A*x + W 0 := by
  have hh (r : ℝ) : Shift W r := by
    have hg : Tendsto (fun t : ℝ => t+r) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have hm : Tendsto (fun t => f t - f (t+r)) atTop (𝓝 r) := by
      have ht := (hf.sub (hf.comp hg)).add_const r
      rw [sub_zero,zero_add] at ht
      exact ht.congr (fun t => by simp only [Function.comp_apply]; ring)
    exact (shift_closed W).mem_of_tendsto hm
      ((ho.and (hg.eventually ho)).mono fun _ h => h.1.sub h.2)
  let L : ℝ →+ ℝ :=
    { toFun := fun x => W x - W 0
      map_zero' := sub_self _
      map_add' := fun a b => by rw [hh b]; ring }
  have hc : Continuous L := W.continuous.sub continuous_const
  refine ⟨W 1 - W 0,sub_pos.mpr (W.strictMono zero_lt_one),fun x => ?_⟩
  have he := map_real_smul L hc x 1
  simp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smul_eq_mul,mul_one] at he
  linarith

theorem cross_asymptotic (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (i : Fin n) :
    Tendsto (fun t : ℝ =>
      crossDelay (flight (Reach (g D))) (basis i) (basis i) 0 t⁻¹ + t) atTop (𝓝 0) := by
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hd.norm.continuousOn
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hm : Tendsto (fun t : ℝ => ‖D r‖ * (t⁻¹)^2) atTop (𝓝 0) := by
    simpa using (hi.pow 2).const_mul ‖D r‖
  have hn : Tendsto (fun t : ℝ => 6 * ‖D r‖ * t⁻¹) atTop (𝓝 0) := by
    simpa using hi.const_mul (6 * ‖D r‖)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,hi.eventually (gt_mem_nhds zero_lt_one),
    hm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hn.eventually (gt_mem_nhds hε)] with t ht ht' hM hε'
  have ht₀ := inv_pos.mpr ht
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd ht₀ (ha _ _) (basis i) 0
  have hk : ∀ s ∈ Icc 0 t⁻¹, ‖D s‖ ≤ ‖D r‖ :=
    fun s hs' => hr ⟨hs'.1,hs'.2.trans (le_of_lt ht')⟩
  have hw := short_velocity hy ht₀ (by rw [h₀]; exact basis_norm i)
    (by rw [h₁]; simp) (norm_nonneg _) hk (by rw [sub_zero]; exact le_of_lt hM)
    (right_mem_Icc.mpr ht₀.le) i
  rw [Real.dist_eq,sub_zero,cross_velocity hd hs hb ha hy ht₀ h₀ h₁,basis_dot]
  apply lt_of_le_of_lt _ hε'
  simpa [h₀,h₁,basis,neg_div,sub_eq_add_neg] using hw

end Gravity.Plane
