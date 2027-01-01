import Gpt.RootShear

/-! All samples certify the same codimension-one positive subspace.
At one time every direction has a nonzero image under the tidal matrix. -/
noncomputable section
namespace Gravity.Parallel.Shear
open Matrix Set MeasureTheory Module
open scoped Matrix.Norms.Operator ContDiff

variable {n k : ℕ} {f : ℝ → ℝ} {Γ : ℝ → ℝ → Prop} (i : Fin n)

def ev (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_ker (hk : k < n) :
    k ≤ finrank ℝ (LinearMap.ker (ev i)) := by
  have a := (ev i).finrank_range_add_finrank_ker
  have b := (LinearMap.range (ev i)).finrank_le
  simp only [finrank_pi,Fintype.card_fin,finrank_self] at a b
  omega

theorem on_plane (x : Fin n → ℝ) (hx : x i = 0) (f : ℝ → ℝ) (t : ℝ) :
    field i f t *ᵥ x = isoR 1 f t • x := by
  ext j
  rw [component]
  by_cases hj : j = i
  · subst j
    simp [hx]
  · simp [row,hj]

theorem on_plane_cut (hf : ContDiff ℝ ∞ f) (x : Fin n → ℝ) (hx : x i = 0) (u v : ℝ) :
    x ⬝ᵥ (mCut (field i f) u v *ᵥ x) = cut (isoR 1 f) u v * (x ⬝ᵥ x) := by
  have h := (formLin x).toContinuousLinearMap.intervalIntegral_comp_comm (μ:=volume)
    ((smooth i hf).continuous.intervalIntegrable (-u) v)
  change (∫ t in -u..v, x ⬝ᵥ (field i f t *ᵥ x)) =
    x ⬝ᵥ (mCut (field i f) u v *ᵥ x) at h
  rw [← h]
  simp_rw [on_plane i x hx,dotProduct_smul,smul_eq_mul,intervalIntegral.integral_mul_const]
  rfl

theorem high (hk : k < n) (hf : ContDiff ℝ ∞ f) (hm : Mask Γ (isoR 1 f)) :
    ∃ r c : ℝ, 0 < c ∧ ∀ u v, Tail Γ r u v → KHigh k c (mCut (field i f) u v) := by
  obtain ⟨r,c,hc,h⟩ := hm
  refine ⟨r,c,hc,fun u v huv => ⟨_,dim_ker i hk,?_⟩⟩
  intro x hx
  rw [on_plane_cut i hf x hx]
  exact mul_le_mul_of_nonneg_right (h u v huv) (self_nonneg x)

theorem nonsingular (hn : 1 < n) (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < isoR 1 f t) :
    ∀ x : Fin n → ℝ, x ≠ 0 → field i f t *ᵥ x ≠ 0 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hw : weight n < 0 := sub_neg.mpr hn'
  have hc : isoR 1 (scaled n f) t < 0 := by
    rw [scaled_eq hf]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hw ht)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hw.le
        (Nat.cast_nonneg _)) (sq_nonneg _))
  intro x hx he
  apply hx
  ext j
  have h : (field i f t *ᵥ x) j = 0 := congrFun he j
  rw [component,row] at h
  split at h
  · exact (mul_eq_zero.mp h).resolve_left hc.ne
  · exact (mul_eq_zero.mp h).resolve_left ht.ne'

#print axioms high
#print axioms nonsingular
end Gravity.Parallel.Shear
