import Gpt.GravityParallel

/-!
Parallel Jacobi tensors launched from a vertex. The Wronskian is
derived from the equation and the one initial displacement condition.
Only the inspected inner segment needs to have nonzero determinant.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a b L : ℝ} {D J V : ℝ → Mat n}

def FromVertex (D J V : ℝ → Mat n) (a b : ℝ) : Prop :=
  J a = 0 ∧ V a = 1 ∧ ∀ t ∈ Icc a b,
    HasDerivAt J (V t) t ∧ HasDerivAt V (-(D t * J t)) t

def flipLinear (n : ℕ) : Mat n →ₗ[ℝ] Mat n where
  toFun M := Mᵀ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flip_deriv {M : Mat n} {t : ℝ} (hd : HasDerivAt J M t) :
    HasDerivAt (fun s => (J s)ᵀ) Mᵀ t :=
  (flipLinear n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

theorem FromVertex.wronskian (h : FromVertex D J V a b) (hs : ∀ t, (D t).IsSymm)
    (t : ℝ) (ht : t ∈ Icc a b) : (J t)ᵀ * V t = (V t)ᵀ * J t := by
  let W (s : ℝ) := (J s)ᵀ * V s - (V s)ᵀ * J s
  have hd : ∀ x ∈ uIcc a t, HasDerivAt W 0 x := by
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    obtain ⟨dj, dv⟩ := h.2.2 x ⟨hx.1, hx.2.trans ht.2⟩
    have d := ((flip_deriv dj).fun_mul dv).sub ((flip_deriv dv).fun_mul dj)
    have he : (V x)ᵀ * V x + (J x)ᵀ * -(D x * J x) -
        ((-(D x * J x))ᵀ * J x + (V x)ᵀ * V x) = 0 := by
      rw [transpose_neg, transpose_mul, show (D x)ᵀ = D x from hs x]
      noncomm_ring
    rw [he] at d
    exact d
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W) (f' := fun _ => 0)
    hd intervalIntegrable_const
  simpa only [W, h.1, transpose_zero, zero_mul, mul_zero, sub_zero, intervalIntegral.integral_zero,
    eq_comm (a := (0 : Mat n)), sub_eq_zero] using hz

def radius (J V : ℝ → Mat n) (t : ℝ) := V t * (J t)⁻¹

theorem radius_symm {t : ℝ} (hw : (J t)ᵀ * V t = (V t)ᵀ * J t)
    (hu : IsUnit (J t).det) : (radius J V t).IsSymm := by
  have hh := congrArg (fun M => (J t)ᵀ⁻¹ * M * (J t)⁻¹) hw
  change (J t)ᵀ⁻¹ * ((J t)ᵀ * V t) * (J t)⁻¹ =
    (J t)ᵀ⁻¹ * ((V t)ᵀ * J t) * (J t)⁻¹ at hh
  rw [nonsing_inv_mul_cancel_left _ _ (isUnit_det_transpose _ hu),
    Matrix.mul_assoc ((J t)ᵀ⁻¹) ((V t)ᵀ * J t), mul_nonsing_inv_cancel_right _ _ hu] at hh
  change (V t * (J t)⁻¹)ᵀ = V t * (J t)⁻¹
  rw [transpose_mul, transpose_nonsing_inv]
  exact hh.symm

theorem inv_deriv {M : Mat n} {t : ℝ} (hd : HasDerivAt J M t)
    (hu : IsUnit (J t)) :
    HasDerivAt (fun s => (J s)⁻¹) (-((J t)⁻¹ * M * (J t)⁻¹)) t := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt_of_eq t hd hu.unit_spec
  have hi : ((hu.unit⁻¹ : (Mat n)ˣ) : Mat n) = (J t)⁻¹ := by
    rw [← Ring.inverse_unit, hu.unit_spec, Matrix.nonsing_inv_eq_ringInverse]
  change HasDerivAt (fun s => Ring.inverse (J s))
    (-(((hu.unit⁻¹ : (Mat n)ˣ) : Mat n) * M * ((hu.unit⁻¹ : (Mat n)ˣ) : Mat n))) t at h
  rw [hi] at h
  simp only [Matrix.nonsing_inv_eq_ringInverse] at h ⊢
  exact h

theorem FromVertex.beam (h : FromVertex D J V a b) (hs : ∀ t, (D t).IsSymm)
    (ha : a ≤ -L) (hb : L ≤ b) (hreg : ∀ t ∈ Icc (-L) L, (J t).det ≠ 0) :
    Beam L (radius J V) D := by
  intro t ht
  have hsub : t ∈ Icc a b := Icc_subset_Icc ha hb ht
  have hu := isUnit_iff_ne_zero.mpr (hreg t ht)
  refine ⟨radius_symm (h.wronskian hs t hsub) hu, ?_⟩
  obtain ⟨dj, dv⟩ := h.2.2 t hsub
  have di := inv_deriv dj ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  have he := dv.fun_mul di
  have eq : -(D t * J t) * (J t)⁻¹ + V t * -((J t)⁻¹ * V t * (J t)⁻¹) =
      -(radius J V t * radius J V t + D t) := by
    rw [neg_mul, mul_nonsing_inv_cancel_right _ _ hu]
    unfold radius
    noncomm_ring
  rw [eq] at he
  exact he

end Gravity.Parallel
