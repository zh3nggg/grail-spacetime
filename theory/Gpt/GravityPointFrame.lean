import Gpt.GravitySheetOrigin

/-!
Rotation of the screen and translation by a vector annihilated
by the entire profile. The inverse is written out on the full
Brinkmann chart, as are both its derivative and the metric pullback.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {Q : Mat n} {a : FieldVec n} {p q : Point n}

def inFrame (Q : Mat n) (E : ℝ → Mat n) (t : ℝ) : Mat n := Qᵀ * E t * Q

theorem inFrame_cont (he : Continuous E) (Q : Mat n) : Continuous (inFrame Q E) :=
  ((continuous_const (y := Qᵀ)).mul he).mul (continuous_const (y := Q))

theorem inFrame_symm (ht : ∀ t, (E t).IsSymm) (Q : Mat n) (t : ℝ) :
    (inFrame Q E t).IsSymm := by
  unfold Matrix.IsSymm inFrame
  rw [transpose_mul,transpose_mul,transpose_transpose,(ht t).eq,Matrix.mul_assoc]

theorem inFrame_one (E : ℝ → Mat n) : inFrame 1 E = E := by
  funext t
  simp [inFrame]

theorem inFrame_inverse (hQ : Qᵀ * Q = 1) (E : ℝ → Mat n) :
    inFrame Qᵀ (inFrame Q E) = E := by
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  funext t
  simp only [inFrame,transpose_transpose]
  rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,hh,one_mul,Matrix.mul_assoc,hh,mul_one]

theorem inFrame_origin (hQ : Qᵀ * Q = 1) (ha : ∀ t, E t *ᵥ a = 0) (t : ℝ) :
    inFrame Q E t *ᵥ (-(Qᵀ *ᵥ a)) = 0 := by
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [inFrame,mulVec_neg,← mulVec_mulVec,mulVec_mulVec a,hh,one_mulVec,
    ← mulVec_mulVec,ha,mulVec_zero,neg_zero]

theorem inFrame_dot (Q : Mat n) (M : Mat n) (x y : FieldVec n) :
    x ⬝ᵥ ((Qᵀ * M * Q) *ᵥ y) = (Q *ᵥ x) ⬝ᵥ (M *ᵥ (Q *ᵥ y)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,Matrix.dotProduct_mulVec x Qᵀ,vecMul_transpose]

theorem frame_dot (hQ : Qᵀ * Q = 1) (x y : FieldVec n) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  simpa only [mul_one,hQ,one_mulVec] using (inFrame_dot Q 1 x y).symm

def spatialLinear (Q : Mat n) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (p u) (p v) (Q *ᵥ trans p)
    map_add' := by
      intro x y
      have hh : trans (x+y) = trans x + trans y := rfl
      funext i
      cases i with
      | u | v => rfl
      | w i => simp [co,hh,mulVec_add]
    map_smul' := by
      intro r x
      have hh : trans (r • x) = r • trans x := rfl
      funext i
      cases i with
      | u | v => rfl
      | w i => simp [co,hh,mulVec_smul] }

def spatial (Q : Mat n) (a : FieldVec n) (p : Point n) := spatialLinear Q p + co 0 0 a

theorem spatial_eq (Q : Mat n) (a : FieldVec n) (p : Point n) :
    spatial Q a p = co (p u) (p v) (Q *ᵥ trans p + a) := by
  funext i
  cases i with
  | u | v => exact add_zero _
  | w i => rfl

theorem spatial_smooth (Q : Mat n) (a : FieldVec n) : ContDiff ℝ ∞ (spatial Q a) :=
  (spatialLinear Q).contDiff.add contDiff_const

theorem spatial_deriv (Q : Mat n) (a : FieldVec n) (p : Point n) :
    HasFDerivAt (spatial Q a) (spatialLinear Q) p :=
  (spatialLinear Q).hasFDerivAt.add_const _

theorem spatial_left (hQ : Qᵀ * Q = 1) (a : FieldVec n) (p : Point n) :
    spatial Qᵀ (-(Qᵀ *ᵥ a)) (spatial Q a p) = p := by
  rw [spatial_eq,spatial_eq,trans_co,mulVec_add,mulVec_mulVec,hQ,one_mulVec,add_neg_cancel_right]
  exact co_trans p

theorem spatial_right (hQ : Qᵀ * Q = 1) (a : FieldVec n) (p : Point n) :
    spatial Q a (spatial Qᵀ (-(Qᵀ *ᵥ a)) p) = p := by
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [spatial_eq,spatial_eq,trans_co,mulVec_add,mulVec_neg,mulVec_mulVec,mulVec_mulVec,
    hh,one_mulVec,one_mulVec,neg_add_cancel_right]
  exact co_trans p

theorem spatial_pair (ht : ∀ t, (E t).IsSymm) (hQ : Qᵀ * Q = 1)
    (ha : ∀ t, E t *ᵥ a = 0) (p x y : Point n) :
    pair (g E) (spatial Q a p) (spatialLinear Q x) (spatialLinear Q y) =
      pair (g (inFrame Q E)) p x y := by
  rw [pair_formula,pair_formula]
  change profile E (spatial Q a p) * x u * y u - x u * y v - x v * y u +
    (Q *ᵥ trans x) ⬝ᵥ (Q *ᵥ trans y) = _
  rw [frame_dot hQ,spatial_eq]
  simp only [profile,co,trans_co,mulVec_add,ha,add_zero,add_dotProduct,inFrame,inFrame_dot,
    symm_dot (ht (p u)) a,zero_dotProduct]

theorem Reach.spatial (h : Reach (g (inFrame Q E)) p q) (ht : ∀ t, (E t).IsSymm)
    (hQ : Qᵀ * Q = 1) (ha : ∀ t, E t *ᵥ a = 0) :
    Reach (g E) (spatial Q a p) (spatial Q a q) := by
  obtain ⟨l,r,P,hl,rfl,rfl,hP,ht'⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  have hc : ContDiff ℝ 1 (Plane.spatial Q a) :=
    (spatial_smooth Q a).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hc.locallyLipschitz.locallyLipschitzOn
  refine ⟨l,r,Plane.spatial Q a ∘ P,hl,rfl,rfl,
    hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht'] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  refine ⟨_,(spatial_deriv Q a (P t)).comp_hasDerivAt t hk,hv.1,?_,hv.2.2⟩
  rw [Function.comp_apply,spatial_pair ht hQ ha]
  exact hv.2.1

theorem spatial_reach (ht : ∀ t, (E t).IsSymm) (hQ : Qᵀ * Q = 1)
    (ha : ∀ t, E t *ᵥ a = 0) (p q : Point n) :
    Reach (g (inFrame Q E)) p q ↔ Reach (g E) (spatial Q a p) (spatial Q a q) := by
  refine ⟨fun h => h.spatial ht hQ ha,fun h => ?_⟩
  have hi : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hQ
  rw [← inFrame_inverse hQ E] at h
  have hh := h.spatial (inFrame_symm ht Q) hi (inFrame_origin hQ ha)
  rwa [spatial_left hQ,spatial_left hQ] at hh

theorem shift_reach (ht : ∀ t, (E t).IsSymm) (ha : ∀ t, E t *ᵥ a = 0)
    (x y : FieldVec n) (p q : Label) :
    Reach (g E) (atLabel x p) (atLabel y q) ↔
      Reach (g E) (atLabel (x-a) p) (atLabel (y-a) q) := by
  have hQ : (1 : Mat n)ᵀ * 1 = 1 := by simp
  simpa only [inFrame_one,spatial_eq,atLabel,co,trans_co,one_mulVec,sub_add_cancel] using
    (spatial_reach ht hQ ha (atLabel (x-a) p) (atLabel (y-a) q)).symm

end Gravity.Plane
