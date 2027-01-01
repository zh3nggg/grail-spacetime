import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.EReal.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.LiminfLimsup
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sequences

/-!
# Jacobi fields, matrix beams and comparison on finite intervals
-/

noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ} {M : Mat n}

def eval (i j : Fin n) : Mat n →ₗ[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_deriv {F : ℝ → Mat n} {t : ℝ} (hd : HasDerivAt F M t) (i j : Fin n) :
    HasDerivAt (fun s => F s i j) (M i j) t :=
  (eval i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

def Beam (L : ℝ) (B D : ℝ → Mat n) : Prop :=
  ∀ t ∈ Icc (-L) L, (B t).IsSymm ∧ HasDerivAt B (-(B t * B t + D t)) t

variable {L : ℝ} {B D : ℝ → Mat n}

end Gravity.Parallel
end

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
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b s : ℝ} {D J V : ℝ → Mat n}

def Field (D : ℝ → Mat n) (y : Fin n → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ i, ContinuousOn (y i) (Icc a b) ∧ ∀ t ∈ Ioo a b,
    DifferentiableAt ℝ (y i) t ∧
    HasDerivAt (deriv (y i)) (-((D t *ᵥ fun j => y j t) i)) t

def Conjugate (D : ℝ → Mat n) (a b : ℝ) : Prop :=
  a < b ∧ ∃ y, Field D y a b ∧ (∀ i, y i a = 0) ∧ (∀ i, y i b = 0) ∧
    ∃ i t, t ∈ Icc a b ∧ y i t ≠ 0

def action (v : Fin n → ℝ) (i : Fin n) : Mat n →ₗ[ℝ] ℝ where
  toFun M := (M *ᵥ v) i
  map_add' _ _ := by simp [Matrix.add_mulVec]
  map_smul' _ _ := by simp [Matrix.smul_mulVec]

theorem action_deriv {M : Mat n} {t : ℝ} (hd : HasDerivAt J M t)
    (v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun z => (J z *ᵥ v) i) ((M *ᵥ v) i) t :=
  (action v i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

theorem FromVertex.field (h : FromVertex D J V a b) (hs : s ≤ b) (v : Fin n → ℝ) :
    Field D (fun i z => (J z *ᵥ v) i) a s := by
  intro i
  have hd : ∀ t ∈ Icc a s, HasDerivAt (fun z => (J z *ᵥ v) i) ((V t *ᵥ v) i) t :=
    fun t ht => action_deriv (h.2.2 t (Icc_subset_Icc_right hs ht)).1 v i
  refine ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt, ?_⟩
  intro t ht
  have hh := action_deriv (h.2.2 t (Icc_subset_Icc_right hs (Ioo_subset_Icc_self ht))).2 v i
  rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec] at hh
  refine ⟨(hd t (Ioo_subset_Icc_self ht)).differentiableAt,
    hh.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact (hd z (Ioo_subset_Icc_self hz)).deriv

theorem FromVertex.conjugate (h : FromVertex D J V a b) (ha : a < s) (hs : s ≤ b)
    (he : (J s).det = 0) : Conjugate D a s := by
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  refine ⟨ha, _, h.field hs v, fun i => by simp [h.1], fun i => by simp [hz], ?_⟩
  by_contra! hzero
  apply hv
  funext i
  have h₀ : a ∈ Icc a s := left_mem_Icc.mpr ha.le
  have d := action_deriv (h.2.2 a (left_mem_Icc.mpr (ha.le.trans hs))).1 v i
  rw [h.2.1, one_mulVec] at d
  have hd : HasDerivWithinAt (fun _ => (0:ℝ)) (v i) (Icc a s) a :=
    d.hasDerivWithinAt.congr_of_mem (fun t ht => (hzero i t ht).symm) h₀
  have hu := (uniqueDiffOn_Icc ha).uniqueDiffWithinAt h₀
  exact (hd.derivWithin hu).symm.trans ((hasDerivAt_const a (0:ℝ)).hasDerivWithinAt.derivWithin hu)

end Gravity.Parallel
end

noncomputable section
namespace Gravity.IVP
open Set MeasureTheory Real
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b K : ℝ} {F : ℝ → E → E}

theorem weight_cont (K : ℝ) : Continuous (fun t => exp (K*t)) :=
  (continuous_const.mul continuous_id').rexp

theorem weight_integral (K a b : ℝ) :
    (∫ t in a..b, exp (K*t)*K) = exp (K*b) - exp (K*a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (((weight_cont K).mul continuous_const).intervalIntegrable _ _)
  intro x _
  simpa only [mul_one, Pi.mul_apply] using ((hasDerivAt_id' x).const_mul K).exp

def lift (h : a ≤ b) (K : ℝ) (g : C(Icc a b, E)) (s : ℝ) : E :=
  exp (K*s) • g (projIcc a b h s)

theorem lift_cont (h : a ≤ b) (K : ℝ) (g : C(Icc a b, E)) :
    Continuous (lift h K g) :=
  (weight_cont K).smul (g.continuous.comp continuous_projIcc)

theorem lift_dist (h : a ≤ b) (K : ℝ) (f g : C(Icc a b, E)) (s : ℝ) :
    ‖lift h K f s - lift h K g s‖ ≤ exp (K*s) * dist f g := by
  unfold lift
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (exp_pos _).le

def solution (h : a ≤ b) (K : ℝ) (F : ℝ → E → E) (x : E) (g : C(Icc a b, E)) (t : ℝ) : E :=
  x + ∫ s in a..t, F s (lift h K g s)

def Along (F : ℝ → E → E) : Prop :=
  ∀ y : ℝ → E, Continuous y → Continuous (fun s => F s (y s))

variable [CompleteSpace E]

theorem solution_deriv (h : a ≤ b) (K : ℝ) (hF : Along F) (x : E) (g : C(Icc a b, E)) (t : ℝ) :
    HasDerivAt (solution h K F x g) (F t (lift h K g t)) t := by
  have hc := hF _ (lift_cont h K g)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

def transform (h : a ≤ b) (K : ℝ) (hF : Along F) (x : E) (g : C(Icc a b, E)) :
    C(Icc a b, E) where
  toFun t := exp (-(K*t)) • solution h K F x g t
  continuous_toFun := by
    have hc : Continuous (solution h K F x g) :=
      continuous_iff_continuousAt.mpr fun t => (solution_deriv h K hF x g t).continuousAt
    exact (((continuous_const.mul continuous_subtypeVal).neg).rexp).smul
      (hc.comp continuous_subtypeVal)

theorem contraction (h : a ≤ b) (hK : 0 < K) (hF : Along F) (x : E)
    (hl : ∀ s ∈ Icc a b, ∀ u v, ‖F s u - F s v‖ ≤ (K/2) * ‖u-v‖) :
    ContractingWith (1/2 : ℝ≥0) (transform h K hF x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  let d := dist f g / 2
  have hd : 0 ≤ d := by unfold d; positivity
  have cv : Continuous (fun s => exp (K*s) * K * d) :=
    ((weight_cont K).mul continuous_const).mul continuous_const
  have hi : ‖solution h K F x f t - solution h K F x g t‖ ≤
      ∫ s in a..t.val, exp (K*s) * K * d := by
    unfold solution
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((hF _ (lift_cont h K f)).intervalIntegrable _ _)
      ((hF _ (lift_cont h K g)).intervalIntegrable _ _)]
    refine intervalIntegral.norm_integral_le_of_norm_le t.property.1
      (Filter.Eventually.of_forall fun s hs => ?_) (cv.intervalIntegrable _ _)
    refine (hl s ⟨hs.1.le, hs.2.trans t.property.2⟩ _ _).trans ?_
    have he := mul_le_mul_of_nonneg_left (lift_dist h K f g s) (by positivity : 0 ≤ K/2)
    exact he.trans_eq (by unfold d; ring)
  rw [intervalIntegral.integral_mul_const d, weight_integral] at hi
  change dist (exp (-(K*t.val)) • solution h K F x f t)
      (exp (-(K*t.val)) • solution h K F x g t) ≤ _
  rw [dist_smul₀, Real.norm_of_nonneg (exp_pos _).le, dist_eq_norm, exp_neg,
    inv_mul_le_iff₀ (exp_pos _)]
  have he : (↑(1/2 : ℝ≥0) : ℝ) * dist f g = d := by push_cast; unfold d; ring
  rw [he]
  exact hi.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (exp_pos _).le) hd)

theorem exists_solution (h : a ≤ b) (hK : 0 < K) (hF : Along F) (x : E)
    (hl : ∀ s ∈ Icc a b, ∀ u v, ‖F s u - F s v‖ ≤ (K/2) * ‖u-v‖) :
    ∃ y : ℝ → E, y a = x ∧ ∀ t ∈ Icc a b, HasDerivAt y (F t (y t)) t := by
  have hc := contraction h hK hF x hl
  let g := hc.fixedPoint (transform h K hF x)
  have he : transform h K hF x g = g := hc.fixedPoint_isFixedPt
  refine ⟨solution h K F x g, by simp [solution], ?_⟩
  intro t ht
  have eq : lift h K g t = solution h K F x g t := by
    have e : exp (-(K*t)) • solution h K F x g t = g ⟨t, ht⟩ :=
      congrArg (fun w : C(Icc a b, E) => w ⟨t, ht⟩) he
    rw [lift, projIcc_of_mem h ht, ← e, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  exact eq ▸ solution_deriv h K hF x g t

end Gravity.IVP
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology NNReal ENat

variable {n : ℕ} {a b s : ℝ} {D : ℝ → Mat n}

abbrev FieldVec (n : ℕ) := Fin n → ℝ
abbrev FieldState (n : ℕ) := FieldVec n × FieldVec n

def fieldSystem (D : ℝ → Mat n) (t : ℝ) (z : FieldState n) : FieldState n :=
  (z.2, -(D t *ᵥ z.1))

def GlobalField (D : ℝ → Mat n) (y : ℝ → FieldVec n) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ t : ℝ, HasDerivAt (deriv y) (-(D t *ᵥ y t)) t

def GlobalConjugate (D : ℝ → Mat n) (a b : ℝ) : Prop :=
  a < b ∧ ∃ y : ℝ → FieldVec n, GlobalField D y ∧ y a = 0 ∧ y b = 0 ∧ y ≠ 0

private theorem field_along (hD : Continuous D) : IVP.Along (fieldSystem D) := by
  intro z hz
  exact hz.snd.prodMk (hD.matrix_mulVec hz.fst).neg

private theorem field_bound (hD : Continuous D) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ∀ u v,
      ‖fieldSystem D t u - fieldSystem D t v‖ ≤ K * ‖u-v‖ := by
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    hD.norm.continuousOn
  let K := max 1 ‖D s‖
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K, zero_lt_one.trans_le hk, fun t ht u v => ?_⟩
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_snd_le (u-v)).trans (le_mul_of_one_le_left (norm_nonneg _) hk)
  · change ‖-(D t *ᵥ u.1) - -(D t *ᵥ v.1)‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev, ← Matrix.mulVec_sub]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul ((hs ht).trans (le_max_right _ _)) (norm_fst_le (u-v))
        (norm_nonneg _) (zero_le_one.trans hk))

private theorem field_lip (hD : Continuous D) (hab : a ≤ b) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith K (fieldSystem D t) univ := by
  obtain ⟨K,hK,hl⟩ := field_bound hD hab
  refine ⟨⟨K,hK.le⟩, fun t ht => LipschitzWith.lipschitzOnWith
    (LipschitzWith.of_dist_le_mul fun x y => ?_)⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hl t ht x y

private theorem state_unique (hD : Continuous D) (hs : s ∈ Ioo a b)
    {f g : ℝ → FieldState n}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (fieldSystem D t (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (fieldSystem D t (g t)) t) (he : f s = g s) :
    EqOn f g (Ioo a b) := by
  obtain ⟨K,hK⟩ := field_lip hD (hs.1.trans hs.2).le
  exact ODE_solution_unique_of_mem_Ioo (v := fieldSystem D) (s := fun _ => univ)
    (fun t ht => hK t (Ioo_subset_Icc_self ht)) hs (fun t ht => ⟨hf t ht, trivial⟩)
    (fun t ht => ⟨hg t ht, trivial⟩) he

private theorem state_unique_right (hD : Continuous D) (hab : a ≤ b)
    {f g : ℝ → FieldState n}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (fieldSystem D t (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (fieldSystem D t (g t)) t) (he : f a = g a) :
    EqOn f g (Icc a b) := by
  obtain ⟨K,hK⟩ := field_lip hD hab
  exact ODE_solution_unique_of_mem_Icc_right (v := fieldSystem D) (s := fun _ => univ)
    (fun t ht => hK t (Ico_subset_Icc_self ht))
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial) he

private theorem state_local (hD : Continuous D) (hs : s ∈ Icc a b) (x : FieldState n) :
    ∃ z : ℝ → FieldState n, z s = x ∧
      ∀ t ∈ Icc a b, HasDerivAt z (fieldSystem D t (z t)) t := by
  obtain ⟨K,hK,hl⟩ := field_bound hD (hs.1.trans hs.2)
  let R (t : ℝ) (u : FieldState n) := -fieldSystem D (-t) u
  have hr : IVP.Along R := by
    intro z hz
    exact (hz.snd.prodMk ((hD.comp continuous_id'.neg).matrix_mulVec hz.fst).neg).neg
  have hback : ∀ t ∈ Icc (-s) (-a), ∀ u v, ‖R t u - R t v‖ ≤ (2*K/2) * ‖u-v‖ := by
    intro t ht u v
    unfold R
    rw [neg_sub_neg, norm_sub_rev, show 2*K/2 = K by ring]
    exact hl (-t) ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩ u v
  obtain ⟨g,hg,hg'⟩ := IVP.exists_solution (neg_le_neg hs.1) (by linarith : 0 < 2*K)
    hr x hback
  let f (t : ℝ) := g (-t)
  have hf : ∀ t ∈ Icc a s, HasDerivAt f (fieldSystem D t (f t)) t := by
    intro t ht
    have hh := (hg' (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩).scomp t (hasDerivAt_neg t)
    simpa [R, f, Function.comp_def] using! hh
  have hfor : ∀ t ∈ Icc a b, ∀ u v,
      ‖fieldSystem D t u - fieldSystem D t v‖ ≤ (2*K/2) * ‖u-v‖ := by
    rw [show 2*K/2 = K by ring]
    exact hl
  obtain ⟨z,hz,hz'⟩ := IVP.exists_solution (hs.1.trans hs.2) (by linarith : 0 < 2*K)
    (field_along hD) (f a) hfor
  have hh : EqOn z f (Icc a s) := state_unique_right hD hs.1
    (fun t ht => hz' t (Icc_subset_Icc_right hs.2 ht)) hf hz
  exact ⟨z, (hh (right_mem_Icc.mpr hs.1)).trans hg, hz'⟩

private def LocalValue (D : ℝ → Mat n) (s : ℝ) (x : FieldState n)
    (t : ℝ) (y : FieldState n) : Prop :=
  ∃ a b : ℝ, ∃ f : ℝ → FieldState n, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ f s = x ∧ f t = y ∧
    ∀ q ∈ Ioo a b, HasDerivAt f (fieldSystem D q (f q)) q

private theorem LocalValue.unique (hD : Continuous D) {t : ℝ} {x y z : FieldState n}
    (hy : LocalValue D s x t y) (hz : LocalValue D s x t z) : y = z := by
  obtain ⟨a,b,f,fs,ft,hf,hft,hf'⟩ := hy
  obtain ⟨c,d,g,gs,gt,hg,hgt,hg'⟩ := hz
  have hs : s ∈ Ioo (max a c) (min b d) := ⟨max_lt fs.1 gs.1, lt_min fs.2 gs.2⟩
  have ht : t ∈ Ioo (max a c) (min b d) := ⟨max_lt ft.1 gt.1, lt_min ft.2 gt.2⟩
  have hh : EqOn f g (Ioo (max a c) (min b d)) := state_unique hD hs
    (fun q hq => hf' q (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hq))
    (fun q hq => hg' q (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hq))
    (hf.trans hg.symm)
  exact hft.symm.trans ((hh ht).trans hgt)

theorem exists_global_state (hD : Continuous D) (s : ℝ) (x : FieldState n) :
    ∃ z : ℝ → FieldState n, z s = x ∧ ∀ t, HasDerivAt z (fieldSystem D t (z t)) t := by
  have hex : ∀ t, ∃ y, LocalValue D s x t y := by
    intro t
    let a := min s t - 1
    let b := max s t + 1
    have hs : s ∈ Ioo a b := ⟨by unfold a; linarith [min_le_left s t],
      by unfold b; linarith [le_max_left s t]⟩
    have ht : t ∈ Ioo a b := ⟨by unfold a; linarith [min_le_right s t],
      by unfold b; linarith [le_max_right s t]⟩
    obtain ⟨z,hz,hz'⟩ := state_local hD (Ioo_subset_Icc_self hs) x
    exact ⟨z t, a, b, z, hs, ht, hz, rfl, fun q hq => hz' q (Ioo_subset_Icc_self hq)⟩
  choose z hz using hex
  refine ⟨z, ?_, ?_⟩
  · obtain ⟨_,_,_,_,_,h₁,h₂,_⟩ := hz s
    exact h₂.symm.trans h₁
  · intro t
    obtain ⟨a,b,f,hs,ht,hf,hft,hf'⟩ := hz t
    have hh := hf' t ht
    rw [hft] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq
    exact LocalValue.unique hD (hz q) ⟨a,b,f,hs,hq,hf,rfl,hf'⟩

theorem globalField_of_state (hD : Continuous D) {z : ℝ → FieldState n}
    (h : ∀ t, HasDerivAt z (fieldSystem D t (z t)) t) :
    GlobalField D (fun t => (z t).1) := by
  let y (t : ℝ) := (z t).1
  let v (t : ℝ) := (z t).2
  have dy : ∀ t, HasDerivAt y (v t) t := fun t =>
    (ContinuousLinearMap.fst ℝ (FieldVec n) (FieldVec n)).hasFDerivAt.comp_hasDerivAt t (h t)
  have dv : ∀ t, HasDerivAt v (-(D t *ᵥ y t)) t := fun t =>
    (ContinuousLinearMap.snd ℝ (FieldVec n) (FieldVec n)).hasFDerivAt.comp_hasDerivAt t (h t)
  have hy : Differentiable ℝ y := fun t => (dy t).differentiableAt
  have hv : Differentiable ℝ v := fun t => (dv t).differentiableAt
  have hd : deriv y = v := funext fun t => (dy t).deriv
  have hdd : deriv v = fun t => -(D t *ᵥ y t) := funext fun t => (dv t).deriv
  change GlobalField D y
  refine ⟨?_, by rw [hd]; exact dv⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_deriv, hd]
  refine ⟨hy, by simp, contDiff_one_iff_deriv.mpr ⟨hv, ?_⟩⟩
  rw [hdd]
  exact (hD.matrix_mulVec hy.continuous).neg

theorem Field.extend {Y : Fin n → ℝ → ℝ} (h : Field D Y a b) (hD : Continuous D)
    (hab : a < b) :
    ∃ y : ℝ → FieldVec n, GlobalField D y ∧ ∀ t ∈ Icc a b, ∀ i, y t i = Y i t := by
  obtain ⟨s,has,hsb⟩ := exists_between hab
  let w (t : ℝ) : FieldState n := (fun i => Y i t, fun i => deriv (Y i) t)
  have hw : ∀ t ∈ Ioo a b, HasDerivAt w (fieldSystem D t (w t)) t := by
    intro t ht
    have d₁ : HasDerivAt (fun q i => Y i q) (w t).2 t :=
      hasDerivAt_pi.mpr fun i => ((h i).2 t ht).1.hasDerivAt
    have d₂ : HasDerivAt (fun q i => deriv (Y i) q) (-(D t *ᵥ (w t).1)) t :=
      hasDerivAt_pi.mpr fun i => ((h i).2 t ht).2
    exact d₁.prodMk d₂
  obtain ⟨z,hz,hz'⟩ := exists_global_state hD s (w s)
  have he : EqOn z w (Ioo a b) := state_unique hD ⟨has,hsb⟩ (fun t _ => hz' t) hw hz
  have hg := globalField_of_state hD hz'
  have hei : EqOn (fun t => (z t).1) (fun t i => Y i t) (Ioo a b) :=
    fun t ht => congrArg Prod.fst (he ht)
  have hec := hei.of_subset_closure hg.1.continuous.continuousOn
    (continuousOn_pi.mpr fun i => (h i).1) Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])
  exact ⟨_,hg,fun t ht i => congrFun (hec ht) i⟩

theorem GlobalField.field {y : ℝ → FieldVec n} (h : GlobalField D y) (a b : ℝ) :
    Field D (fun i t => y t i) a b := by
  intro i
  have hd := h.1.differentiable (by norm_num)
  have hi : ∀ t, HasDerivAt (fun q => y q i) (deriv y t i) t :=
    fun t => hasDerivAt_pi.mp (hd t).hasDerivAt i
  have he : deriv (fun q => y q i) = fun q => deriv y q i :=
    funext fun q => (hi q).deriv
  refine ⟨(continuous_apply i |>.comp h.1.continuous).continuousOn, ?_⟩
  intro t _
  refine ⟨(hi t).differentiableAt, ?_⟩
  rw [he]
  exact hasDerivAt_pi.mp (h.2 t) i

theorem GlobalField.vanish {y : ℝ → FieldVec n} (h : GlobalField D y) (hD : Continuous D)
    (hs : y s = 0) (hs' : deriv y s = 0) : y = 0 := by
  let z (t : ℝ) : FieldState n := (y t, deriv y t)
  have hz : ∀ t, HasDerivAt z (fieldSystem D t (z t)) t :=
    fun t => ((h.1.differentiable (by norm_num) t).hasDerivAt).prodMk (h.2 t)
  have hzero : ∀ t, HasDerivAt (fun _ => (0 : FieldState n)) (fieldSystem D t 0) t := by
    intro t
    simpa [fieldSystem] using! hasDerivAt_const t (0 : FieldState n)
  funext t
  let a := min s t - 1
  let b := max s t + 1
  have hsI : s ∈ Ioo a b := ⟨by unfold a; linarith [min_le_left s t],
    by unfold b; linarith [le_max_left s t]⟩
  have htI : t ∈ Ioo a b := ⟨by unfold a; linarith [min_le_right s t],
    by unfold b; linarith [le_max_right s t]⟩
  have hinit : z s = 0 := Prod.ext hs hs'
  have hh : EqOn z (fun _ => (0 : FieldState n)) (Ioo a b) := state_unique hD hsI
    (fun q _ => hz q) (fun q _ => hzero q) hinit
  exact congrArg Prod.fst (hh htI)

theorem conjugate_iff_global (hD : Continuous D) :
    Conjugate D a b ↔ GlobalConjugate D a b := by
  constructor
  · rintro ⟨hab,Y,h,ha,hb,i,t,ht,hne⟩
    obtain ⟨y,hy,he⟩ := h.extend hD hab
    refine ⟨hab,y,hy,funext (fun j => (he a (left_mem_Icc.mpr hab.le) j).trans (ha j)),
      funext (fun j => (he b (right_mem_Icc.mpr hab.le) j).trans (hb j)), ?_⟩
    intro heq
    apply hne
    rw [← he t ht i, heq]
    rfl
  · rintro ⟨hab,y,h,ha,hb,hne⟩
    refine ⟨hab,_,h.field a b,fun i => congrFun ha i,fun i => congrFun hb i,?_⟩
    by_contra! hzero
    obtain ⟨s,has,hsb⟩ := exists_between hab
    have hs : s ∈ Ioo a b := ⟨has,hsb⟩
    have hh : y =ᶠ[𝓝 s] (fun _ => (0 : FieldVec n)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact funext fun i => hzero i t (Ioo_subset_Icc_self ht)
    apply hne
    exact h.vanish hD hh.eq_of_nhds (hh.deriv_eq.trans (hasDerivAt_const s (0 : FieldVec n)).deriv)

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ}

theorem frobenius_mulVec_le (A : Mat n) (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (Aᵀ * A).trace * (x ⬝ᵥ x) := by
  rw [trace_mul_comm, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [Matrix.mulVec, dotProduct, Matrix.diag_apply, Matrix.mul_apply,
    transpose_apply, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {d : ℝ} {M : Mat n} {F : ℝ → Mat n} {x : Fin n → ℝ}

theorem self_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem self_pos (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (self_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

theorem pair_le_self (x : Fin n → ℝ) (i j : Fin n) : |x i * x j| ≤ x ⬝ᵥ x := by
  have he : ∀ k, x k * x k ≤ x ⬝ᵥ x := fun k =>
    Finset.single_le_sum (f := fun z => x z * x z)
      (fun z _ => mul_self_nonneg (x z)) (Finset.mem_univ k)
  rw [abs_le]
  constructor <;> nlinarith [he i, he j, sq_nonneg (x i + x j), sq_nonneg (x i - x j)]

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a b : ℝ} {D : ℝ → Mat n}

def jacobiSystem (D : ℝ → Mat n) (t : ℝ) (z : Mat n × Mat n) :=
  (z.2, -(D t * z.1))

theorem jacobi_along (hD : Continuous D) : IVP.Along (jacobiSystem D) := by
  intro z hz
  exact hz.snd.prodMk (hD.mul hz.fst).neg

theorem jacobi_lipschitz {K : ℝ} (hK : 1 ≤ K) {t : ℝ} (ht : ‖D t‖ ≤ K)
    (u v : Mat n × Mat n) :
    ‖jacobiSystem D t u - jacobiSystem D t v‖ ≤ K * ‖u-v‖ := by
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_snd_le (u-v)).trans (le_mul_of_one_le_left (norm_nonneg _) hK)
  · change ‖-(D t * u.1) - -(D t * v.1)‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev, ← mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ht (norm_fst_le (u-v)) (norm_nonneg _) (zero_le_one.trans hK))

theorem exists_vertex (hD : Continuous D) (hab : a ≤ b) :
    ∃ J V, FromVertex D J V a b := by
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    hD.norm.continuousOn
  let K := max 1 ‖D s‖
  have hk : 1 ≤ K := le_max_left _ _
  have hl : ∀ t ∈ Icc a b, ∀ u v,
      ‖jacobiSystem D t u - jacobiSystem D t v‖ ≤ (2*K/2) * ‖u-v‖ := by
    intro t ht
    rw [show 2*K/2 = K by ring]
    exact jacobi_lipschitz hk ((hs ht).trans (le_max_right _ _))
  obtain ⟨z, hz, hd⟩ := IVP.exists_solution hab (by linarith : 0 < 2*K)
    (jacobi_along hD) (0, 1) hl
  refine ⟨fun t => (z t).1, fun t => (z t).2, congrArg Prod.fst hz, congrArg Prod.snd hz, ?_⟩
  intro t ht
  exact ⟨(ContinuousLinearMap.fst ℝ (Mat n) (Mat n)).hasFDerivAt.comp_hasDerivAt t (hd t ht),
    (ContinuousLinearMap.snd ℝ (Mat n) (Mat n)).hasFDerivAt.comp_hasDerivAt t (hd t ht)⟩

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a d e r : ℝ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

def Long (D : ℝ → Mat n) : Prop :=
  ∀ K : ℝ, ∃ L, K ≤ L ∧ ∃ B, Beam L B D

def Target (D : ℝ → Mat n) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ a, a < -L → ∃ t ∈ Icc (-L) L, Conjugate D a t

theorem target_of_not_long (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (h : ¬ Long D) :
    Target D := by
  unfold Long at h
  push Not at h
  obtain ⟨K, hK⟩ := h
  let L := max K 1
  have hl : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨L, hl, ?_⟩
  intro a ha
  obtain ⟨J, V, hv⟩ := exists_vertex hD (by linarith : a ≤ L)
  have he : ∃ t ∈ Icc (-L) L, (J t).det = 0 := by
    by_contra! hreg
    exact hK L (le_max_left _ _) _ (hv.beam hs ha.le le_rfl hreg)
  obtain ⟨t, ht, hzero⟩ := he
  exact ⟨t, ht, hv.conjugate (ha.trans_le ht.1) ht.2 hzero⟩

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a L M : ℝ} {D B : ℝ → Mat n}

def quadLinear (x : Fin n → ℝ) : Mat n →ₗ[ℝ] ℝ where
  toFun A := x ⬝ᵥ (A *ᵥ x)
  map_add' A B := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

theorem quad_deriv {t : ℝ} {A : Mat n} (hd : HasDerivAt B A t) (x : Fin n → ℝ) :
    HasDerivAt (fun s => x ⬝ᵥ (B s *ᵥ x)) (x ⬝ᵥ (A *ᵥ x)) t :=
  (quadLinear x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

theorem quad_sq {A : Mat n} (hs : A.IsSymm) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ (A *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec x A, ← Matrix.mulVec_transpose, hs.eq]

private theorem self_nonneg_bound (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem compact_quad_lower (hD : Continuous D) (a : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-a) a, ∀ x : Fin n → ℝ,
      -(x ⬝ᵥ (D t *ᵥ x)) ≤ M * (x ⬝ᵥ x) := by
  have hc : Continuous (fun t => ((D t)ᵀ * D t).trace) :=
    (traceLinearMap (Fin n) ℝ ℝ).continuous_of_finiteDimensional.comp
      (((flipLinear n).continuous_of_finiteDimensional.comp hD).mul hD)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -a) (b := a)).bddAbove_image hc.continuousOn
  refine ⟨(1 + |K|) / 2, by positivity, ?_⟩
  intro t ht x
  have htk : ((D t)ᵀ * D t).trace ≤ |K| := (hK (mem_image_of_mem _ ht)).trans (le_abs_self K)
  have he := (frobenius_mulVec_le (D t) x).trans
    (mul_le_mul_of_nonneg_right htk (self_nonneg_bound x))
  have hs := self_nonneg_bound (x + D t *ᵥ x)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (D t *ᵥ x) x] at hs
  linarith

theorem operator_of_quad {A : Mat n} (hs : A.IsSymm) (hM : 0 < M)
    (h : ∀ x : Fin n → ℝ, |x ⬝ᵥ (A *ᵥ x)| ≤ M * (x ⬝ᵥ x)) (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ M ^ 2 * (x ⬝ᵥ x) := by
  have hp := (abs_le.mp (h (M • x + A *ᵥ x))).2
  have hn := (abs_le.mp (h (M • x - A *ᵥ x))).1
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, quad_sq hs x] at hp hn
  apply (mul_le_mul_iff_right₀ hM).mp
  linarith only [hp, hn]

private theorem complete_quad (x y : Fin n → ℝ) (r : ℝ) :
    2 * r * (x ⬝ᵥ y) - r ^ 2 * (y ⬝ᵥ y) ≤ x ⬝ᵥ x := by
  have hh := self_nonneg_bound (x - r • y)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_comm y x] at hh
  simp only [smul_eq_mul] at hh
  linarith

private theorem weighted_rate {t u : ℝ} (hb : Beam L B D) (ht : t ∈ Icc (-L) L)
    (hu : |t - u| ≤ 1) (hm : 0 ≤ M) (x : Fin n → ℝ)
    (hd : -(x ⬝ᵥ (D t *ᵥ x)) ≤ M * (x ⬝ᵥ x)) :
    ∃ r : ℝ, HasDerivAt (fun s => (s - u) ^ 2 * (x ⬝ᵥ (B s *ᵥ x))) r t ∧
      r ≤ (1 + M) * (x ⬝ᵥ x) := by
  obtain ⟨hs, he⟩ := hb t ht
  have hh := ((((hasDerivAt_id' t).sub_const u).pow 2).fun_mul (quad_deriv he x))
  rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, quad_sq hs] at hh
  norm_num at hh
  refine ⟨_, hh, ?_⟩
  have hsq : (t - u) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hcost := (mul_le_mul_of_nonneg_left hd (sq_nonneg (t-u))).trans
    (mul_le_of_le_one_left (mul_nonneg hm (self_nonneg_bound x)) hsq)
  linarith only [hcost, complete_quad x (B t *ᵥ x) (t-u)]

private theorem weighted_unit {l r u : ℝ} (hb : Beam L B D) (hL : a + 1 ≤ L)
    (hl : -(a+1) ≤ l) (hr : r ≤ a+1) (hlen : r - l = 1)
    (hu : u ∈ Icc l r) (hm : 0 ≤ M) (x : Fin n → ℝ)
    (hd : ∀ s ∈ Icc (-(a+1)) (a+1), -(x ⬝ᵥ (D s *ᵥ x)) ≤ M * (x ⬝ᵥ x)) :
    (r-u)^2 * (x ⬝ᵥ (B r *ᵥ x)) - (l-u)^2 * (x ⬝ᵥ (B l *ᵥ x)) ≤
      (1 + M) * (x ⬝ᵥ x) := by
  let f (s : ℝ) := (s-u)^2 * (x ⬝ᵥ (B s *ᵥ x))
  have hg : ∀ t ∈ Icc l r, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ (1+M) * (x ⬝ᵥ x) := by
    intro t ht
    have hs : t ∈ Icc (-(a+1)) (a+1) := Icc_subset_Icc hl hr ht
    refine weighted_rate hb (Icc_subset_Icc (neg_le_neg hL) hL hs) ?_ hm x (hd t hs)
    exact abs_le.mpr ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
  have hf : ContinuousOn f (Icc l r) := by
    intro t ht
    obtain ⟨d, d', _⟩ := hg t ht
    exact d'.continuousAt.continuousWithinAt
  have hf' : DifferentiableOn ℝ f (Ioo l r) := by
    intro t ht
    obtain ⟨d, d', _⟩ := hg t (Ioo_subset_Icc_self ht)
    exact d'.differentiableAt.differentiableWithinAt
  have lr : l ≤ r := by linarith
  have hh : f r - f l ≤ (1+M) * (x ⬝ᵥ x) * (r-l) := by
    refine (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le hf ?_ ?_ l
      (left_mem_Icc.mpr lr) r (right_mem_Icc.mpr lr) lr
    · rwa [interior_Icc]
    · intro t ht
      obtain ⟨d, d', h⟩ := hg t (interior_subset ht)
      rwa [d'.deriv]
  rw [hlen, mul_one] at hh
  exact hh

theorem Beam.operator_bound (hL : a + 1 ≤ L) (hb : Beam L B D) (hm : 0 ≤ M)
    (hd : ∀ s ∈ Icc (-(a+1)) (a+1), ∀ x : Fin n → ℝ,
      -(x ⬝ᵥ (D s *ᵥ x)) ≤ M * (x ⬝ᵥ x)) (t : ℝ) (ht : t ∈ Icc (-a) a)
    (x : Fin n → ℝ) : (B t *ᵥ x) ⬝ᵥ (B t *ᵥ x) ≤ (1+M)^2 * (x ⬝ᵥ x) := by
  have htL : t ∈ Icc (-L) L := Icc_subset_Icc (neg_le_neg (by linarith : a ≤ L))
    (by linarith : a ≤ L) ht
  refine operator_of_quad (hb t htL).1 (by linarith : 0 < 1+M) ?_ x
  intro y
  have hp := weighted_unit (l := t-1) (r := t) (u := t-1) hb hL
    (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
    (left_mem_Icc.mpr (by linarith)) hm y (fun s hs => hd s hs y)
  have hn := weighted_unit (l := t) (r := t+1) (u := t+1) hb hL
    (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
    (right_mem_Icc.mpr (by linarith)) hm y (fun s hs => hd s hs y)
  exact abs_le.mpr ⟨by linarith only [hn], by linarith only [hp]⟩

theorem beam_bound (hD : Continuous D) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ} {B : ℝ → Mat n}, a + 1 ≤ L → Beam L B D →
      ∀ t ∈ Icc (-a) a, ∀ x : Fin n → ℝ,
        (B t *ᵥ x) ⬝ᵥ (B t *ᵥ x) ≤ C * (x ⬝ᵥ x) := by
  obtain ⟨M, hm, hd⟩ := compact_quad_lower hD (a+1)
  exact ⟨(1+M)^2, sq_pos_of_pos (by linarith), fun {_} {_} hL hb => hb.operator_bound hL hm hd⟩

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem Target.exists_pair (ht : Target D) : ∃ a b, Conjugate D a b := by
  obtain ⟨L, _, ht⟩ := ht
  obtain ⟨t, _, he⟩ := ht (-L-1) (by linarith)
  exact ⟨_, t, he⟩

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a b L t : ℝ} {D B : ℝ → Mat n} {y z : ℝ → FieldVec n}

theorem dot_deriv {u v : FieldVec n} (hy : HasDerivAt y u t)
    (hz : HasDerivAt z v t) :
    HasDerivAt (fun s => y s ⬝ᵥ z s) (u ⬝ᵥ z t + y t ⬝ᵥ v) t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hy i).mul (hasDerivAt_pi.mp hz i)

theorem product_deriv {M : Mat n} {u : FieldVec n} (hB : HasDerivAt B M t)
    (hy : HasDerivAt y u t) :
    HasDerivAt (fun s => B s *ᵥ y s) (M *ᵥ y t + B t *ᵥ u) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (entry_deriv hB i j).mul (hasDerivAt_pi.mp hy j)

def residual (B : ℝ → Mat n) (y : ℝ → FieldVec n) (s : ℝ) :=
  deriv y s - B s *ᵥ y s

theorem residual_deriv (hy : GlobalField D y) (hb : Beam L B D) (ht : t ∈ Icc (-L) L) :
    HasDerivAt (residual B y) (-(B t *ᵥ residual B y t)) t := by
  have hd := (hy.1.differentiable (by norm_num) t).hasDerivAt
  have h := (hy.2 t).fun_sub (product_deriv (hb t ht).2 hd)
  apply h.congr_deriv
  rw [residual, Matrix.neg_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  abel

theorem picone (hy : GlobalField D y) (hb : Beam L B D) (ht : t ∈ Icc (-L) L) :
    HasDerivAt (fun s => y s ⬝ᵥ residual B y s)
      (residual B y t ⬝ᵥ residual B y t) t := by
  have hd := (hy.1.differentiable (by norm_num) t).hasDerivAt
  apply (dot_deriv hd (residual_deriv hy hb ht)).congr_deriv
  rw [dotProduct_neg, Matrix.dotProduct_mulVec (y t) (B t), ← Matrix.mulVec_transpose,
    (hb t ht).1.eq, ← sub_eq_add_neg, ← sub_dotProduct]
  rfl

theorem endpoint_vanish {f g : ℝ → ℝ} (hab : a < b)
    (h : ∀ s ∈ Icc a b, HasDerivAt f (g s) s)
    (hp : ∀ s ∈ Icc a b, 0 ≤ g s) (ha : f a = 0) (hb : f b = 0) : g a = 0 := by
  have hm : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs => (h s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(h s (interior_subset hs)).deriv]
    exact hp s (interior_subset hs)
  have ia := left_mem_Icc.mpr hab.le
  have ib := right_mem_Icc.mpr hab.le
  have he : EqOn f (fun _ => 0) (Icc a b) := by
    intro s hs
    exact le_antisymm ((hm hs ib hs.2).trans_eq hb) (ha.symm.trans_le (hm ia hs hs.1))
  have hz : HasDerivWithinAt f 0 (Icc a b) a :=
    (hasDerivAt_const a (0:ℝ)).hasDerivWithinAt.congr he (he ia)
  have hu := uniqueDiffOn_Icc hab a ia
  exact ((h a ia).hasDerivWithinAt.derivWithin hu).symm.trans (hz.derivWithin hu)

theorem Beam.excludes (hb : Beam L B D) (hD : Continuous D)
    (hl : -L ≤ a) (hr : b ≤ L) : ¬ Conjugate D a b := by
  intro hc
  obtain ⟨hab,y,hy,ha,he,hn⟩ := (conjugate_iff_global hD).mp hc
  have hz := endpoint_vanish (g := fun s => residual B y s ⬝ᵥ residual B y s) hab
    (fun s hs => picone hy hb (Icc_subset_Icc hl hr hs))
    (fun _ _ => self_nonneg _) (by simp [ha]) (by simp [he])
  have hw : residual B y a = 0 := by
    by_contra h
    exact (self_pos h).ne' hz
  have h' : deriv y a = 0 := by simpa [residual, ha] using hw
  exact hn (hy.vanish hD ha h')

theorem conjugate_iff_not_long (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    (∃ a b, Conjugate D a b) ↔ ¬ Long D := by
  constructor
  · rintro ⟨a,b,hab⟩ hl
    obtain ⟨L,hL,B,hb⟩ := hl (max (-a) b)
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
    exact hb.excludes hD (by linarith : -L ≤ a) h₂ hab
  · exact fun h => (target_of_not_long hD hs h).exists_pair

end Gravity.Parallel
end
