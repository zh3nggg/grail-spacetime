import Gpt.GravityCausalCurve
import Gpt.GravityCausalJacobi

/-!
Quadratic null Hamilton-Jacobi potentials. For every global Jacobi
solution y, w = y' - By solves w' = -Bw and (y·w)' = |w|².
The corresponding test function is monotone on future causal curves.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {y : ℝ → FieldVec n}
  {p q k : Point n} {t : ℝ}

theorem c1_dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x z : E → FieldVec n} (hx : ContDiff ℝ 1 x) (hz : ContDiff ℝ 1 z) :
    ContDiff ℝ 1 (fun t => x t ⬝ᵥ z t) := by
  unfold dotProduct
  exact ContDiff.sum fun i _ => (contDiff_pi.mp hx i).mul (contDiff_pi.mp hz i)

theorem c1_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Mat n} {x : E → FieldVec n} (ha : ContDiff ℝ 1 A) (hx : ContDiff ℝ 1 x) :
    ContDiff ℝ 1 (fun t => A t *ᵥ x t) := by
  apply contDiff_pi.mpr
  intro i
  exact c1_dot (contDiff_pi.mpr fun j =>
    (eval i j).toContinuousLinearMap.contDiff.comp ha) hx

theorem beam_C1 (hd : Continuous D) (hb : WholeBeam B D) : ContDiff ℝ 1 B := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hb t).2.differentiableAt,?_⟩
  have he : deriv B = fun t => -(B t * B t + D t) := funext fun t => (hb t).2.deriv
  exact Continuous.congr ((hb.cont.mul hb.cont).add hd).neg (fun t => (congrFun he t).symm)

theorem residual_C1 (hd : Continuous D) (hb : WholeBeam B D) (hy : GlobalField D y) :
    ContDiff ℝ 1 (residual B y) :=
  hy.velocity_C1.sub (c1_apply (beam_C1 hd hb) hy.C1)

def height (B : ℝ → Mat n) (p : Point n) : ℝ :=
  2 * p v - trans p ⬝ᵥ (B (p u) *ᵥ trans p)

def barrier (B : ℝ → Mat n) (y : ℝ → FieldVec n) (p : Point n) : ℝ :=
  height B p - 2 * (trans p ⬝ᵥ residual B y (p u)) + y (p u) ⬝ᵥ residual B y (p u)

theorem trans_C1 : ContDiff ℝ 1 (trans : Point n → FieldVec n) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ _ (w i)

theorem height_C1 (hd : Continuous D) (hb : WholeBeam B D) :
    ContDiff ℝ 1 (height B) :=
  (contDiff_const.mul (contDiff_apply ℝ _ v)).sub (c1_dot trans_C1
    (c1_apply ((beam_C1 hd hb).comp (contDiff_apply ℝ _ u)) trans_C1))

theorem barrier_C1 (hd : Continuous D) (hb : WholeBeam B D) (hy : GlobalField D y) :
    ContDiff ℝ 1 (barrier B y) := by
  have hu : ContDiff ℝ 1 (fun p : Point n => p u) := contDiff_apply ℝ _ u
  have hw := (residual_C1 hd hb hy).comp hu
  exact ((height_C1 hd hb).sub (contDiff_const.mul (c1_dot trans_C1 hw))).add
    (c1_dot (hy.C1.comp hu) hw)

theorem symm_dot {A : Mat n} (h : A.IsSymm) (x z : FieldVec n) :
    x ⬝ᵥ (A *ᵥ z) = (A *ᵥ x) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec x A,← Matrix.mulVec_transpose,h.eq]

def slope (D : ℝ → Mat n) (p k : Point n) (m : FieldVec n) : ℝ :=
  2 * k v - 2 * (trans k ⬝ᵥ m) + k u * (m ⬝ᵥ m - profile D p)

theorem slope_identity (D : ℝ → Mat n) (p k : Point n) (m : FieldVec n) :
    k u * slope D p k m =
      (trans k - k u • m) ⬝ᵥ (trans k - k u • m) - pair (g D) p k k := by
  simp only [slope,pair_formula,sub_dotProduct,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,dotProduct_comm m (trans k)]
  ring

theorem future.slope_nonneg (h : future (g D) p k) (m : FieldVec n) :
    0 ≤ slope D p k m := by
  rcases h.1.eq_or_lt with he|he
  · simp [slope,h.vertical he.symm,he.symm,h.2.2 he.symm]
  · apply nonneg_of_mul_nonneg_right _ he
    rw [slope_identity]
    exact sub_nonneg.mpr (h.2.1.trans (self_nonneg _))

theorem height_rate (hb : WholeBeam B D) {P : ℝ → Point n} (hp : HasDerivAt P k t) :
    HasDerivAt (height B ∘ P) (slope D (P t) k (B (P t u) *ᵥ trans (P t))) t := by
  obtain ⟨hu,hv,hx⟩ := point_rate_iff.mp hp
  have hc := (hb _).2.scomp t hu
  apply ((hv.const_mul 2).fun_sub (dot_deriv hx (product_deriv hc hx))).congr_deriv
  simp only [Function.comp_apply,Matrix.smul_mulVec,Matrix.neg_mulVec,Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec,dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul,slope,profile]
  rw [quad_sq (hb _).1,symm_dot (hb _).1 _ (trans k),dotProduct_comm _ (trans k)]
  ring

theorem barrier_rate (hb : WholeBeam B D) (hy : GlobalField D y)
    {P : ℝ → Point n} (hp : HasDerivAt P k t) :
    HasDerivAt (barrier B y ∘ P)
      (slope D (P t) k (B (P t u) *ᵥ trans (P t) + residual B y (P t u))) t := by
  obtain ⟨hu,_,hx⟩ := point_rate_iff.mp hp
  have hi : P t u ∈ Icc (-|P t u|) |P t u| := ⟨neg_abs_le _,le_abs_self _⟩
  have hw := (residual_deriv hy (hb.beam _) hi).scomp t hu
  have ht := (picone hy (hb.beam _) hi).scomp t hu
  apply (((height_rate hb hp).fun_sub ((dot_deriv hx hw).const_mul 2)).fun_add ht).congr_deriv
  simp only [Function.comp_apply,smul_eq_mul,dotProduct_smul,dotProduct_neg,slope,
    dotProduct_add,add_dotProduct]
  rw [symm_dot (hb _).1 _ (residual B y _),
    dotProduct_comm (residual B y _) (_ *ᵥ _)]
  ring

theorem Reach.height_le (h : Reach (g D) p q) (hd : Continuous D) (hb : WholeBeam B D) :
    height B p ≤ height B q :=
  h.nondec (height_C1 hd hb) fun hp hk => ⟨_,height_rate hb hp,hk.slope_nonneg _⟩

theorem Reach.barrier_le (h : Reach (g D) p q) (hd : Continuous D) (hb : WholeBeam B D)
    (hy : GlobalField D y) : barrier B y p ≤ barrier B y q :=
  h.nondec (barrier_C1 hd hb hy) fun hp hk => ⟨_,barrier_rate hb hy hp,hk.slope_nonneg _⟩

end Gravity.Plane
