import Gpt.GravityCausalOrder

/-!
For fixed transverse coordinates x and two ordered u-values, the
earliest v-coordinate reachable from (a,0,x) exists. Its value is
tested directly against the causal relation, without a metric
derivative in the definition of the observable.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {y : ℝ → FieldVec n}
  {p q : Point n} {a b : ℝ}

def front (G : MetricField n) (x : FieldVec n) (a b : ℝ) : Set ℝ :=
  {v | Reach G (co a 0 x) (co b v x)}

def arrival (G : MetricField n) (x : FieldVec n) (a b : ℝ) :=
  sInf (front G x a b)

theorem arrival_attained (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (x : FieldVec n) (hab : a ≤ b) :
    IsLeast (front (g D) x a b) (arrival (g D) x a b) ∧
      front (g D) x a b = Ici (arrival (g D) x a b) := by
  suffices hh : ∃ c, front (g D) x a b = Ici c by
    obtain ⟨c,hc⟩ := hh
    unfold arrival
    rw [hc,csInf_Ici]
    exact ⟨isLeast_Ici,rfl⟩
  rcases hab.eq_or_lt with he|hl
  · refine ⟨0,?_⟩
    ext r
    rw [front,mem_ofPred_eq,reach_equal_u hd hb he]
    simp [trans_co,co]
  obtain ⟨y,hy,h₀,h₁⟩ := field_endpoints hd hl (ha _ _) x x
  refine ⟨x ⬝ᵥ deriv y b / 2 - x ⬝ᵥ deriv y a / 2,?_⟩
  ext r
  rw [front,mem_ofPred_eq,reach_unequal_u hd hb hy hl h₀ h₁,mem_Ici]
  simp only [offset,co,trans_co]
  constructor <;> intro h <;> linarith

def frontTest (B : ℝ → Mat n) (x : FieldVec n) (y : ℝ → FieldVec n) (t : ℝ) : ℝ :=
  -(barrier B y (co t 0 x))/2

theorem arrival_lower (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hy : GlobalField D y) (x : FieldVec n)
    (hab : a ≤ b) :
    frontTest B x y b - frontTest B x y a ≤ arrival (g D) x a b := by
  have hh : Reach (g D) (co a 0 x) (co b (arrival (g D) x a b) x) :=
    (arrival_attained hd hb ha x hab).1.1
  have he := hh.barrier_le hd hb hy
  simp only [frontTest,barrier,height,co,trans_co] at he ⊢
  linarith

def fixedRate (D : ℝ → Mat n) (x : FieldVec n) (t : ℝ) : ℝ := -(x ⬝ᵥ (D t *ᵥ x))/2

theorem fixedRate_cont (hd : Continuous D) (x : FieldVec n) :
    Continuous (fixedRate D x) :=
  (continuous_const.dotProduct (hd.matrix_mulVec continuous_const)).neg.div_const 2

def fixedCost (D : ℝ → Mat n) (x : FieldVec n) (a b : ℝ) : ℝ :=
  ∫ t in a..b, fixedRate D x t

theorem fixedCost_rate (hd : Continuous D) (x : FieldVec n) (a t : ℝ) :
    HasDerivAt (fixedCost D x a) (fixedRate D x t) t :=
  intervalIntegral.integral_hasDerivAt_right ((fixedRate_cont hd x).intervalIntegrable _ _)
    ((fixedRate_cont hd x).stronglyMeasurableAtFilter _ _) (fixedRate_cont hd x).continuousAt

theorem fixedCost_C1 (hd : Continuous D) (x : FieldVec n) (a : ℝ) :
    ContDiff ℝ 1 (fixedCost D x a) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (fixedCost_rate hd x a t).differentiableAt,?_⟩
  exact (fixedRate_cont hd x).congr fun t => (fixedCost_rate hd x a t).deriv.symm

theorem arrival_upper (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (x : FieldVec n) (hab : a ≤ b) :
    arrival (g D) x a b ≤ fixedCost D x a b := by
  let P (t : ℝ) := co t (fixedCost D x a t) x
  have hc : ContDiff ℝ 1 P := c1_co contDiff_id (fixedCost_C1 hd x a) contDiff_const
  have ht : ∀ t, ∃ k, HasDerivAt P k t ∧ future (g D) (P t) k := by
    intro t
    refine ⟨co 1 (fixedRate D x t) 0,point_rate_iff.mpr ⟨hasDerivAt_id' _,
      fixedCost_rate hd x a t,hasDerivAt_const t x⟩,zero_le_one,?_,by simp [co]⟩
    simp only [pair_formula,profile,P,co,trans_co,zero_dotProduct,fixedRate]
    linarith
  have he : P a = co a 0 x := by simp [P,fixedCost]
  have hr := reach_of_curve hab hc ht
  rw [he] at hr
  exact (arrival_attained hd hb ha x hab).1.2 hr

end Gravity.Plane
