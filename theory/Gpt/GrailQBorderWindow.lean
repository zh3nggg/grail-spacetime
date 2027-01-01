import Gpt.GrailQBorderBudget

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

open Real.smoothTransition

def primitive (x : ℝ) := ∫ t : ℝ in 0..x, θ t
def step (l r x : ℝ) : ℝ :=
  if 0 < x then θ (r-log x/2)-θ (l-log x/2) else 0
def cap (l r x : ℝ) : ℝ :=
  if 0 < x then primitive (r-log x/2)-primitive (l-log x/2) else r-l

lemma primitive_jet (x : ℝ) : HasDerivAt primitive (θ x) x :=
  (θ_diff.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma primitive_smooth : ContDiff ℝ 1 primitive := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (primitive_jet x).differentiableAt,by
    rw [show deriv primitive = θ from funext fun x => (primitive_jet x).deriv]
    exact θ_diff.continuous⟩

lemma primitive_gain (x y : ℝ) :
    primitive y - primitive x = ∫ s in x..y, θ s := by
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (θ_diff.continuous.intervalIntegrable 0 x) (θ_diff.continuous.intervalIntegrable x y)
  exact sub_eq_of_eq_add (he.symm.trans (add_comm _ _))

lemma cap_bounds (hl : l ≤ r) (x : ℝ) : 0 ≤ cap l r x ∧ cap l r x ≤ r-l := by
  unfold cap
  split_ifs with hx
  · have hb := sub_le_sub_right hl (log x/2)
    rw [primitive_gain]
    refine ⟨intervalIntegral.integral_nonneg hb (fun _ _ => nonneg _),?_⟩
    refine (intervalIntegral.integral_mono_on hb
      (θ_diff.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun s _ => le_one s)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    linarith
  exact ⟨sub_nonneg.mpr hl,le_rfl⟩

lemma step_bounds (hl : l ≤ r) (x : ℝ) : 0 ≤ step l r x ∧ step l r x ≤ 1 := by
  unfold step
  split_ifs
  · exact ⟨sub_nonneg.mpr (Real.smoothTransition.monotone (sub_le_sub_right hl _)),
      (sub_le_self _ (nonneg _)).trans (le_one _)⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma early (hl : l ≤ r) (hx : x ≤ exp (l-1)^2) :
    step l r x = 0 ∧ cap l r x = r-l := by
  unfold step cap
  split_ifs with hh
  · have hg := Real.log_le_log hh hx
    rw [Real.log_pow,Real.log_exp] at hg
    push_cast at hg
    have hu : 1 ≤ l-log x/2 := by linarith
    have hv : 1 ≤ r-log x/2 := by linarith
    rw [θ,one_of_one_le hu,one_of_one_le hv,primitive_gain]
    have he : (∫ s in l-log x/2..r-log x/2, θ s) =
        ∫ _s in l-log x/2..r-log x/2, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith : l-log x/2 ≤ r-log x/2)] at hs
      exact one_of_one_le (hu.trans hs.1)
    rw [he,intervalIntegral.integral_const,smul_eq_mul]
    constructor <;> linarith
  exact ⟨rfl,rfl⟩

lemma late (hl : l ≤ r) (hx : exp r^2 ≤ x) :
    step l r x = 0 ∧ cap l r x = 0 := by
  have he := Real.log_le_log (by positivity) hx
  rw [Real.log_pow,Real.log_exp] at he
  push_cast at he
  have hu : r-log x/2 ≤ 0 := by linarith
  have hp := (by positivity : 0 < exp r^2).trans_le hx
  rw [step,cap,ite_eq_left hp,ite_eq_left hp,θ,zero_of_nonpos hu,
    zero_of_nonpos (by linarith : l-log x/2 ≤ 0),primitive_gain]
  have hg : (∫ s in l-log x/2..r-log x/2, θ s) =
      ∫ _s in l-log x/2..r-log x/2, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : l-log x/2 ≤ r-log x/2)] at hs
    exact zero_of_nonpos (hs.2.trans hu)
  simp [hg]

lemma middle (hu : exp l^2 ≤ x) (hv : x ≤ exp (r-1)^2) : step l r x = 1 := by
  have hp := (by positivity : 0 < exp l^2).trans_le hu
  have he := Real.log_le_log (by positivity) hu
  have hg := Real.log_le_log hp hv
  rw [Real.log_pow,Real.log_exp] at he hg
  push_cast at he hg
  rw [step,ite_eq_left hp,θ,one_of_one_le (by linarith : 1 ≤ r-log x/2),
    zero_of_nonpos (by linarith : l-log x/2 ≤ 0),sub_zero]

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

lemma trunc_reg {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {g : ℝ → ℝ}
    (hi : ∀ x ≤ exp (l-1)^2, g x = A)
    (ht : ∀ x, 0 < x → g x = f (r-log x/2)-f (l-log x/2)) :
    ContDiff ℝ 1 g := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge x (exp (l-1)^2) with hx|hx
  · apply (contDiffAt_const (c := A)).congr_of_eventuallyEq
    exact (gt_mem_nhds hx : ∀ᶠ y in 𝓝 x, y < _).mono fun y hy => hi y hy.le
  have hp := (by positivity : 0 < exp (l-1)^2).trans_le hx
  have hg (b : ℝ) : ContDiffAt ℝ 1 (fun t => f (b-log t/2)) x :=
    hf.contDiffAt.comp x (contDiffAt_const.sub
      ((contDiffAt_id.log hp.ne').div_const 2))
  exact ((hg r).sub (hg l)).congr_of_eventuallyEq
    ((lt_mem_nhds hp : ∀ᶠ y in 𝓝 x, 0 < y).mono ht)

lemma step_reg (hl : l ≤ r) : ContDiff ℝ 1 (step l r) :=
  trunc_reg (l := l) (r := r) θ_one (fun _ hx => (early hl hx).1)
    (fun _ hx => ite_eq_left hx)

lemma cap_reg (hl : l ≤ r) : ContDiff ℝ 1 (cap l r) :=
  trunc_reg (l := l) (r := r) primitive_smooth (fun _ hx => (early hl hx).2)
    (fun _ hx => ite_eq_left hx)

lemma trunc_d {f : ℝ → ℝ} (hf : Differentiable ℝ f) {g : ℝ → ℝ}
    (ht : ∀ x, 0 < x → g x = f (r-log x/2)-f (l-log x/2)) (hx : 0 < x) :
    2*x*deriv g x = deriv f (l-log x/2)-deriv f (r-log x/2) := by
  have hb (b : ℝ) : HasDerivAt (fun y => b-log y/2) (-(x⁻¹/2)) x :=
    (((Real.hasDerivAt_log hx.ne').div_const 2).const_sub b)
  have hg (b : ℝ) := ((hf _).hasDerivAt.comp x (hb b))
  have he := ((hg r).sub (hg l)).congr_of_eventuallyEq
    (show g =ᶠ[𝓝 x] _ from ((lt_mem_nhds hx : ∀ᶠ y in 𝓝 x, 0 < y).mono ht))
  rw [he.deriv]
  field_simp
  ring

lemma cap_d (hl : l ≤ r) : 2*x*deriv (cap l r) x = -step l r x := by
  rcases lt_or_ge x (exp (l-1)^2) with hx|hx
  · have hh : cap l r =ᶠ[𝓝 x] (fun _ => r-l) :=
      (gt_mem_nhds hx : ∀ᶠ y in 𝓝 x, y < _).mono fun y hy => (early hl hy.le).2
    rw [hh.deriv_eq, (early hl hx.le).1]
    simp
  have hp := (by positivity : 0 < exp (l-1)^2).trans_le hx
  rw [trunc_d (r:=r) (l:=l) (primitive_smooth.differentiable one_ne_zero)
    (g:=cap l r) (fun _ h => ite_eq_left h) hp,
    (primitive_jet _).deriv,(primitive_jet _).deriv,step,ite_eq_left hp,neg_sub]

lemma step_d :
    ∃ C : ℝ, 0 < C ∧ ∀ l r t : ℝ,
      |2*t^2*deriv (step l r) (t^2)| ≤ C ∧
      (2*t^2*deriv (step l r) (t^2) ≠ 0 →
        t ∈ bracket (l-1) l ∨ t ∈ bracket (r-1) r) := by
  obtain ⟨C,hC,hb⟩ := slope_cap
  refine ⟨C,zero_lt_one.trans_le hC,fun l r t => ?_⟩
  by_cases ht : t = 0
  · simpa [ht] using zero_le_one.trans hC
  have hp := sq_pos_of_ne_zero ht
  rw [trunc_d (r:=r) (l:=l) θ_diff (g:=step l r) (fun _ h => ite_eq_left h) hp]
  constructor
  · exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (slope_pos _)).trans (hb _),
      (sub_le_self _ (slope_pos _)).trans (hb _)⟩
  have he (y : ℝ) (hy : deriv θ (y-log (t^2)/2) ≠ 0) : t ∈ bracket (y-1) y := by
    have hu : 0 < y-log (t^2)/2 := lt_of_not_ge fun h => hy (slope_left h)
    have hv : y-log (t^2)/2 < 1 := lt_of_not_ge fun h => hy (slope_right h)
    have ha := abs_pos.mpr ht
    rw [← sq_abs t,Real.log_pow] at hu hv
    push_cast at hu hv
    rw [mem_bracket,←Real.log_le_log_iff (Real.exp_pos _) ha,
      ←Real.log_le_log_iff ha (Real.exp_pos _),Real.log_exp,Real.log_exp]
    constructor <;> linarith
  intro h
  by_cases hh : deriv θ (l-log (t^2)/2) = 0
  · exact Or.inr (he r fun hu => h (by rw [hh,hu,sub_zero]))
  exact Or.inl (he l hh)

end Gravity.QEI.Border
