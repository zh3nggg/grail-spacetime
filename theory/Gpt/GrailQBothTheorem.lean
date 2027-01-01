import Gpt.GrailQBothDecay
import Gpt.GrailQBothMoments

/-! A sharp finite-power test on two expanding cones.  The normalization for
arbitrary affine parameters is also proved, including both time orientations. -/

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

def Erased (S : Tensor) (p U : Pt) : Prop :=
  (∀ i j, Integrable (fun t => S (affine p U t) i j) ∧
    (∫ t, S (affine p U t) i j) = 0) ∧
  Integrable (fun t => reading S (affine p U t) U) ∧
    (∫ t, reading S (affine p U t) U) = 0

def CausalZero (S : Tensor) : Prop :=
  ∀ p U : Pt, U 0 ≠ 0 → Cone.sq U ≤ (U 0)^2 → Erased S p U

lemma Erased.of_chart (p : Pt) {U : Pt} (hn : U 0 ≠ 0)
    (hi : Shell.Entries S (Shell.origin p U) (Shell.vel U))
    (hz : ∀ i j, (∫ t, S (chart (Shell.origin p U) (Shell.vel U) t) i j) = 0)
    (ha : amount S (Shell.vel U) (Shell.origin p U) = 0) : Erased S p U := by
  refine ⟨fun i j => ⟨Shell.raw_components p hn hi i j,?_⟩,Shell.raw_integrable p hn hi,?_⟩
  · let f := fun t => S (chart (Shell.origin p U) (Shell.vel U) t) i j
    simp only [Shell.through p hn]
    change (∫ t, f (p 0+U 0*t)) = 0
    rw [Measure.integral_comp_mul_left (fun s => f (p 0+s)),integral_add_left_eq_self f (p 0)]
    have he : (∫ t, f t) = 0 := hz i j
    rw [he,smul_zero]
  rw [Shell.raw_average p S hn]
  exact mul_eq_zero_of_right _ ha

lemma CausalZero.global (h : CausalZero S) : Shell.GlobalTime S := by
  intro p U hu
  obtain ⟨hh,hi,hz⟩ := h p U (Shell.time_data hu).1 hu.le
  exact ⟨fun i j => (hh i j).1,hi,hz.ge⟩

lemma causal_speed {U : Pt} (hn : U 0 ≠ 0) (hu : Cone.sq U ≤ (U 0)^2) :
    norm3 (Shell.vel U) ≤ 1 := by
  have hh : a2 (Shell.vel U) ≤ 1 := by
    rw [Shell.speed]
    exact (div_le_one (sq_pos_of_ne_zero hn)).mpr hu
  rw [← norm3_sq] at hh
  nlinarith [sq_nonneg (norm3 (Shell.vel U)-1)]

structure Realization (S : Tensor) (d : ℕ) (a c : ℝ) : Prop where
  smooth : Cone.Smooth S
  symmetric : Symmetric S
  conserved : Conserved S
  nonzero : S ≠ 0
  strip : ∃ L : ℝ, 0 < L ∧ ∀ p, S p ≠ 0 →
    a * |p 0| - L ≤ norm3 (spatialPart p) ∧ norm3 (spatialPart p) ≤ c*|p 0| + L
  rate : Rate S (d+1)
  decay : Decay S (d+1)
  upper : Order S d
  lower : Cost S d
  stable : ∀ v, norm3 v ≤ a → a2 v < 1 → v ∈ Stable S
  compact : ∀ v, norm3 v ≤ a → ∀ b i j, HasCompactSupport (fun t => S (chart b v t) i j)
  entries : ∀ v, norm3 v ≤ a → ∀ b i j, Integrable (fun t => S (chart b v t) i j) ∧
    (∫ t, S (chart b v t) i j) = 0
  silent : ∀ v, norm3 v ≤ a → ∀ b n, n < d+3 →
    M S n v b = 0 ∧ ∀ i j, mom S n i j v b = 0
  first : ∀ v, norm3 v ≤ a → ∀ b, M S (d+3) v b = M S (d+3) v 0 ∧
    ∀ i j, mom S (d+3) i j v b = mom S (d+3) i j v 0
  visible : ∀ᶠ u in 𝓝 (0:Vel), ∀ b, M S (d+3) u b ≠ 0

lemma Realization.zero {a : ℝ} (h : Realization S d a c) (hv : norm3 v ≤ a) (b : Vel) :
    amount S v b = 0 := by
  simpa only [M,amount,pow_zero,one_mul] using (h.silent v hv b 0 (by omega)).1

lemma Realization.causal (h : Realization S d 1 c) :
    CausalZero S ∧ Shell.GlobalTime S ∧
    ∀ p U : Pt, U 0 ≠ 0 → Cone.sq U ≤ (U 0)^2 →
      ∀ i j, HasCompactSupport (fun t => S (affine p U t) i j) := by
  have he : CausalZero S := by
    intro p U hn hu
    have hv := causal_speed hn hu
    exact Erased.of_chart p hn (fun i j => (h.entries _ hv _ i j).1)
      (fun i j => (h.entries _ hv _ i j).2) (h.zero hv _)
  exact ⟨he,he.global,fun p _ hn hu i j =>
    Shell.raw_support p hn (h.compact _ (causal_speed hn hu) _ i j)⟩

end Gravity.QEI.Both

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

namespace Design
variable (Z : Design)

lemma zero_amount (m : ℕ) (hv : norm3 v < Z.inner) (b : Vel) :
    amount (Z.model m) v b = 0 := by
  simpa only [M,amount,pow_zero,one_mul] using Z.invisible m hv b (by omega : 0 < m+2)

lemma central (m : ℕ) : (0:Vel) ∈ Patch (Z.model m) := by
  have hh := norm3_zero.trans_lt Z.hi
  refine ⟨Z.stable m (by norm_num [a2]) hh,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [norm3_cont.continuousAt.eventually (gt_mem_nhds hh)] with u hu b
  exact (Z.zero_amount m hu b).ge

theorem solution (d : ℕ) {a : ℝ} (ha : a < Z.inner) :
    Realization (Z.model (d+1)) d a Z.top := by
  obtain ⟨h,hs,hc⟩ := Z.regularity (d+1)
  have he := (Z.visible (d+1)).self_of_nhds 0
  have hn : Z.model (d+1) ≠ 0 := by
    intro hz
    exact he (by simp [hz,M,line,reading])
  have hd := Z.decay (d+1)
  have ho := Z.outer_bound (d+1)
  have ht : 0 < 1+Z.top*((d+1:ℕ):ℝ) := by have := Z.tp; positivity
  have hw := Both.lower (d := d) (C1.smooth h) hs hc ho Z.tp.le ht.le
    (by omega) (Z.central (d+1)) he
  refine ⟨h,hs,hc,hn,?_,Z.rate (d+1),hd,hd.order (C1.smooth h) ho Z.tp.le,hw,
    fun _ hv hu => Z.stable _ hu (hv.trans_lt ha),
    fun _ hv => Z.compact _ (hv.trans_lt ha),
    fun _ hv b i j => ⟨Z.int _ (hv.trans_lt ha) b i j,Z.entries _ (hv.trans_lt ha) b i j⟩,
    fun _ hv b n hn => ⟨Z.invisible _ (hv.trans_lt ha) b hn,
      fun i j => Z.silent _ (hv.trans_lt ha) i j b hn⟩,
    fun _ hv b => ⟨Z.even_cost _ (hv.trans_lt ha) b,
      fun i j => Z.uniform _ (hv.trans_lt ha) i j b⟩,Z.visible (d+1)⟩
  refine ⟨_,ht,fun p hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := Z.strip_late (d+1) p hp
  refine ⟨?_,h₂⟩
  linarith only [h₁,mul_le_mul_of_nonneg_right ha.le (abs_nonneg (p 0)),
    mul_le_mul_of_nonneg_right (Z.sep.le.trans Z.ot) (Nat.cast_nonneg (α := ℝ) (d+1))]

end Design

theorem sharp (d : ℕ) {a c : ℝ} (ha : 0 < a) (hc : a < c) :
    ∃ S, Realization S d a c := by
  obtain ⟨Z,hZ,rfl⟩ := Design.select ha hc
  exact ⟨_,Z.solution d hZ⟩

theorem all_causal (d : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ S, Realization S d 1 c ∧ CausalZero S ∧ Shell.GlobalTime S ∧
      ∀ p U : Pt, U 0 ≠ 0 → Cone.sq U ≤ (U 0)^2 →
        ∀ i j, HasCompactSupport (fun t => S (affine p U t) i j) := by
  obtain ⟨S,h⟩ := sharp d zero_lt_one hc
  exact ⟨S,h,h.causal⟩

theorem finite_powers (n : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ S, Realization S (n+1) 1 c ∧ CausalZero S ∧ Shell.GlobalTime S ∧
      ∀ k ≤ n, ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ R in atTop, R^k * window S A R < ε := by
  obtain ⟨S,h,he,ht,_⟩ := all_causal (n+1) hc
  refine ⟨S,h,he,ht,fun k hk A ha ε hε => ?_⟩
  obtain ⟨C,_,hb⟩ := h.upper A ha
  filter_upwards [hb,eventually_ge_atTop (1:ℝ),eventually_gt_atTop (C/ε)]
    with R hR hr hC
  apply lt_of_mul_lt_mul_right _ (zero_lt_one.trans_le hr).le
  rw [mul_right_comm,← pow_succ]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (Nat.succ_le_succ hk))
    (window_nonneg _ _ _)).trans_lt (hR.trans_lt ((div_lt_iff₀' hε).mp hC))

end Gravity.QEI.Both
