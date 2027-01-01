import Gpt.GrailQOneVisibility

/-! A finite-order version of the two-sided obstruction. Preserve
the full factor of three from transverse volume in the mean bound. -/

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

def M (S : Tensor) (n : ℕ) (v b : Vel) := ∫ t : ℝ, t^n * line S v b t

def Below (S : Tensor) (n : ℕ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∀ T : ℝ,
    ∃ R : ℝ, T ≤ R ∧ R^n * window S A R < ε * R^3

def Vanishing (S : Tensor) (d : ℕ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∀ T : ℝ,
    ∃ R : ℝ, T ≤ R ∧ R^d * window S A R < ε

def Order (S : Tensor) (d : ℕ) : Prop :=
  ∀ A : ℝ, 1 < A → ∃ M : ℝ, 0 < M ∧ ∀ᶠ R in atTop, R^d * window S A R ≤ M

def Cost (S : Tensor) (d : ℕ) : Prop :=
  ∃ A : ℝ, 1 < A ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R in atTop, ε ≤ R^d * window S A R

lemma price : Vanishing S d ↔ ¬ Cost S d := by
  simp only [Vanishing,Cost,not_exists,not_and,eventually_atTop,not_forall,not_le,exists_prop]

lemma Below.mono (hw : Below S n) (hl : l ≤ n) : Below S l := by
  intro A hA ε hε T
  obtain ⟨R,hR,hr⟩ := hw A hA ε hε (max T 1)
  obtain ⟨ht,hg⟩ := max_le_iff.mp hR
  exact ⟨R,ht,(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg hl)
    (window_nonneg _ _ _)).trans_lt hr⟩

lemma Vanishing.below (hw : Vanishing S d) : Below S (d+3) := by
  intro A hA ε hε T
  obtain ⟨R,hR,hr⟩ := hw A hA ε hε (max T 1)
  obtain ⟨ht,hg⟩ := max_le_iff.mp hR
  refine ⟨R,ht,?_⟩
  rw [pow_add,mul_right_comm]
  exact mul_lt_mul_of_pos_right hr (pow_pos (zero_lt_one.trans_le hg) _)

lemma Vanishing.slow (hw : Vanishing S d) : Slow S 0 := by
  intro A hA ε hε T
  obtain ⟨R,hR,hr⟩ := hw A hA ε hε (max T 1)
  obtain ⟨ht,hg⟩ := max_le_iff.mp hR
  refine ⟨R,ht,?_⟩
  rw [pow_zero,mul_one]
  exact (le_mul_of_one_le_left (window_nonneg ..) (one_le_pow₀ hg)).trans_lt hr

lemma Order.below (hw : Order S d) : Below S (d+2) := by
  intro A hA ε hε T
  obtain ⟨C,_,hc⟩ := hw A hA
  obtain ⟨R,hr,hg,ht,hu⟩ := (hc.and ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop T).and (eventually_gt_atTop (C/ε))))).exists
  refine ⟨R,ht,?_⟩
  have hh := hr.trans_lt ((div_lt_iff₀' hε).mp hu)
  rw [pow_add,mul_right_comm,show ε*R^3 = ε*R * R^2 by ring]
  exact mul_lt_mul_of_pos_right hh (pow_pos hg _)

lemma Below.mean_zero (hw : Below S n) (h : C1 S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hv : v ∈ Stable S) (a : Vel)
    (he : ∀ r, mean S n v a r = (∫ z, rim v z) * rayMoment S n v a) :
    rayMoment S n v a = 0 := by
  obtain ⟨A,B,C,U,hA,hB,hb⟩ := shell_bound h ho hp hl hv a n
    (rim_kernel hv.1) (rim_hole hv.1)
  let P := (∫ z, rim v z) * rayMoment S n v a
  by_contra hn
  have ht : 0 < |P| := abs_pos.mpr (mul_ne_zero (rim_total hv.1).ne' hn)
  have hc : 0 < |C|+1 := by positivity
  obtain ⟨R,hr,hu⟩ := hw A hA (|P|/(|C|+1)) (div_pos ht hc) U
  obtain ⟨hr',hh⟩ := hb R hr
  have hz := zero_lt_one.trans_le hr'
  change (B*R)^3 * |mean S n v a (B*R)| ≤ _ at hh
  rw [he,mul_assoc] at hh
  rw [div_mul_eq_mul_div,lt_div_iff₀' hc] at hu
  have hj := mul_le_mul_of_nonneg_right (show C ≤ |C|+1 by linarith [le_abs_self C])
    (mul_nonneg (pow_nonneg hz.le n) (window_nonneg S A R))
  have hy : R^3 * |P| ≤ (B*R)^3 * |P| :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le
      (le_mul_of_one_le_left hz.le hB) _) (abs_nonneg _)
  exact (hy.trans (hh.trans hj)).not_gt (by rw [mul_comm (R^3)]; exact hu)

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

lemma Below.chain (hw : Below S n) (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hΩ : IsOpen Ω) (hu : Ω ⊆ Stable S) (hz : ZeroOn Ω S 0) :
    ZeroOn Ω S n ∧ SpentOn Ω S n := by
  induction n with
  | zero => exact ⟨hz,fun _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨hz',hp'⟩ := ih (hw.mono k.le_succ)
    have hh : ZeroOn Ω S (k+1) := by
      intro v hv b
      exact hw.mean_zero h ho hp hl (hu hv) b
        (Forward.mean_value hΩ hu hz' hp' h hs hc hv b)
    exact ⟨hh,ZeroOn.spent hΩ hu hz' hh h hs⟩

theorem finite_order (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hΩ : IsOpen Ω) (hu : Ω ⊆ Stable S) (hz : ∀ v ∈ Ω, ∀ b, amount S v b = 0)
    (hw : Below S n) (hm : m ≤ n) (hv : v ∈ Ω) (b : Vel) :
    M S m v b = 0 := by
  have he : ZeroOn Ω S 0 := by
    intro w hw b
    rw [← read_power h (hu hw) 0 b]
    simpa [amount] using hz w hw b
  rw [M,read_power h (hu hv)]
  exact ((hw.mono hm).chain h hs hc ho hp hl hΩ hu he).1 v hv b

theorem tested (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hw : Vanishing S d)
    (hm : m ≤ d+3) (hv : v ∈ Patch S) (b : Vel) : M S m v b = 0 := by
  have hh : ZeroOn (Patch S) S 0 := low_order h hc ho hp hl hw.slow
  rw [M,read_power h hv.1]
  exact ((hw.below.mono hm).chain h hs hc ho hp hl
    (patch_open _) inter_subset_left hh).1 v hv b

theorem lower (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hm : m ≤ d+3)
    (hv : v ∈ Patch S) (hn : M S m v b ≠ 0) : Cost S d :=
  Classical.byContradiction fun hz => hn (tested h hs hc ho hp hl (price.mpr hz) hm hv b)

def Decay (S : Tensor) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℝ, ∀ t : ℝ, N ≤ |t| → |t|^m * totalMass S t ≤ C

theorem Decay.order (hd : Decay S (d+1)) (h : C1 S) (ho : Outer S c L)
    (hp : 0 ≤ c) : Order S d := by
  obtain ⟨C,hC,N,hN⟩ := hd
  intro A hA
  have ha := zero_lt_one.trans hA
  refine ⟨2*A*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with R hR
  obtain ⟨hr,ht⟩ := max_le_iff.mp hR
  have ht' := zero_lt_one.trans_le ht
  let I := Icc (-(A*R)) (A*R)
  have hi : Integrable (I.indicator fun _ => C) :=
    (integrable_indicator_iff isCompact_Icc.measurableSet).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hu : R^(d+1)*window S A R ≤ ∫ t : ℝ, I.indicator (fun _ => C) t := by
    rw [window,←integral_const_mul]
    apply integral_mono ((bill_int h ho hp _ _).const_mul _) hi
    intro t
    change R^(d+1)*bill S A R t ≤ _
    by_cases hz : t ∈ zone A R
    · rw [bill,indicator_of_mem hz,indicator_of_mem (show t ∈ I from abs_le.mp hz.2)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'.le hz.1 _)
        (total_nonneg _ _)).trans (hN t (hr.trans hz.1))
    rw [bill,indicator_of_notMem hz,mul_zero]
    exact indicator_nonneg (fun _ _ => hC.le) _
  have he : ∫ t : ℝ, I.indicator (fun _ => C) t = 2*A*C*R := by
    rw [integral_indicator isCompact_Icc.measurableSet,setIntegral_const,smul_eq_mul]
    simp only [Real.volume_real_Icc_of_le (by linarith [mul_pos ha ht'] :
      -(A*R) ≤ A*R)]
    ring
  rw [he,pow_succ,mul_right_comm] at hu
  exact le_of_mul_le_mul_right hu ht'

end Gravity.QEI.Both
