import Gpt.GrailQGapFlight
import Gpt.GrailQHollowMass

/-! No chosen origin is special. A common residual set of speeds
works through an arbitrary fixed countable list of marked events. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

variable {o : Pt}

def shift (S : Tensor) (o : Pt) : Tensor := fun p => S (o+p)

lemma shift_valid (h : C1 S) (o : Pt) : C1 (shift S o) :=
  fun i j => (h i j).comp (contDiff_const.add contDiff_id)

lemma shift_symmetry (h : Symmetric S) (o : Pt) : Symmetric (shift S o) :=
  fun p => h (o+p)

lemma shift_partial (h : C1 S) (o p : Pt) (k i j : Fin 4) :
    partialAt (shift S o) p k i j = partialAt S (o+p) k i j := by
  rw [← (shift_valid h o).actual,← h.actual]
  have hh : HasFDerivAt (fun x : Pt => o+x) (ContinuousLinearMap.id ℝ Pt) p :=
    (hasFDerivAt_id p).const_add o
  have he := ((h i j).differentiable one_ne_zero (o+p)).hasFDerivAt.comp p hh
  exact congrArg (fun f : Pt →L[ℝ] ℝ => f (Pi.single k 1)) he.fderiv

lemma shift_conserved (h : C1 S) (hc : Conserved S) (o : Pt) : Conserved (shift S o) := by
  intro p j
  simp only [shift_partial h]
  exact hc (o+p) j

lemma shift_running (h : Running S) (o : Pt) : Running (shift S o) := by
  intro v hv b
  let c := spatialPart o+b-o 0 • v
  have he : line (shift S o) v b = fun t => line S v c (o 0+t) := by
    funext t
    have hh : o+flat (shear v (t,b)) = flat (shear v (o 0+t,c)) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change o i.succ+(b i+t*v i) = (o i.succ+b i-o 0*v i)+(o 0+t)*v i
        ring
    simp only [line,reading,shift,hh]
  rw [amount,he,integral_add_left_eq_self]
  exact ⟨(h v hv c).1.comp_add_left (o 0),(h v hv c).2⟩

lemma shift_outer (h : Outer S c L) (hp : 0 ≤ c) (o : Pt) :
    Outer (shift S o) c (L+norm3 (spatialPart o)+c*|o 0|) := by
  intro p he
  have hh := h (o+p) he
  have ht := norm3_add (spatialPart (o+p)) (-(spatialPart o))
  rw [show spatialPart (o+p) + -(spatialPart o) = spatialPart p by
    change spatialPart o + spatialPart p + -spatialPart o = spatialPart p
    abel,norm3_neg] at ht
  rw [Pi.add_apply] at hh
  linarith only [ht,hh,mul_le_mul_of_nonneg_left (abs_add_le (o 0) (p 0)) hp]

lemma shift_gaps (hg : Gaps S) (o : Pt) : Gaps (shift S o) := by
  intro A hA T
  obtain ⟨R,hR,he⟩ := hg (2*A+1) (by linarith) (max T |o 0|)
  obtain ⟨ht,hh⟩ := max_le_iff.mp hR
  have hp := (abs_nonneg _).trans hh
  refine ⟨2*R,by linarith,?_⟩
  intro p h₁ h₂
  apply he
  · rw [Pi.add_apply]
    have hu := abs_add_le (o 0+p 0) (-(o 0))
    rw [show o 0+p 0+ -o 0 = p 0 by ring,abs_neg] at hu
    linarith
  rw [Pi.add_apply]
  linarith only [abs_add_le (o 0) (p 0),h₂,hh]


def InfiniteAt (S : Tensor) (o : Pt) (v : Speeds) : Prop :=
  ¬ ∀ i j : Fin 4, HasCompactSupport (fun t => S (affine o (driver v.val) t) i j)

lemma infinite_iff (S : Tensor) (o : Pt) (v : Speeds) :
    InfiniteAt S o v ↔ v ∈ recurrent (shift S o) := by
  have he (t : ℝ) : affine o (driver v.val) t = o+flat (t,t • v.val) := by
    ext i
    cases i using Fin.cases <;> simp [affine]
  rw [flight_iff]
  simp only [InfiniteAt,CompactLine,shift,he]

theorem through_event (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hz : S ≠ 0) (hg : Gaps S) (o : Pt) :
    IsGδ {u | InfiniteAt S o u} ∧ Dense {u | InfiniteAt S o u} := by
  have hn : shift S o ≠ 0 := by
    obtain ⟨p,hp⟩ := some_point hz
    intro he
    apply hp
    simpa [shift] using congrFun he (p-o)
  have he : {u | InfiniteAt S o u} = recurrent (shift S o) := Set.ext (infinite_iff S o)
  rw [he]
  exact residual_flights (shift_valid h o) (shift_conserved h hc o) (shift_symmetry hs o)
    (shift_running ha o) (shift_outer ho hp o) hp
    (add_nonneg (add_nonneg hl (norm3_nonneg _)) (mul_nonneg hp (abs_nonneg _))) hn
      (shift_gaps hg o)

theorem through_list (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hz : S ≠ 0) (hg : Gaps S) (o : ℕ → Pt) :
    IsGδ {u | ∀ n : ℕ, InfiniteAt S (o n) u} ∧
      Dense {u | ∀ n : ℕ, InfiniteAt S (o n) u} := by
  let _ : BaireSpace Speeds := speed_open.baireSpace
  have he (n : ℕ) := through_event h hc hs ha ho hp hl hz hg (o n)
  constructor
  · rw [ofPred_forall]
    exact IsGδ.iInter fun i => (he i).1
  apply dense_of_mem_residual
  exact eventually_countable_forall.mpr fun i => residual_of_dense_Gδ (he i).1 (he i).2

#print axioms through_list

end Gravity.QEI.Gap

/-! Compact support along every nonconstant affine line, including
spacelike and purely spatial lines. The causal sign test itself
applies only to timelike directions. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

open Gravity.QEI.Shell

def EveryLine (S : Tensor) : Prop :=
  ∀ p U : Pt, U ≠ 0 → ∀ i j, HasCompactSupport (fun t => S (affine p U t) i j)

lemma Outer.spacelike (ho : Outer S 1 L) (p U : Pt) (hu : (U 0)^2 < Cone.sq U)
    (i j : Fin 4) : HasCompactSupport (fun t => S (affine p U t) i j) := by
  have hp : |U 0| < norm3 (spatialPart U) := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm3_nonneg _) ?_
    rw [sq_abs,norm3_sq]
    exact hu
  let d := norm3 (spatialPart U)-|U 0|
  let T := (norm3 (spatialPart p)+|p 0|+L)/d
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
  intro t ht
  change S (affine p U t) i j ≠ 0 at ht
  have he := ho (affine p U t) (fun h => ht (congrFun (congrFun h _) _))
  have hh := norm3_add (-(spatialPart p)) (spatialPart (affine p U t))
  rw [show -(spatialPart p) + spatialPart (affine p U t) = t • spatialPart U by
    change -(spatialPart p)+(spatialPart p+t • spatialPart U) = t • spatialPart U
    abel,norm3_neg,norm3_mul] at hh
  have ha := abs_add_le (p 0) (t*U 0)
  rw [abs_mul] at ha
  change _ ≤ 1*|p 0+t*U 0|+L at he
  apply abs_le.mp
  unfold T
  rw [le_div_iff₀ (show 0 < d from sub_pos.mpr hp)]
  unfold d
  linarith only [he,hh,ha]

lemma light_ne (hu : U ≠ 0) (he : Cone.sq U = (U 0)^2) : Light U := by
  refine ⟨?_,he⟩
  intro h
  apply hu
  ext i
  cases i using Fin.cases with
  | zero => exact h
  | succ k =>
    have hh := coord_sq (spatialPart U) k
    change (U k.succ)^2 ≤ Cone.sq U at hh
    rw [he,h] at hh
    change U k.succ = 0
    nlinarith only [hh]

theorem every (ho : Outer S 1 L) (ht : TimeSupport S) (hl : LightSupport S) : EveryLine S := by
  intro p U hu
  rcases lt_trichotomy (Cone.sq U) ((U 0)^2) with h|h|h
  · exact ht p U h
  · exact hl p U (light_ne hu h)
  exact ho.spacelike p U h

lemma running_of_global (ha : GlobalTime S) : Running S := by
  intro v hv b
  let p := flat (0,b)
  have he (t : ℝ) : affine p (driver v) t = flat (shear v (t,b)) := by
    ext i
    cases i using Fin.cases <;> simp [p,affine,shear]
  have hh := (ha p (driver v) (driver_future hv).2).2
  simp only [he] at hh
  exact hh

lemma slice_outer (h : ∀ (t : ℝ) (z : Vel), 1 ≤ a2 z → t^2 ≤ a2 z →
    ∀ i j, S (Fin.cases t z) i j = 0) : Outer S 1 1 := by
  intro p he
  by_contra! hh
  have hu : 1 ≤ a2 (spatialPart p) := by
    rw [← norm3_sq]
    nlinarith only [hh,abs_nonneg (p 0)]
  have ht : (p 0)^2 ≤ a2 (spatialPart p) := by
    rw [← norm3_sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  apply he
  rw [← flat_split4 p]
  exact funext fun i => funext fun j => h _ _ hu ht i j

end Gravity.QEI.Gap

/-! The exact full-line threshold for regularly decaying schedules. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}

open Gravity.QEI.Gap
variable {l : ℝ → ℝ}

lemma Clock.cloud_outer (K : Clock) : Outer K.cloud 1 1 :=
  slice_outer (fun _ z hz ht => K.cloud_off z hz ht)

lemma Clock.cloud_hollow (K : Clock) : Hollow K.cloud := by
  intro r hr hr'
  have hh : 0 < 1-r^2 := by nlinarith
  obtain ⟨X,hX⟩ := eventually_atTop.1
    ((eventually_ge_atTop K.X).and ((K.y_lim.const_mul_atTop hh).eventually
      (eventually_ge_atTop 33)))
  have he := K.exp_start.trans (Real.exp_le_exp.mpr (hX X le_rfl).1)
  refine ⟨exp X,?_⟩
  intro v hv t ht
  rw [sub_zero] at hv
  let p := flat (t,t • v)
  have h₀ : p 0 = t := rfl
  change K.cloud p = 0
  funext i j
  rcases le_or_gt t 0 with hn|hn
  · exact K.cloud_past p (by rw [h₀]; rw [abs_of_nonpos hn] at ht; linarith) i j
  rw [abs_of_pos hn] at ht
  have hu : X ≤ log t := (Real.le_log_iff_exp_le hn).mpr ht
  have hsq : Cone.sq p = t^2*a2 v := by
    change a2 (t • v) = _
    simp [a2,mul_pow,Finset.mul_sum]
  have hv' : a2 v ≤ r^2 := by
    rw [← norm3_sq]
    exact pow_le_pow_left₀ (norm3_nonneg _) hv.le _
  rw [K.cloud_late p (by rw [h₀]; exact (Real.exp_le_exp.mpr (hX X le_rfl).1).trans ht)]
  apply K.band_quiet
  right
  rw [h₀,Clock.rad,clip_eq (he.trans ht),hsq,mul_div_cancel_left₀ _ (pow_pos hn _).ne']
  rw [mul_comm]
  exact (hX _ hu).2.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hv' 1)
    (K.y_pos _).le)

lemma Clock.cloud_realizes (K : Clock) (hd : K.Control)
    (he : K.l =ᶠ[atTop] l) : Realizes K.cloud l := by
  have ha : AreaRate K.cloud l := by
    obtain ⟨c,C,hc,hC,h⟩ := K.cloud_area hd
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [h,Real.tendsto_log_atTop.eventually he] with t ht ht'
    rwa [← ht']
  exact ⟨K.cloud_smooth,K.cloud_symm,K.cloud_conserved,K.cloud_bound hd,
    fun p i => ⟨rfl,(merge K.band core).zero_col p i⟩,
    K.cloud_compact,K.cloud_past,(eventually_ge_atTop _).mono (fun _ ht => K.cloud_inside ht),
    K.global_cloud hd,K.light_compact_cloud,K.light_entries_cloud,K.cloud_negative,ha⟩

def FullyCompact (l : ℝ → ℝ) : Prop :=
  ∃ S : Tensor, Realizes S l ∧ Outer S 1 1 ∧ Hollow S ∧ EveryLine S

theorem closed_annulus (hl : Late l) (hd : Slow l) : FullyCompact l := by
  obtain ⟨K,he,hc⟩ := hl.controlled hd
  exact ⟨K.cloud,K.cloud_realizes hc he,K.cloud_outer,K.cloud_hollow,
    every K.cloud_outer K.time_compact_cloud K.light_compact_cloud⟩

theorem compact_threshold (hl : Regular l) (hd : Slow l) :
    (Weak l ↔ Exhaust l) ∧ (FullyCompact l ↔ Exhaust l) := by
  refine ⟨(threshold hl).1,?_,fun h => closed_annulus (hl.late h) hd⟩
  rintro ⟨S,hS,_⟩
  exact hS.weak.exhaust

theorem compact_hierarchy (n : ℕ) : FullyCompact (iterated n) :=
  closed_annulus (iterated_late n) (iterated_slow n)

#print axioms Clock.cloud_realizes
#print axioms compact_threshold
#print axioms compact_hierarchy

end Gravity.QEI.Shell
