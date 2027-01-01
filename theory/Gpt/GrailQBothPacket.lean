import Gpt.GrailQBothRadial

/-! Compactly supported velocity data and free streaming on Minkowski
coordinates. No matter equation or speed restriction on the packets
is asserted. The test lines have bounded speeds. -/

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
variable {F G : Vel → ℝ} {a₁ a₂ : ℝ}

def seed (z : Vel) := Shell.ramp (a2 z)
def off (p : Pt) (u : Vel) : Vel := spatialPart p - p 0 • u

@[fun_prop] lemma seed_smooth : ContDiff ℝ ∞ seed := Shell.ramp_smooth.comp a2_smooth
lemma seed_nonneg (z : Vel) : 0 ≤ seed z := Real.smoothTransition.nonneg _
lemma seed_zero : seed 0 = 1 := (Shell.ramp_in (by norm_num [a2] : a2 0 ≤ 1/4)).1

lemma seed_site (hz : seed z ≠ 0) : norm3 z < 1 :=
  (norm3_small z).mpr (lt_of_not_ge (fun hx => hz (Shell.ramp_out hx).1))

lemma seed_compact : HasCompactSupport seed := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) 1) ?_
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact ((norm3_sup z).trans_lt (seed_site hz)).le

lemma seed_int : Integrable seed :=
  seed_smooth.continuous.integrable_of_hasCompactSupport seed_compact

@[fun_prop] lemma space_smooth : ContDiff ℝ ∞ spatialPart :=
  contDiff_pi.mpr fun k => (show ContDiff ℝ ∞ (fun p : Pt => p k.succ) by fun_prop)

@[fun_prop] lemma off_smooth : ContDiff ℝ ∞ off.uncurry := by
  change ContDiff ℝ ∞ (fun p : Pt × Vel => spatialPart p.1 - p.1 0 • p.2)
  fun_prop

def track (F : Vel → ℝ) (p : Pt) (u : Vel) := F u * seed (off p u)
def roll (F : Vel → ℝ) (p : Pt) := ∫ u, track F p u

lemma track_smooth (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (track F).uncurry :=
  (hf.comp contDiff_snd).mul (seed_smooth.comp off_smooth)

lemma track_local (hk : HasCompactSupport F) (p : Pt) : Local (track F) p :=
  ⟨tsupport F,hk,Eventually.of_forall fun _ _ ht => by
    rw [track,image_eq_zero_of_notMem_tsupport ht,zero_mul]⟩

lemma track_int (hf : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) (p : Pt) :
    Integrable (track F p) :=
  ((track_smooth hf).continuous.comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (track_local hk p).compact

lemma roll_smooth (hf : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    ContDiff ℝ ∞ (roll F) := by
  have hc : IsCompact (tsupport F) := hk
  have he (p : Pt) : roll F p = ∫ u in tsupport F, track F p u := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [track,image_eq_zero_of_notMem_tsupport hu,zero_mul]
  simp_rw [show roll F = _ from funext he]
  exact ContDiff.parametric_integral hc Subset.rfl hc.measure_lt_top.ne (track_smooth hf)

structure Lane (F : Vel → ℝ) (a c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  upper : 0 < c
  active : ∀ u, F u ≠ 0 → a < norm3 u ∧ norm3 u < c

lemma Lane.compact (hf : Lane F a₁ a₂) : HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) a₂) ?_
  intro u hu
  rw [mem_closedBall,dist_zero_right]
  exact ((norm3_sup _).trans_lt (hf.active u hu).2).le

lemma Lane.bound (hf : Lane F a₁ a₂) {p : Pt} {u : Vel} (hu : track F p u ≠ 0) :
    a₁ * |p 0| ≤ norm3 (spatialPart p)+1 ∧
    norm3 (spatialPart p) ≤ a₂ * |p 0|+1 := by
  obtain ⟨hl,hh⟩ := hf.active u (fun hz => hu (by simp [hz,track]))
  have he := seed_site (z := off p u) fun hz => hu (by simp [hz,track])
  have hy := norm3_add (spatialPart p) (-(off p u))
  have hz := norm3_add (off p u) (p 0 • u)
  rw [show spatialPart p + -off p u = p 0 • u by unfold off; abel,norm3_mul,
    norm3_neg] at hy
  rw [show off p u + p 0 • u = spatialPart p by unfold off; abel,norm3_mul] at hz
  constructor
  · linarith only [hy,he,mul_le_mul_of_nonneg_left hl.le (abs_nonneg (p 0))]
  linarith only [hz,he,mul_le_mul_of_nonneg_left hh.le (abs_nonneg (p 0))]

lemma Lane.strip (hf : Lane F a₁ a₂) {p : Pt} (hn : roll F p ≠ 0) :
    a₁ * |p 0| ≤ norm3 (spatialPart p)+1 ∧
    norm3 (spatialPart p) ≤ a₂ * |p 0|+1 := by
  obtain ⟨u,hu⟩ : ∃ u, track F p u ≠ 0 := by
    by_contra! hh
    exact hn (by simp [roll,hh])
  exact hf.bound hu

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
variable {F G : Vel → ℝ} {a₁ a₂ : ℝ}

lemma spatial_chart (b v : Vel) (t : ℝ) : spatialPart (chart b v t) = b+t • v := rfl

lemma deadline (hv : norm3 v < a₁)
    (ht : a₁ * |t| ≤ norm3 (b+t • v)+L) :
    |t| ≤ (norm3 b+L)/(a₁-norm3 v) := by
  have hh := norm3_add b (t • v)
  rw [norm3_mul] at hh
  exact (le_div_iff₀ (sub_pos.mpr hv)).mpr (by linarith)

set_option maxHeartbeats 650000 in
lemma Lane.joint (hf : Lane F a₁ a₂) (hv : norm3 v < a₁) (b : Vel) :
    Integrable (fun z : Chart => track F (chart b v z.1) z.2)
      ((volume : Measure ℝ).prod volume) := by
  have hu : Continuous (fun z : Chart => (chart b v z.1,z.2)) :=
    ((Shell.chart_cont b v).comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun z : Chart => track F (chart b v z.1) z.2) :=
    hf.smooth.continuous.comp continuous_snd |>.mul
      (seed_smooth.continuous.comp (off_smooth.continuous.comp hu))
  apply hc.integrable_of_hasCompactSupport
  let R := (norm3 b+1)/(a₁-norm3 v)
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_closedBall (0:Vel) a₂)) ?_
  rintro ⟨t,u⟩ hu
  have ht : track F (chart b v t) u ≠ 0 := hu
  refine ⟨abs_le.mp (deadline hv (b := b) (t := t) (L := 1) (hf.bound ht).1),?_⟩
  have he : F u ≠ 0 := fun hz => ht (by simp [hz,track])
  rw [mem_closedBall,dist_zero_right]
  exact ((norm3_sup u).trans_lt (hf.active _ he).2).le

def expand (F : Vel → ℝ) (t : ℝ) (x y : Vel) :=
  |t⁻¹|^3 * F (t⁻¹ • (x-y)) * seed y

lemma transfer (F : Vel → ℝ) (x : Vel) (ht : t ≠ 0) :
    (∫ u, F u * seed (x-t • u)) = ∫ y, expand F t x y := by
  let f := fun y : Vel => F (t⁻¹ • (x-y))*seed y
  have he (u : Vel) : F u * seed (x-t • u) = f (x + (-t) • u) := by
    unfold f
    rw [neg_smul,←sub_eq_add_neg,sub_sub_cancel,inv_smul_smul₀ ht]
  simp_rw [he,expand,mul_assoc]
  rw [Measure.integral_comp_smul volume (fun z => f (x+z)) (-t),
    show Module.finrank ℝ Vel = 3 by simp [Vel],abs_inv,abs_pow,abs_neg,
    smul_eq_mul,integral_add_left_eq_self f x,integral_const_mul,abs_inv,inv_pow]

lemma roll_expand (F : Vel → ℝ) (x : Vel) (ht : t ≠ 0) :
    roll F (flat (t,x)) = ∫ y, expand F t x y :=
  transfer _ _ ht

lemma expand_int (hf : Continuous F) (t : ℝ) (x : Vel) :
    Integrable (expand F t x) := by
  have hc : Continuous (expand F t x) := by
    have hh := seed_smooth.continuous
    unfold expand
    fun_prop
  exact hc.integrable_of_hasCompactSupport seed_compact.mul_left

lemma Lane.expanded (hf : Lane F a₁ a₂) (hv : norm3 v < a₁) (b : Vel) :
    Integrable (fun p : Chart => expand F p.1 (b+p.1 • v) p.2)
      ((volume : Measure ℝ).prod volume) := by
  have hm : Measurable (fun p : Chart => expand F p.1 (b+p.1 • v) p.2) := by
    have hu := hf.smooth.continuous.measurable
    have hh := seed_smooth.continuous.measurable
    unfold expand
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun t =>
    expand_int hf.smooth.continuous t _,?_⟩
  apply (hf.joint hv b).integral_norm_prod_left.congr
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
  change (∫ u, ‖F u * seed (b+t • v-t • u)‖) = ∫ y, ‖expand F t (b+t • v) y‖
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (seed_nonneg _)]
  rw [transfer (fun u => |F u|) _ ht]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [expand,abs_mul,abs_pow,abs_abs,abs_of_nonneg (seed_nonneg _)]

theorem Lane.invisible (hf : Lane F a₁ a₂) (hv : norm3 v < a₁)
    (hz : ∀ w : Vel, (∫ t : ℝ, |t⁻¹|^3 * F (v+t⁻¹ • w)) = 0) (b : Vel) :
    (∫ t, roll F (chart b v t)) = 0 := by
  have he : (∫ t, roll F (chart b v t)) = ∫ t : ℝ, ∫ y, expand F t (b+t • v) y := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
    exact roll_expand _ _ ht
  rw [he,integral_integral_swap (hf.expanded hv b)]
  refine Eq.trans (b := ∫ _y : Vel, (0:ℝ)) ?_ (by simp)
  apply integral_congr_ae
  filter_upwards with y
  have hh : (∫ t : ℝ, expand F t (b + t • v) y) =
      ∫ t : ℝ, |t⁻¹|^3 * F (v+t⁻¹ • (b-y)) * seed y := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
    rw [expand,show b+t • v-y = t • v+(b-y) by abel,
      smul_add,inv_smul_smul₀ ht]
  rw [hh,integral_mul_const,hz,zero_mul]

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
variable {F G : Vel → ℝ} {a₁ a₂ : ℝ}

lemma off_path (p : Pt) (u : Vel) (t : ℝ) : off (p + t • driver u) u = off p u := by
  ext i
  simp [off,spatialPart]
  ring

lemma bump_smooth (u : Vel) : ContDiff ℝ 1 (fun p => seed (off p u)) :=
  ((seed_smooth.comp off_smooth).comp (contDiff_id.prodMk contDiff_const)).of_le
    (by simp)

lemma flow (p : Pt) (u : Vel) :
    D (Pi.single 0 1 : Pt) (fun p => seed (off p u)) p +
      ∑ i : Fin 3, u i * D (Pi.single i.succ 1 : Pt) (fun p => seed (off p u)) p = 0 := by
  have hh := D.path (bump_smooth u) (driver u) p
  simp only [off_path] at hh
  have he := hh.unique (hasDerivAt_const _ _)
  rw [D,direction_split,map_add,map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  exact he

lemma dtrack (F : Vel → ℝ) (u : Vel) (p e : Pt) :
    D e (fun x => track F x u) p = F u*D e (fun x => seed (off x u)) p := by
  have hh : ContDiff ℝ 1 (fun x => track F x u) :=
    contDiff_const.mul (bump_smooth u)
  exact (D.path hh e p).unique ((D.path (bump_smooth u) e p).const_mul _)

lemma local_flow (H : ℝ → ℝ) (p : Pt) (u : Vel) (j : Fin 4) :
    -D (Pi.single 0 1 : Pt) (fun x => track (profile H 0 j) x u) p +
    ∑ i : Fin 3, D (Pi.single i.succ 1 : Pt)
      (fun x => track (profile H i.succ j) x u) p = 0 := by
  have he := flow p u
  simp only [dtrack,profile,stream,driver_time,driver_space,Pi.neg_apply,
    Fin.sum_univ_succ] at he ⊢
  linear_combination -(driver (-u) j * H (a2 u)) * he

namespace Design
variable (Z : Design)

def tensor : Tensor := fun p i j => roll (profile Z.shell i j) p

lemma lane (i j : Fin 4) : Lane (profile Z.shell i j) Z.inner Z.top :=
  ⟨Z.profile_smooth _ _,Z.tp,fun _ => Z.profile_range⟩

lemma smooth : Cone.Smooth Z.tensor :=
  fun i j => roll_smooth (Z.profile_smooth i j) (Z.lane i j).compact

lemma symmetric : Symmetric Z.tensor := by
  intro p i j
  have he : profile Z.shell i j = profile Z.shell j i := by
    funext u
    rw [profile,profile,mul_comm (stream u i)]
  rw [tensor,tensor,he]

lemma conserved : Conserved Z.tensor := by
  intro p j
  let f := fun (k : Fin 4) (x : Pt) (u : Vel) => track (profile Z.shell k j) x u
  let g := fun k (u : Vel) => D (Pi.single k 1 : Pt) (fun x => f k x u) p
  have hk (k : Fin 4) : Local (f k) p := track_local (Z.lane k j).compact p
  have hs (k : Fin 4) : ContDiff ℝ 1 (f k).uncurry :=
    (track_smooth (Z.profile_smooth k j)).of_le (by simp)
  have he (k : Fin 4) : partialAt Z.tensor p k k j = ∫ u, g k u := by
    rw [← (C1.smooth Z.smooth).actual]
    exact (hk k).derive volume (hs k) _
  have hi (k : Fin 4) : Integrable (g k) := (hk k).int_D volume (hs k) _
  have hn : Integrable (fun u => -g 0 u) := (hi 0).neg
  have hu : Integrable (fun u => ∑ i : Fin 3, g i.succ u) :=
    integrable_finsetSum _ (fun i _ => hi i.succ)
  simp_rw [he]
  rw [←integral_neg,←integral_finsetSum _ (fun i _ => hi i.succ),
    ←integral_add hn hu]
  refine Eq.trans (b := ∫ _u : Vel, (0:ℝ)) ?_ (by simp)
  exact integral_congr_ae <| Eventually.of_forall fun u => local_flow _ p u j

theorem rays (hv : norm3 v < Z.inner) (b : Vel) (i j : Fin 4) :
    (∫ t, Z.tensor (chart b v t) i j) = 0 := by
  have hu : a2 v ≤ Z.inner^2 :=
    (norm3_sq _).symm.trans_le (pow_le_pow_left₀ (norm3_nonneg _) hv.le _)
  exact (Z.lane i j).invisible hv (fun w => Z.balance.inverted hu w i j) b

lemma strip (p : Pt) (hn : Z.tensor p ≠ 0) :
    Z.inner * |p 0| ≤ norm3 (spatialPart p)+1 ∧
    norm3 (spatialPart p) ≤ Z.top * |p 0|+1 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, Z.tensor p i j ≠ 0 := by
    by_contra! hh
    exact hn (funext fun i => funext (hh i))
  exact (Z.lane i j).strip hij

end Design

end Gravity.QEI.Both
