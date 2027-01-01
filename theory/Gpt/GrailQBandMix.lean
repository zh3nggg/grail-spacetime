import Gpt.GrailQBandCore
import Gpt.GrailQBandBase

/-! Compact time averaging of the signed double-cone tensor. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

def hop (p : Pt) (s : ℝ) := flat (-s,0)+p
def layer (m : ℕ) (i j : Fin 4) (p : Pt) (s : ℝ) :=
  bulb s * core m (hop p s) i j
def mixed (m : ℕ) : Tensor := fun p i j => ∫ s, layer m i j p s

@[simp] lemma hop_time (p : Pt) (s : ℝ) : hop p s 0 = p 0-s := by
  change -s+p 0 = _
  ring

@[simp] lemma hop_space (p : Pt) (s : ℝ) : spatialPart (hop p s) = spatialPart p := by
  ext i
  exact zero_add _

lemma hop_chart (v b : Vel) (t s : ℝ) :
    hop (chart b v t) s = chart (b+s • v) v (t-s) := by
  ext k
  cases k using Fin.cases with
  | zero => rw [hop_time,Shell.chart_time,Shell.chart_time]
  | succ k => change 0+(b k+t*v k) = b k+s*v k+(t-s)*v k; ring

@[fun_prop] lemma hop_smooth : ContDiff ℝ ∞ hop.uncurry := by
  change ContDiff ℝ ∞ (fun z : Pt × ℝ => flat (-z.2,0)+z.1)
  apply ContDiff.add _ contDiff_fst
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases <;> simp only [flat_time,flat_space,Pi.zero_apply] <;> fun_prop

lemma layer_smooth (m : ℕ) (i j : Fin 4) : ContDiff ℝ ∞ (layer m i j).uncurry :=
  (lamp.smooth.comp contDiff_snd).mul ((core_smooth m i j).comp hop_smooth)

lemma layer_local (m : ℕ) (i j : Fin 4) (p : Pt) : Local (layer m i j) p :=
  ⟨Icc 1 2,isCompact_Icc,Eventually.of_forall fun _ _ ht => by
    rw [layer,lamp.zero ht,zero_mul]⟩

lemma layer_int (m : ℕ) (i j : Fin 4) (p : Pt) : Integrable (layer m i j p) :=
  ((layer_smooth m i j).continuous.comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (layer_local m i j p).compact

theorem mixed_smooth (m : ℕ) : Cone.Smooth (mixed m) := by
  intro i j
  have hc : IsCompact (Icc (1:ℝ) 2) := isCompact_Icc
  have he (p : Pt) : mixed m p i j = ∫ s in Icc (1:ℝ) 2, layer m i j p s := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    rw [layer,lamp.zero hs,zero_mul]
  simp_rw [he]
  exact ContDiff.parametric_integral hc Subset.rfl hc.measure_lt_top.ne (layer_smooth m i j)

theorem mixed_symm (m : ℕ) : Symmetric (mixed m) := by
  intro p i j
  simp only [mixed,layer,core_symm m _ i j]

lemma layer_div (m : ℕ) (p : Pt) (s : ℝ) (j : Fin 4) :
    -D (Pi.single 0 1 : Pt) (fun x => layer m 0 j x s) p +
    ∑ i : Fin 3, D (Pi.single i.succ 1 : Pt)
      (fun x => layer m i.succ j x s) p = 0 := by
  let T := Gap.shift (core m) (flat (-s,0))
  have hh : C1 T := shift_valid (C1.smooth (core_smooth m)) _
  have he (i : Fin 4) :
      D (Pi.single i 1 : Pt) (fun x => layer m i j x s) p =
        bulb s * partialAt T p i i j := by
    change D _ (fun x => bulb s * T x i j) _ = _
    rw [D.mul contDiff_const (hh i j)]
    simp [D,hh.actual]
  simp_rw [he]
  rw [←Finset.mul_sum,←mul_neg,←mul_add]
  exact mul_eq_zero_of_right _ (shift_conserved (C1.smooth (core_smooth m))
    (core_conserved m) (flat (-s,0)) p j)

theorem mixed_conserved (m : ℕ) : Conserved (mixed m) := by
  intro p j
  have hs (i : Fin 4) : ContDiff ℝ 1 (layer m i j).uncurry :=
    (layer_smooth m i j).of_le (by simp)
  have he (k : Fin 4) : partialAt (mixed m) p k k j =
      ∫ s, D (Pi.single k 1 : Pt) (fun x => layer m k j x s) p := by
    rw [←(C1.smooth (mixed_smooth m)).actual]
    exact (layer_local m k j p).derive volume (hs k) _
  have hi (k : Fin 4) : Integrable (fun s =>
      D (Pi.single k 1 : Pt) (fun x => layer m k j x s) p) :=
    (layer_local m k j p).int_D volume (hs k) _
  have hu : Integrable (fun s => ∑ i : Fin 3, D (Pi.single i.succ 1 : Pt)
      (fun x => layer m i.succ j x s) p) :=
    integrable_finsetSum _ (fun i _ => hi i.succ)
  have hn : Integrable (fun s => -D (Pi.single 0 1 : Pt) (fun x => layer m 0 j x s) p) :=
    (hi 0).neg
  simp_rw [he]
  rw [←integral_neg,←integral_finsetSum _ (fun i _ => hi i.succ),
    ←integral_add hn hu]
  refine Eq.trans (b := ∫ _s : ℝ, (0:ℝ)) ?_ (by simp)
  exact integral_congr_ae (Eventually.of_forall fun s => layer_div m p s j)

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma hop_width (hs : bulb s ≠ 0) (hn : core m (hop p s) ≠ 0) :
    abs (norm3 (spatialPart p)- |p 0|) ≤ 4 := by
  obtain ⟨hl,hu⟩ := lamp.site s hs
  obtain ⟨hx,hy⟩ := core_range hn
  rw [hop_space,hop_time] at hx hy
  have hh : |s| ≤ 2 := by rw [abs_of_nonneg (by linarith : 0 ≤ s)]; exact hu
  have he := abs_add_le (p 0-s) s
  rw [sub_add_cancel] at he
  rw [abs_le]
  constructor <;> linarith [abs_sub (p 0) s]

theorem mixed_width (m : ℕ) : Width (mixed m) 4 := by
  refine ⟨by norm_num,fun p hn => ?_⟩
  by_contra ht
  apply hn
  funext i j
  have hz (s : ℝ) : layer m i j p s = 0 := by
    by_cases hs : bulb s = 0
    · simp [layer,hs]
    have he : core m (hop p s) = 0 :=
      Classical.byContradiction fun hu => ht (hop_width hs hu)
    simp [layer,he]
  simp [mixed,hz]

lemma sample_line (hv : a2 v < 1) (b : Vel) (t s : ℝ)
    (hs : bulb s ≠ 0) (hn : core m (hop (chart b v t) s) ≠ 0) :
    |t| ≤ (norm3 b+4)/(1-norm3 v) := by
  have he := (abs_le.mp (hop_width hs hn)).1
  change -4 ≤ norm3 (b+t • v) - |t| at he
  exact deadline ((norm3_small v).mpr hv) (b := b) (t := t) (L := 4) (by linarith)

def average (f : Pt → ℝ) (p : Pt) := ∫ s, bulb s * f (hop p s)

lemma exchange_layer {f : Pt → ℝ} (m n : ℕ) (hv : a2 v < 1) (b : Vel) (hf : Continuous f)
    (hn : ∀ p, f p ≠ 0 → core m p ≠ 0) :
    (∫ t, t^n * average f (chart b v t)) =
      ∫ s, bulb s * ∫ r : ℝ, (r+(center (b+s • v) v+s))^n *
        f (chart (b+s • v) v (r+center (b+s • v) v)) := by
  let g := fun t s : ℝ => t^n * (bulb s * f (hop (chart b v t) s))
  have hg : Continuous g.uncurry :=
    (continuous_fst.pow n).mul ((lamp.cont.comp continuous_snd).mul
      (hf.comp (hop_smooth.continuous.comp
        (((Shell.chart_cont ..).comp continuous_fst).prodMk continuous_snd))))
  let T := (norm3 b+4)/(1-norm3 v)
  have hk : HasCompactSupport g.uncurry := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := (1:ℝ)) (b := 2)))
    rintro ⟨t,s⟩ ht
    have hu : g t s ≠ 0 := ht
    have hs : bulb s ≠ 0 := fun h => hu (by simp [g,h])
    have he : f (hop (chart b v t) s) ≠ 0 := fun h => hu (by simp [g,h])
    exact ⟨abs_le.mp (sample_line hv b t s hs (hn _ he)),lamp.site s hs⟩
  have hi : Integrable g.uncurry ((volume : Measure ℝ).prod volume) :=
    hg.integrable_of_hasCompactSupport hk
  have he (t : ℝ) : t^n * average f (chart b v t) = ∫ s, g t s := by
    unfold average g
    rw [integral_const_mul]
  simp_rw [he]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only
  let d := center (b+s • v) v
  rw [←integral_add_right_eq_self (fun t => g t s) (d+s),←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  dsimp only [g]
  rw [hop_chart,show r+(d+s)-s=r+d by ring,mul_left_comm]

lemma average_entry (m : ℕ) (i j : Fin 4) (p : Pt) :
    average (fun z => core m z i j) p = mixed m p i j := rfl

lemma average_read (m : ℕ) (p : Pt) (U : Pt) :
    average (fun z => reading (core m) z U) p = reading (mixed m) p U := by
  have he (s : ℝ) : bulb s * reading (core m) (hop p s) U =
      ∑ i, ∑ j, U i * layer m i j p s * U j := by
    unfold reading layer
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi (i j : Fin 4) (_ : j ∈ Finset.univ) :
      Integrable (fun s => U i * layer m i j p s * U j) :=
    ((layer_int m _ _ _).const_mul _).mul_const _
  unfold average
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i)),reading]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (hi i)]
    simp only [integral_mul_const,integral_const_mul,mixed]

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

theorem mixed_low (m : ℕ) (hv : a2 v < 1) (b : Vel) (i j : Fin 4)
    (hn : n ≤ 2*m+2) :
    mom (mixed m) n i j v b = 0 := by
  have he := exchange_layer (v := v) (f := fun z => core m z i j) m n hv b
    (core_smooth m i j).continuous (fun p hp hx => hp (by simp [hx]))
  simp_rw [core_low m hv _ _ i j hn,mul_zero,integral_zero] at he
  exact he

theorem mixed_silent (m : ℕ) (hv : a2 v < 1) (b : Vel) (hn : n ≤ 2*m+2) :
    M (mixed m) n v b = 0 := by
  rw [M,read_power (C1.smooth (mixed_smooth m)) ((mixed_width m).stable hv)]
  simp [rayMoment,row,fun i j => mixed_low m hv b i j hn]

theorem mixed_top (m : ℕ) (hv : a2 v < 1) (b : Vel) :
    M (mixed m) (2*m+3) v b = (∫ s, bulb s) * charge v m := by
  have ht : Continuous (fun z => reading (core m) z (driver v)) := by
    unfold reading
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (core_smooth m i j).continuous).mul continuous_const
  have he := exchange_layer (f := fun z => reading (core m) z (driver v)) m (2*m+3) hv b
    ht (fun p hp hx => hp (by simp [reading,hx]))
  simp_rw [average_read,core_top m hv] at he
  rw [integral_mul_const] at he
  exact he

lemma mixed_nonzero (m : ℕ) (hv : a2 v < 1) (b : Vel) :
    M (mixed m) (2*m+3) v b ≠ 0 := by
  rw [mixed_top m hv]
  exact mul_ne_zero bulb_pos.ne' (charge_ne hv m)

lemma mixed_patch (m : ℕ) (hv : a2 v < 1) : v ∈ Patch (mixed m) := by
  refine ⟨(mixed_width m).stable hv,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [a2_cont.continuousAt.eventually (gt_mem_nhds hv)] with u hu b
  simpa only [M,amount,pow_zero,one_mul] using
    (mixed_silent m (v := u) hu b (by omega : 0 ≤ 2*m+2)).ge

end Gravity.QEI.Band
