import Gpt.GrailQGradedProbe

/-! The future fronts have an exact, positive physical mass asymptote.
All entries, including the two time-space blocks, are counted. -/

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)

def radius (y : ℝ) (z : Vel) := max (1/8) (sqrt (y^2+a2 z))
def snap (β y : ℝ) (z : Vel) (i j : Fin 4) :=
  radius y z ^ (-β-3) * mat β (1/(2*radius y z)) ((radius y z)⁻¹ • z) i j
def chargeAt (β y : ℝ) (z : Vel) := ∑ i, ∑ j, |snap β y z i j|
def total (β y : ℝ) := ∫ z, chargeAt β y z

lemma radius_pos (y : ℝ) (z : Vel) : 0 < radius y z :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

lemma chargeAt_nonneg (β y : ℝ) (z : Vel) : 0 ≤ chargeAt β y z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma chargeAt_cont (β : ℝ) : Continuous (chargeAt β).uncurry := by
  have hr : Continuous radius.uncurry := by
    change Continuous (fun p : Chart => max _ (sqrt (p.1^2+a2 p.2)))
    fun_prop
  have hp (p : Chart) : radius p.1 p.2 ≠ 0 := (radius_pos ..).ne'
  have hg : Continuous (fun p : Chart =>
      (1/(2*radius p.1 p.2),(radius p.1 p.2)⁻¹ • p.2)) :=
    (continuous_const.div (continuous_const.mul hr)
      (fun p => mul_ne_zero (by norm_num) (hp p))).prodMk ((hr.inv₀ hp).smul continuous_snd)
  change Continuous (fun p : Chart => ∑ i, ∑ j, |snap β p.1 p.2 i j|)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((hr.rpow_const (fun p => Or.inl (hp p))).mul ((mat_cont β i j).comp hg)).abs

lemma snap_zero (β : ℝ) (i j : Fin 4) {r : ℝ} (z : Vel) (hr : 0 < r)
    (hh : r < 1/4 ∨ 1/2 < r) :
    r ^ (-β-3) * mat β (1/(2*r)) (r⁻¹ • z) i j = 0 := by
  rw [mat_zero,mul_zero]
  rintro ⟨hl,hu⟩
  rw [le_div_iff₀ (by positivity : 0 < 2*r)] at hl
  rw [div_le_iff₀ (by positivity : 0 < 2*r)] at hu
  rcases hh with hh|hh <;> linarith

lemma chargeAt_zero (β y : ℝ) (z : Vel) (hz : z ∉ closedBall (0:Vel) 1) :
    chargeAt β y z = 0 := by
  rw [mem_closedBall,dist_zero_right,not_le] at hz
  have hh : 1/2 < radius y z := by
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    apply lt_of_lt_of_le ((show (1:ℝ)/2 < 1 by norm_num).trans (hz.trans_le (norm3_sup z)))
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  simp only [chargeAt,snap,snap_zero β _ _ z (radius_pos y z) (.inr hh),abs_zero,
    Finset.sum_const_zero]

lemma total_cont (β : ℝ) : Continuous (total β) := by
  have ht := continuous_parametric_integral_of_continuous
    (μ:=volume) (chargeAt_cont β) (isCompact_closedBall (0:Vel) 1)
  exact ht.congr (fun y => setIntegral_eq_integral_of_forall_compl_eq_zero (chargeAt_zero β y))

lemma snap_active (β : ℝ) : ∃ z, snap β 0 z 1 1 ≠ 0 := by
  obtain ⟨s,hs⟩ := bulb_second
  obtain ⟨hl,hu⟩ := lamp.next.next.site _ hs
  have hp := zero_lt_one.trans_le hl
  let r := 1/(2*s)
  let z := r • ek 0
  have hr : 0 < r := by unfold r; positivity
  have he : norm3 z = r := by simp [z,norm3_mul,fixed_radius,abs_of_pos hr]
  have hh : radius 0 z = r := by
    have hg : 1/8 ≤ r := (le_div_iff₀ (by positivity : 0 < 2*s)).mpr (by linarith)
    rw [radius,zero_pow (by decide : 2 ≠ 0),zero_add,show sqrt (a2 z) = r from he,
      max_eq_right hg]
  have h₁ : snap β 0 z 1 1 ≠ 0 := by
    have he' : 1/(2*r) = s := by unfold r; field_simp
    rw [snap,hh,he']
    apply mul_ne_zero (Real.rpow_pos_of_pos hr _).ne'
    change -(deriv (deriv bulb) s)/4 ≠ 0
    exact div_ne_zero (neg_ne_zero.mpr hs) (by norm_num)
  exact ⟨z,h₁⟩

lemma matrix_nonzero (T : Fin 4 → Fin 4 → ℝ) (h : T 1 1 ≠ 0) :
    (∑ i, ∑ j, |T i j|) ≠ 0 := by
  have hh (i : Fin 4) : 0 ≤ ∑ j, |T i j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : |T 1 1| ≤ ∑ j, |T 1 j| :=
    Finset.single_le_sum (f:=fun j => |T 1 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have he' : (∑ j, |T 1 j|) ≤ ∑ i, ∑ j, |T i j| :=
    Finset.single_le_sum (f:=fun i => ∑ j, |T i j|) (fun i _ => hh i) (Finset.mem_univ 1)
  exact ((abs_pos.mpr h).trans_le (he.trans he')).ne'

lemma snap_pos {f : Vel → ℝ} (hc : Continuous f)
    (hs : ∀ u ∉ closedBall (0:Vel) 1, f u = 0)
    (hn : ∀ u, 0 ≤ f u) (z : Vel) (hz : f z ≠ 0) : 0 < ∫ u, f u := by
  have hk : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) 1) ?_
    intro u hu
    exact Classical.byContradiction fun ht => hu (hs u ht)
  exact integral_pos_of_integrable_nonneg_ne_zero (x:=z) hc
    (hc.integrable_of_hasCompactSupport hk) hn hz

lemma total_pos (β : ℝ) : 0 < total β 0 := by
  obtain ⟨z,h₁⟩ := snap_active β
  have hc : Continuous (chargeAt β 0) := by
    have hh := (chargeAt_cont β).comp (show Continuous (fun z : Vel => ((0:ℝ),z)) by fun_prop)
    exact hh
  exact snap_pos hc (chargeAt_zero β 0) (chargeAt_nonneg β 0) z (matrix_nonzero (snap β 0 z) h₁)

end Gravity.QEI.Graded

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)

lemma snap_image (β : ℝ) (z : Vel) (ht : 0 < t) (i j : Fin 4) :
    snap β t⁻¹ z i j = t^(β+3) * front β (flat (t,t • z)) i j := by
  let r := W (t • z)/t
  have hw := W_pos (t • z)
  have hr : 0 < r := div_pos hw ht
  have he : sqrt (t⁻¹ ^ 2+a2 z) = r := by
    have he' : t⁻¹ ^ 2+a2 z = r^2 := by
      rw [show r^2 = W (t • z)^2 / t^2 by unfold r; ring,W_sq,a2_smul]
      field_simp
    rw [he',Real.sqrt_sq hr.le]
  have h₁ : rate t (t • z) = 1/(2*r) := by unfold rate r; field_simp
  have h₂ : stretch (t • z) = r⁻¹ • z := by
    rw [stretch,smul_smul,show r⁻¹ = (W (t • z))⁻¹*t by unfold r; field_simp]
  have h₃ : t^(β+3)*W (t • z)^(-β-3) = r^(-β-3) := by
    rw [show r = W (t • z) / t from rfl,Real.div_rpow hw.le ht.le,
      show -β-3= -(β+3) by ring,Real.rpow_neg ht.le,div_inv_eq_mul]
    ring
  rw [front_eq,←mul_assoc]
  change _ = t^(β+3)*W (t • z)^(-β-3) * mat β (rate t (t • z)) (stretch (t • z)) i j
  rw [h₁,h₂,h₃,snap,radius,he]
  rcases le_total (1/8) r with hh|hh
  · rw [max_eq_right hh]
  rw [max_eq_left hh,snap_zero β _ _ z (by norm_num : (0:ℝ) < 1/8) (.inl (by norm_num)),
    snap_zero β _ _ z hr (.inl (by linarith))]

theorem total_scaled (β : ℝ) (ht : 0 < t) :
    t^β * totalMass (front β) t = total β t⁻¹ := by
  have hg (z : Vel) : chargeAt β t⁻¹ z = t^(β+3)*spatial (front β) 0 t (t • z) := by
    simp only [chargeAt,snap_image β z ht,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _),
      spatial,zero_add,Finset.mul_sum]
    rfl
  unfold total totalMass
  simp_rw [hg]
  rw [integral_const_mul,Measure.integral_comp_smul volume (spatial (front β) 0 t),
    show Module.finrank ℝ Vel = 3 by simp [Vel],smul_eq_mul,abs_inv,abs_pow,abs_of_pos ht,
    Real.rpow_add ht,Real.rpow_ofNat]
  field_simp

theorem asymptote (β : ℝ) :
    0 < total β 0 ∧ Tendsto (fun t : ℝ => t^β * totalMass (front β) t)
      atTop (𝓝 (total β 0)) := by
  refine ⟨total_pos β,?_⟩
  have hh := (total_cont β).continuousAt.tendsto.comp
    (show Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero)
  exact hh.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (total_scaled β ht).symm)

end Gravity.QEI.Graded
