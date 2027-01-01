import Gpt.GrailQGradedWeight
import Gpt.GrailQGradedSupport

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

lemma scale_price (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) (hβ : 0 ≤ β)
    {C : ℝ} (hC : 0 < C) (hN : ∀ t : ℝ, 1 ≤ |t| → |t|^β * totalMass S t ≤ C) :
    Bound S (β-1) := by
  intro A hA
  have ha := zero_lt_one.trans hA
  refine ⟨2*A*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 1)] with R hR
  obtain ⟨hr,ht⟩ := max_le_iff.mp hR
  have ht' := zero_lt_one.trans_le ht
  let I := Icc (-(A*R)) (A*R)
  have hi : Integrable (I.indicator fun _ => C) :=
    (integrable_indicator_iff isCompact_Icc.measurableSet).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hu : R^β*window S A R ≤ ∫ t : ℝ, I.indicator (fun _ => C) t := by
    rw [window,←integral_const_mul]
    apply integral_mono ((bill_int h ho hp _ _).const_mul _) hi
    intro t
    change R^β*bill S A R t ≤ _
    by_cases hz : t ∈ zone A R
    · rw [bill,indicator_of_mem hz,indicator_of_mem (show t ∈ I from abs_le.mp hz.2)]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht'.le hz.1 hβ)
        (total_nonneg _ _)).trans (hN t (hr.trans hz.1))
    rw [bill,indicator_of_notMem hz,mul_zero]
    exact indicator_nonneg (fun _ _ => hC.le) _
  have he : ∫ t : ℝ, I.indicator (fun _ => C) t = 2*A*C*R := by
    rw [integral_indicator isCompact_Icc.measurableSet,setIntegral_const,smul_eq_mul]
    simp only [Real.volume_real_Icc_of_le (by linarith [mul_pos ha ht'] :
      -(A*R) ≤ A*R)]
    ring
  rw [he,show R^β=R^(β-1)*R by rw [Real.rpow_sub_one ht'.ne',div_mul_cancel₀ _ ht'.ne'],mul_right_comm] at hu
  exact le_of_mul_le_mul_right hu ht'


lemma scale_mass (ho : Outer S c L) (hl : 0 ≤ L)
    {C : ℝ} (hC : 0 < C) (hc : ∀ t : ℝ, ∀ z : Vel, |t|^(β+3) * spatial S 0 t z ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ |t| → |t|^β * totalMass S t ≤ B := by
  let K := closedBall (0:Vel) (c+L)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hp : 0 ≤ volume.real K := measureReal_nonneg
  refine ⟨C*volume.real K+1,by positivity,fun t ht => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  let f := fun z : Vel => |t|^(β+3)*spatial S 0 t (t • z)
  have he : (∫ z, f z) = |t|^β *totalMass S t := by
    unfold f totalMass
    rw [integral_const_mul,Measure.integral_comp_smul volume (spatial S 0 t),
      show Module.finrank ℝ Vel = 3 by simp [Vel],smul_eq_mul,abs_inv,abs_pow,Real.rpow_add ht',Real.rpow_ofNat]
    have hx : |t|^3 ≠ 0 := pow_ne_zero _ ht'.ne'
    field_simp
  have hz (z : Vel) (hz : z ∉ K) : f z = 0 := by
    have hn : S (flat (t,t • z)) = 0 := by
      by_contra hn
      have hh := ho _ hn
      change norm3 (t • z) ≤ c*|t|+L at hh
      rw [norm3_mul] at hh
      apply hz
      unfold K
      rw [mem_closedBall,dist_zero_right]
      exact (norm3_sup _).trans (le_of_mul_le_mul_left (by
        linarith only [hh,mul_le_mul_of_nonneg_right ht hl]) ht')
    unfold f spatial
    rw [zero_add]
    change |t|^(β+3) * (∑ i, ∑ j, |S (flat (t,t • z)) i j|) = 0
    simp [hn]
  have hb (z : Vel) (_ : z ∈ K) : ‖f z‖ ≤ C := by
    have hh := hc t (t • z)
    rw [Real.norm_eq_abs,abs_of_nonneg]
    · exact hh
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hk.measure_lt_top hb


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

lemma front_point (hβ : 0 ≤ β) (i j : Fin 4) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : Pt, |p 0|^(β+3) * |front β p i j| ≤ B := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(1:ℝ)) (b:=2)).prod compact_unit).exists_bound_of_continuousOn
    ((mat_cont β i j).continuousOn (s:=(Icc 1 2 ×ˢ {u : Vel | a2 u ≤ 1})))
  refine ⟨(4:ℝ)^(β+3) * (|C|+1),by positivity,fun p => ?_⟩
  by_cases hp : front β p = 0
  · rw [hp]
    simp only [Pi.zero_apply,abs_zero,mul_zero]
    positivity
  let z := spatialPart p
  let y := rate (p 0) z
  have hh : |mat β y (stretch z) i j| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC (y,stretch z) ⟨front_site hp,(stretch_strict _).le⟩
  have hw := W_pos z
  have hs : |p 0| ≤ 4 * W z := by
    rw [abs_of_nonneg (by linarith [(front_annulus hp).1] : 0 ≤ p 0)]
    exact (support_front hp).2
  have hb : |p 0|^(β+3)*W z ^ (-β-3) ≤ (4:ℝ)^(β+3) := by
    rw [show -β-3= -(β+3) by ring,Real.rpow_neg hw.le,←div_eq_mul_inv,
      ←Real.div_rpow (abs_nonneg _) hw.le]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hw).mpr hs) (by linarith)
  rw [front_eq,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hw _),←mul_assoc]
  exact mul_le_mul hb (hh.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
    (abs_nonneg _) (by positivity)

lemma front_total (hβ : 0 ≤ β) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ |t| → |t|^β * totalMass (front β) t ≤ B := by
  choose B hB hb using front_point hβ
  apply scale_mass (front_outer β) le_rfl (C:=(∑ i, ∑ j, B i j)+1)
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (hB i j).le) zero_lt_one)
  intro t z
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  unfold spatial
  rw [zero_add,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hb i j (flat (t,z))

lemma front_c1 (β : ℝ) : C1 (front β) := fun i j =>
  (front_smooth β i j).of_le (by simp)

theorem front_bound (hβ : 0 ≤ β) : Bound (front β) (β-1) := by
  obtain ⟨_,hC,hc⟩ := front_total hβ
  exact scale_price (front_c1 _) (front_outer β) (by norm_num) hβ hC hc

lemma single_order : Order (front 1) 0 :=
  bound_nat.mp (by simpa using (front_bound (by norm_num : (0:ℝ) ≤ 1)))

theorem opening (hσ : σ < 0) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ Bound (front β) σ ∧ Tiny (front β) σ ∧
      0 ∈ Patch (front β) ∧ (∀ᶠ v in 𝓝 (0:Vel), ∀ b : Vel, 0 < amount (front β) v b) := by
  obtain ⟨β,hb,hu⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1)
    (by linarith : σ+1<1))
  obtain ⟨hβ,hs⟩ := max_lt_iff.mp hb
  have hh : σ < β-1 := by linarith
  have hw := front_bound hβ.le
  exact ⟨β,hβ,hu,hw.mono hh.le,(hw.long (front_c1 _) (front_outer _) (by norm_num)).tiny
    (front_c1 _) (front_outer _) (by norm_num) hh,front_patch hβ hu,strict hβ hu⟩

end Gravity.QEI.Graded
