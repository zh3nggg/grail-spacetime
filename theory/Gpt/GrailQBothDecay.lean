import Gpt.GrailQBothDelta

/-! Uniform tail rates for the genuine conserved fields.  Compactly supported
velocity profiles remain so under the Euler derivatives used below. -/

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

def density (m : ℕ) (F : Vel → ℝ) (z : Vel) (t : ℝ) := t⁻¹ ^ m * F (t⁻¹ • z)

def radial (m : ℕ) (F : Vel → ℝ) (z : Vel) := -(m:ℝ) * F z - fderiv ℝ F z z

lemma radial_smooth (hf : ContDiff ℝ ∞ F) (m : ℕ) : ContDiff ℝ ∞ (radial m F) :=
  (contDiff_const.mul hf).sub ((hf.fderiv_right (by simp)).clm_apply contDiff_id)

lemma radial_compact (hk : HasCompactSupport F) (m : ℕ) :
    HasCompactSupport (radial m F) := by
  apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport F) from hk)
  intro z hz
  by_contra hn
  exact hz (by simp [radial,image_eq_zero_of_notMem_tsupport hn,fderiv_of_notMem_tsupport ℝ hn])

lemma density_deriv (hf : ContDiff ℝ ∞ F) (m : ℕ) (z : Vel) (ht : t ≠ 0) :
    HasDerivAt (density m F z) (density (m+1) (radial m F) z t) t := by
  have hh := (hasDerivAt_inv ht)
  have he := ((hf.differentiable (by simp) (t⁻¹ • z)).hasFDerivAt.comp_hasDerivAt t
    (hh.smul_const z))
  convert (hh.pow m).mul he using 1 <;> try rfl
  cases m <;> simp [density,radial,map_smul,smul_eq_mul,← inv_pow] <;> ring

lemma radial_bound (hf : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, |F z| ≤ B := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport F) from hk).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,fun z => ?_⟩
  by_cases hz : z ∈ tsupport F
  · rw [← Real.norm_eq_abs]
    exact (hC z hz).trans (le_max_left ..)
  rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
  exact zero_le_one.trans (le_max_right ..)

lemma later {u : ℝ} (hu : u ∈ Icc t (t+1)) : |t| ≤ |u|+1 := by
  rcases le_total 0 t with hh|hh
  · rw [abs_of_nonneg hh]
    linarith [le_abs_self u,hu.1]
  rw [abs_of_nonpos hh]
  linarith [neg_le_abs u,hu.2]

lemma pulse_D {f g : ℝ → ℝ} (h : ∀ t, t ≠ 0 → HasDerivAt f (g t) t)
    (n : ℕ) (ht : n < |t|) : HasDerivAt (pulse f n) (pulse g n t) t := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero] at ht
    exact h t (abs_pos.mp ht)
  | succ k ih =>
    push_cast at ht
    have hu := later (t := t) (u := t+1) ⟨by linarith,le_rfl⟩
    have h₁ := (ih (t := t+1) (by linarith)).comp t ((hasDerivAt_id' t).add_const 1)
    rw [mul_one] at h₁
    exact h₁.sub (ih (t := t) (by linarith))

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

theorem pulse_bound (hf : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) (m n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z t, 2*((n:ℝ)+1) ≤ |t| →
      |t|^(m+n) * |pulse (density m F z) n t| ≤ B := by
  induction n generalizing m F with
  | zero =>
    obtain ⟨B,hB,hb⟩ := radial_bound hf hk
    refine ⟨B,hB,fun z t ht => ?_⟩
    have hu : 0 < |t| := by push_cast at ht; linarith
    simp only [Nat.add_zero,pulse,density,abs_mul,abs_pow,abs_inv,←mul_assoc,
      inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hu.ne'),one_mul]
    exact hb _
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := ih (radial_smooth hf m) (radial_compact hk m) (m+1)
    refine ⟨2^(m+(k+1)) * C,by positivity,fun z t ht => ?_⟩
    push_cast at ht
    let f := pulse (density m F z) k
    let g := pulse (density (m+1) (radial m F) z) k
    have hd (u : ℝ) (hu : u ∈ Icc t (t+1)) : HasDerivAt f (g u) u :=
      pulse_D (fun _ hv => density_deriv hf m z hv) k (by linarith [later hu])
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g (show t < t+1 by linarith)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => hd r (Ioo_subset_Icc_self hr))
    rw [add_sub_cancel_left,div_one] at he
    have h₁ := later (Ioo_subset_Icc_self hu)
    have h₂ : 2*((k:ℝ)+1) ≤ |u| := by linarith
    have h₃ : |t| ≤ 2*|u| := by linarith
    have hi : |u|^(m+(k+1))*|g u| ≤ C := by
      rw [show m+(k+1) = m+1+k by omega]
      exact hc z u h₂
    change |t|^(m+(k+1)) * |f (t+1)-f t| ≤ _
    rw [← he]
    calc
      _ ≤ (2*|u|)^(m+(k+1)) * |g u| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h₃ _) (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left hi (by positivity)

lemma pulse_int (hf : Lane F a₁ a₂) (x : Vel) (m : ℕ) (ht : m < |t|) :
    Integrable (fun y => pulse (fun s => expand F s x y) m t) ∧
    pulse (fun s => roll F (flat (s,x))) m t =
      ∫ y, pulse (fun s => expand F s x y) m t := by
  induction m generalizing t with
  | zero =>
    rw [Nat.cast_zero] at ht
    exact ⟨expand_int hf.smooth.continuous t x,roll_expand F x (abs_pos.mp ht)⟩
  | succ k ih =>
    push_cast at ht
    obtain ⟨h₁,e₁⟩ := ih (t := t+1) (by linarith [later (t := t) (u := t+1) ⟨by linarith,le_rfl⟩])
    obtain ⟨h₂,e₂⟩ := ih (t := t) (by linarith)
    exact ⟨h₁.sub' h₂,by simp only [pulse,e₁,e₂,integral_sub h₁ h₂]⟩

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

lemma positive_branch (F : Vel → ℝ) (x y : Vel) (n : ℕ) (ht : 0 < t) :
    pulse (fun r => expand F r x y) n t =
      pulse (density 3 F (x-y)) n t * seed y := by
  induction n generalizing t with
  | zero => simp only [pulse,expand,density,abs_of_pos (inv_pos.mpr ht)]
  | succ k ih =>
    simp only [pulse]
    rw [ih (by linarith : 0 < t+1),ih ht,sub_mul]

lemma negative_branch (F : Vel → ℝ) (x y : Vel) (n : ℕ) (ht : t < -(n:ℝ)) :
    pulse (fun r => expand F r x y) n t =
      -(pulse (density 3 F (x-y)) n t * seed y) := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero, neg_zero] at ht
    simp only [pulse,expand,density,abs_of_neg (inv_lt_zero.mpr ht)]
    ring
  | succ k ih =>
    push_cast at ht
    simp only [pulse]
    rw [ih (by linarith : t+1 < -(k:ℝ)),ih (by linarith : t < -(k:ℝ))]
    ring

lemma absolute_branch (F : Vel → ℝ) (x y : Vel) (n : ℕ) (ht : n < |t|) :
    |pulse (fun r => expand F r x y) n t| =
      |pulse (density 3 F (x-y)) n t| * seed y := by
  rcases le_or_gt t 0 with h|h
  · rw [abs_of_nonpos h] at ht
    rw [negative_branch _ _ _ _ (by linarith : t < -(n:ℝ)),abs_neg,abs_mul,
      abs_of_nonneg (seed_nonneg y)]
  rw [positive_branch _ _ _ _ h,abs_mul,abs_of_nonneg (seed_nonneg y)]

namespace Design
variable (Z : Design)

theorem point_rate (m : ℕ) (i j : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Vel, ∀ t : ℝ, 2*((m:ℝ)+1) ≤ |t| →
      |t|^(3+m) * |Z.model m (flat (t,x)) i j| ≤ C := by
  let F := profile Z.shell i j
  have hf : Lane F Z.inner Z.top := Z.lane i j
  obtain ⟨B,hB,hb⟩ := pulse_bound hf.smooth hf.compact 3 m
  have hp : 0 ≤ ∫ y, seed y := integral_nonneg seed_nonneg
  refine ⟨B*(∫ y, seed y)+1,by positivity,fun x t ht => ?_⟩
  have ht' : m < |t| := by linarith
  have he := (pulse_int hf x m ht').2
  rw [model,delayed_value]
  change |t|^(3+m) * |pulse (fun s => roll F (flat (s,x))) m t| ≤ _
  rw [he,← Real.norm_eq_abs]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  have hc : ∀ᵐ y ∂(volume : Measure Vel),
      ‖|t|^(3+m) * pulse (fun s => expand F s x y) m t‖ ≤ B * seed y := by
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |t|^(3+m)),
      absolute_branch _ _ _ _ ht',←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb _ _ ht) (seed_nonneg _)
  have hh := norm_integral_le_of_norm_le (seed_int.const_mul B) hc
  rw [integral_const_mul,integral_const_mul,norm_mul,Real.norm_eq_abs (|t|^(3+m)),
    abs_of_nonneg (by positivity : 0 ≤ |t|^(3+m))] at hh
  exact hh

end Design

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

def Rate (S : Tensor) (m : ℕ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, ∀ x : Vel,
    (max |t| 1)^(3+m) * spatial S 0 t x ≤ D

lemma Rate.bounded (hr : Rate S m) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : Pt, ∀ i j, |S p i j| ≤ B := by
  obtain ⟨B,hB,hb⟩ := hr
  refine ⟨B,hB,fun p i j => ?_⟩
  have he : spatial S 0 (p 0) (spatialPart p) = ∑ i, ∑ j, |S p i j| := by
    unfold spatial
    rw [zero_add]
    change (∑ i, ∑ j, |S (flat (split4 p)) i j|) = _
    rw [flat_split4]
  have hh := hb (p 0) (spatialPart p)
  rw [he] at hh
  have hz (k : Fin 4) : 0 ≤ ∑ j, |S p k j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact ((Finset.single_le_sum (f := fun j => |S p i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |S p i j|) (fun k _ => hz k)
      (Finset.mem_univ i))).trans
      ((le_mul_of_one_le_left (Finset.sum_nonneg fun k _ => hz k)
        (one_le_pow₀ (le_max_right |p 0| 1))).trans hh)

lemma Rate.decay (hr : Rate S m) (ho : Outer S c L) (hl : 0 ≤ L) : Decay S m := by
  obtain ⟨C,hC,hc⟩ := hr
  let K := closedBall (0:Vel) (c+L)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hp : 0 ≤ volume.real K := measureReal_nonneg
  refine ⟨C*volume.real K+1,by positivity,1,fun t ht => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  let f := fun z : Vel => |t|^(3+m)*spatial S 0 t (t • z)
  have he : (∫ z, f z) = |t|^m*totalMass S t := by
    unfold f totalMass
    rw [integral_const_mul,Measure.integral_comp_smul volume (spatial S 0 t),
      show Module.finrank ℝ Vel = 3 by simp [Vel],smul_eq_mul,abs_inv,abs_pow,pow_add]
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
    change |t|^(3+m) * (∑ i, ∑ j, |S (flat (t,t • z)) i j|) = 0
    simp [hn]
  have hb (z : Vel) (_ : z ∈ K) : ‖f z‖ ≤ C := by
    have hh := hc t (t • z)
    rw [max_eq_left ht] at hh
    rw [Real.norm_eq_abs,abs_of_nonneg]
    · exact hh
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hk.measure_lt_top hb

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

lemma point_bound (m : ℕ) (i j : Fin 4) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ∀ x : Vel,
      (max |t| 1)^(3+m) * |Z.model m (flat (t,x)) i j| ≤ B := by
  obtain ⟨C,hC,hc⟩ := Z.point_rate m i j
  let T := 2*((m:ℝ)+1)
  let R := Z.top*T + (1+Z.top*m)
  let K := (Icc (-T) T).prod (closedBall (0:Vel) R)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let f := fun z : Chart => (max |z.1| 1)^(3+m) * |Z.model m (flat z) i j|
  have hf : Continuous f :=
    (((continuous_fst.abs).max continuous_const).pow _).mul
      ((((Z.regularity m).1 i j).continuous.comp flat_cont).abs)
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C D,lt_max_of_lt_left hC,fun t x => ?_⟩
  rcases le_total T |t| with ht|ht
  · rw [max_eq_left (show 1 ≤ |t| from le_trans (by unfold T; linarith : 1 ≤ T) ht)]
    exact (hc x t ht).trans (le_max_left ..)
  by_cases hn : Z.model m (flat (t,x)) = 0
  · simp only [hn,Pi.zero_apply,abs_zero,mul_zero]
    exact hC.le.trans (le_max_left ..)
  have hz : (t,x) ∈ K := by
    refine ⟨abs_le.mp ht,?_⟩
    rw [mem_closedBall,dist_zero_right]
    exact (norm3_sup _).trans ((Z.outer_bound m _ hn).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left ht Z.tp.le) _))
  have hh := hD (t,x) hz
  rw [Real.norm_eq_abs] at hh
  exact ((le_abs_self _).trans hh).trans (le_max_right ..)

theorem rate (m : ℕ) : Rate (Z.model m) m := by
  choose B hB hb using Z.point_bound m
  refine ⟨(∑ i, ∑ j, B i j)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hB i j).le) zero_lt_one,
    fun t x => ?_⟩
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  unfold spatial
  rw [zero_add,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hb i j t x

theorem decay (m : ℕ) : Decay (Z.model m) m :=
  (Z.rate m).decay (Z.outer_bound m) (by have := Z.tp; positivity)

end Design

end Gravity.QEI.Both
