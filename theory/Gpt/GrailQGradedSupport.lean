import Gpt.GrailQGradedKernel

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

def stretch (z : Vel) := (W z)⁻¹ • z
def mat (β s : ℝ) (u : Vel) :=
  block (6*main β s - 4*a2 u*lower β s)
    (fun i => u i * deriv (main β) s) (-(deriv (deriv bulb) s)/4)

lemma stretch_strict (z : Vel) : a2 (stretch z) < 1 := by
  rw [stretch,a2_smul,inv_pow,inv_mul_lt_iff₀ (pow_pos (W_pos z) 2),W_sq]
  linarith

@[fun_prop] lemma stretch_cont : Continuous stretch :=
  (W_smooth.continuous.inv₀ (fun z => (W_pos z).ne')).smul continuous_id

@[fun_prop] lemma mat_cont (β : ℝ) (I J : Fin 4) :
    Continuous (fun p : Chart => mat β p.1 p.2 I J) := by
  have ha := (main_lamp β).cont
  have hb := (main_lamp β).next.cont
  have hc := (lower_lamp β).cont
  have hd := lamp.next.next.cont
  cases I using Fin.cases <;> cases J using Fin.cases <;> simp only [mat,block,Fin.cases_zero,
    Fin.cases_succ]
  · fun_prop
  · fun_prop
  · fun_prop
  · rename_i i j
    by_cases h : i=j <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma front_eq (β : ℝ) (p : Pt) (I J : Fin 4) :
    front β p I J = W (spatialPart p)^(-β-3) *
      mat β (rate (p 0) (spatialPart p)) (stretch (spatialPart p)) I J := by
  have hp := W_pos (spatialPart p)
  cases I using Fin.cases <;> cases J using Fin.cases <;>
    simp only [mat,front,block,Fin.cases_zero,Fin.cases_succ,charge,stream,thrust,face,
      stretch,a2_smul,Pi.smul_apply,smul_eq_mul,show -β-5= -β-3-1-1 by ring,
      show -β-4= -β-3-1 by ring,Real.rpow_sub_one hp.ne']
  · ring
  · ring
  · ring
  · split <;> ring

lemma mat_zero (β : ℝ) (hs : s ∉ Icc (1:ℝ) 2) (u : Vel) (I J : Fin 4) :
    mat β s u I J = 0 := by
  cases I using Fin.cases <;> cases J using Fin.cases <;>
    simp [mat,block,(main_lamp β).zero hs,(main_lamp β).next.zero hs,
      lamp.next.next.zero hs,(lower_lamp β).zero hs]

lemma front_site (hp : front β p ≠ 0) : rate (p 0) (spatialPart p) ∈ Icc (1:ℝ) 2 := by
  by_contra ht
  apply hp
  ext i j
  rw [front_eq,mat_zero β ht,mul_zero]
  rfl

lemma support_front (hp : front β p ≠ 0) :
    2*W (spatialPart p) ≤ p 0 ∧ p 0 ≤ 4*W (spatialPart p) := by
  obtain ⟨hl,hu⟩ := front_site hp
  have hw := W_pos (spatialPart p)
  unfold rate at hl hu
  constructor
  · linarith [(le_div_iff₀ (by positivity : 0 < 2*W (spatialPart p))).mp hl]
  linarith [(div_le_iff₀ (by positivity : 0 < 2*W (spatialPart p))).mp hu]

lemma W_compare (z : Vel) : norm3 z ≤ W z ∧ W z ≤ 1+norm3 z := by
  have hn := norm3_nonneg z
  have hw := W_pos z
  constructor <;> nlinarith [W_sq z,norm3_sq z]

lemma front_annulus (hp : front β p ≠ 0) :
    2 ≤ p 0 ∧ p 0/4-1 ≤ norm3 (spatialPart p) ∧ norm3 (spatialPart p) ≤ p 0/2 := by
  obtain ⟨h₁,h₂⟩ := support_front hp
  obtain ⟨hp',hq⟩ := W_compare (spatialPart p)
  have := W_ge (spatialPart p)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem front_outer (β : ℝ) : Outer (front β) (1/2) 0 :=
  fun p hp => by linarith [(front_annulus hp).2.2,le_abs_self (p 0)]

theorem front_stable (β : ℝ) : 0 ∈ Stable (front β) := by
  refine ⟨by simp [a2],1/8,by norm_num,8,?_⟩
  intro u hu t ht
  by_contra hn
  obtain ⟨h₁,h₂,_⟩ := front_annulus hn
  change 2 ≤ t at h₁
  change t/4-1 ≤ norm3 (t • u) at h₂
  rw [norm3_mul] at h₂
  rw [sub_zero] at hu
  rw [abs_of_pos (by linarith : 0 < t)] at ht h₂
  nlinarith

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

lemma W_shift (z w : Vel) : W (z+w) ≤ W z + norm3 w := by
  have he := pow_le_pow_left₀ (norm3_nonneg _) (norm3_add z w) 2
  rw [norm3_sq] at he
  have h₁ := mul_le_mul_of_nonneg_right (W_compare z).1 (norm3_nonneg w)
  nlinarith [W_pos z,W_sq z,W_sq (z+w),norm3_nonneg w,norm3_sq z]

lemma W_side (b v : Vel) (t : ℝ) : W b ≤ W (b+t • v)+ |t| * norm3 v := by
  simpa only [add_neg_cancel_right,norm3_neg,norm3_mul] using W_shift (b+t • v) (-(t • v))

lemma front_local (hv : norm3 v ≤ 1/16) (hb : front β (flat (t,b+t • v)) ≠ 0) :
    t ∈ Icc 0 (W b * 8) := by
  obtain ⟨hl,hu⟩ := support_front hb
  change 2*W (b+t • v) ≤ t at hl
  change t ≤ 4*W (b+t • v) at hu
  have hp := W_pos (b+t • v)
  have ht : 0 ≤ t := by linarith
  have hs := W_shift b (t • v)
  rw [norm3_mul,abs_of_nonneg ht] at hs
  exact ⟨ht,by nlinarith⟩

def zoom (v u : Vel) (y : ℝ) :=
  sqrt (max (1/4) (1-a2 u+a2 (u+y • v)))

lemma zoom_pos (v u : Vel) (y : ℝ) : 0 < zoom v u y :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

@[fun_prop] lemma zoom_cont : Continuous (fun p : (Vel × Vel) × ℝ =>
    zoom p.1.1 p.1.2 p.2) := by unfold zoom; fun_prop

lemma shifted (b v : Vel) (y : ℝ) :
    stretch b+y • v = (W b)⁻¹ • (b+(W b*y) • v) := by
  rw [smul_add,smul_smul,inv_mul_cancel_left₀ (W_pos b).ne']
  rfl

lemma zoom_eq (hv : norm3 v ≤ 1/16) (hy : y ∈ Icc (0:ℝ) 8) (b : Vel) :
    zoom v (stretch b) y = W (b+(W b*y) • v)/W b := by
  let z := b+(W b*y) • v
  have hp := W_pos b
  have hh : W b/2 ≤ W z := by
    have hh := W_side b v (W b*y)
    rw [abs_of_nonneg (mul_nonneg hp.le hy.1)] at hh
    change W b ≤ W z + _ at hh
    have hd := mul_le_mul_of_nonneg_left (show y*norm3 v ≤ 1/2 by
      nlinarith [hy.1,hy.2]) hp.le
    linarith
  have hq : 1-a2 (stretch b)+a2 (stretch b+y • v) = (W z/W b)^2 := by
    rw [shifted,stretch,a2_smul,a2_smul]
    change 1-(W b)⁻¹ ^ 2*a2 b + (W b)⁻¹ ^2*a2 z = _
    field_simp
    linarith [W_sq z,W_sq b]
  have hs : 1/2 ≤ W z/W b := (le_div_iff₀ hp).mpr (by linarith)
  rw [zoom,hq,max_eq_right (by nlinarith : (1:ℝ)/4 ≤ (W z/W b)^2),
    Real.sqrt_sq (by linarith : 0 ≤ W z/W b)]

def point (v u : Vel) (y : ℝ) : Chart :=
  (y/(2*zoom v u y),(zoom v u y)⁻¹ • (u+y • v))

@[fun_prop] lemma point_cont : Continuous (fun p : (Vel × Vel) × ℝ =>
    point p.1.1 p.1.2 p.2) :=
  (continuous_snd.div (continuous_const.mul zoom_cont)
    (fun p => mul_ne_zero (by norm_num) (zoom_pos ..).ne')).prodMk
    ((zoom_cont.inv₀ (fun p => (zoom_pos ..).ne')).smul
      (continuous_fst.snd.add (continuous_snd.smul continuous_fst.fst)))

lemma point_eq (hv : norm3 v ≤ 1/16) (hy : y ∈ Icc (0:ℝ) 8) (b : Vel) :
    point v (stretch b) y =
      (rate (W b*y) (b+(W b*y) • v),stretch (b+(W b*y) • v)) := by
  have hp := W_pos b
  have hw := W_pos (b+(W b*y) • v)
  rw [point,zoom_eq hv hy,shifted,smul_smul]
  congr 1
  · unfold rate; field_simp
  rw [stretch,inv_div,show W b / W (b+(W b*y) • v) * (W b)⁻¹ =
    (W (b+(W b*y) • v))⁻¹ by field_simp]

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

def lens (β : ℝ) (p : Vel × Vel) (y : ℝ) :=
  zoom p.1 p.2 y ^ (-β-3) *
    ∑ i, ∑ j, driver p.1 i * mat β (point p.1 p.2 y).1 (point p.1 p.2 y).2 i j *
      driver p.1 j

def view (β : ℝ) (v u : Vel) := ∫ y in Icc (0:ℝ) 8, lens β (v,u) y

lemma lens_cont (β : ℝ) : Continuous (lens β).uncurry := by
  have hm (i j : Fin 4) := (mat_cont β i j).comp point_cont
  have hd : Continuous (fun p : (Vel × Vel) × ℝ => driver p.1.1) :=
    driver_smooth.continuous.comp continuous_fst.fst
  refine (zoom_cont.rpow_const (fun _ => Or.inl (zoom_pos ..).ne')).mul ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_apply i |>.comp hd).mul (hm i j)).mul ((continuous_apply j).comp hd)

lemma view_cont (β : ℝ) : Continuous fun p : Vel × Vel => view β p.1 p.2 :=
  continuous_parametric_integral_of_continuous (lens_cont β) isCompact_Icc

lemma lens_eq (β : ℝ) (hv : norm3 v ≤ 1/16) (hy : y ∈ Icc (0:ℝ) 8) (b : Vel) :
    W b ^ (-β-3) * lens β (v,stretch b) y = line (front β) v b (W b*y) := by
  let z := b+(W b*y) • v
  have hp := W_pos b
  have hw := W_pos z
  have hh : W b ^ (-β-3) * zoom v (stretch b) y ^ (-β-3) = W z ^ (-β-3) := by
    rw [zoom_eq hv hy,←Real.mul_rpow hp.le (div_nonneg hw.le hp.le),
      mul_div_cancel₀ _ hp.ne']
  unfold lens
  rw [←mul_assoc,hh]
  simp only [point_eq hv hy]
  unfold line reading
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [front_eq]
  change W z ^ (-β-3) * (driver v i * mat β (rate (W b*y) z) (stretch z) i j *
      driver v j) = driver v i * (W z ^ (-β-3) *
      mat β (rate (W b*y) z) (stretch z) i j) * driver v j
  ring

theorem view_eq (β : ℝ) (hv : norm3 v ≤ 1/16) (b : Vel) :
    amount (front β) v b = W b^(-β-2) * view β v (stretch b) := by
  have hp := W_pos b
  have he (y : ℝ) (hy : y ∉ Icc (0:ℝ) 8) :
      line (front β) v b (W b*y) = 0 := by
    have hz : front β (flat (shear v (W b*y,b))) = 0 := by
      by_contra hn
      obtain ⟨hl,hu⟩ := front_local (t:=W b*y) (b:=b) hv hn
      have hh := le_of_mul_le_mul_left hu hp
      exact hy ⟨nonneg_of_mul_nonneg_right hl hp,hh⟩
    simp [line,reading,hz]
  have hq : W b ^ (-β-3) * view β v (stretch b) =
      (W b)⁻¹ * amount (front β) v b := by
    rw [view,←integral_const_mul,amount,←smul_eq_mul,←abs_of_pos (inv_pos.mpr hp),
      ←Measure.integral_comp_mul_left,←setIntegral_eq_integral_of_forall_compl_eq_zero he]
    exact setIntegral_congr_fun isClosed_Icc.measurableSet fun y hy => lens_eq β hv hy b
  rw [show -β-2= -β-3+1 by ring,Real.rpow_add hp,Real.rpow_one,mul_comm _ (W b),
    mul_assoc,hq,mul_inv_cancel_left₀ hp.ne']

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

lemma int_push (hh : Lamp H) (γ : ℝ) :
    (∫ y, push γ H y) = (γ-1)/2 * (∫ y, H y) := by
  let f := fun y => y * H y
  have hf : ContDiff ℝ 1 f := contDiff_id.mul (hh.smooth.of_le (by simp))
  have hk : HasCompactSupport f := hh.compact.mul_left
  have hi := D.integrable volume hf hk 1
  have hj : Integrable H := hh.cont.integrable_of_hasCompactSupport hh.compact
  have he (y : ℝ) : push γ H y = (γ-1)/2 * H y + (1/2)* D 1 f y := by
    have hu := ((hasDerivAt_id' y).mul (hh.diff y)).deriv
    change D 1 f y = _ at hu
    rw [hu,push,Band.tilt]; ring
  simp_rw [he]
  rw [integral_add (hj.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,D.zero volume hf hk, mul_zero,add_zero]

lemma lens_zero (β : ℝ) (u : Vel) (y : ℝ) :
    lens β (0,u) y =
      (6*main β ((1/2)*y) - 4*a2 u*lower β ((1/2)*y)) := by
  have hd : zoom 0 u y = 1 := by
    rw [zoom,smul_zero,add_zero,sub_add_cancel,max_eq_right (by norm_num : (1:ℝ)/4 ≤ 1),
      Real.sqrt_one]
  simp [lens,hd,Fin.sum_univ_succ,point,mat,block]
  ring_nf

theorem at_rest (β : ℝ) (u : Vel) :
    view β 0 u = 2*β*(3-(β+2)*a2 u)*(∫ y, bulb y) := by
  let H := fun s => 6*main β s - 4*a2 u*lower β s
  have he (y : ℝ) (hy : y ∉ Icc (0:ℝ) 8) : H (1/2*y)=0 := by
    have hn : (1:ℝ)/2*y ∉ Icc (1:ℝ) 2 := by
      intro hh
      exact hy ⟨by linarith [hh.1],by linarith [hh.2]⟩
    simp only [H,(main_lamp β).zero hn,(lower_lamp β).zero hn,mul_zero,sub_zero]
  have hi {F : ℝ → ℝ} (hh : Lamp F) : Integrable F := hh.cont.integrable_of_hasCompactSupport hh.compact
  have hl : (∫ y, lower β y) = (β+3-1)/2*(∫ y, main β y) :=
    int_push (main_lamp β) _
  have hm : (∫ y, main β y) = (β+1-1)/2*(∫ y, bulb y) := int_push lamp _
  unfold view
  simp_rw [lens_zero]
  change (∫ y in Icc (0:ℝ) 8, H ((1/2)*y)) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,
    Measure.integral_comp_mul_left H (1/2),smul_eq_mul,abs_of_pos (by norm_num : 0 < ((1:ℝ)/2)⁻¹)]
  unfold H
  rw [integral_sub ((hi (main_lamp β)).const_mul _) ((hi (lower_lamp β)).const_mul _),
    integral_const_mul,integral_const_mul,hl,hm]
  ring

theorem single (hb : 0 < β) (hu : β ≤ 1) (b : Vel) :
    0 < amount (front β) 0 b := by
  rw [view_eq β (by norm_num : norm3 0 ≤ 1/16),at_rest]
  have he : 0 < 3-(β+2)*a2 (stretch b) := by nlinarith [stretch_strict b]
  exact mul_pos (Real.rpow_pos_of_pos (W_pos _) _)
    (mul_pos (mul_pos (by positivity) he) Band.bulb_pos)


lemma compact_unit : IsCompact {u : Vel | a2 u ≤ 1} := by
  refine (isCompact_closedBall (0:Vel) 1).of_isClosed_subset
    (isClosed_le a2_cont continuous_const) ?_
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  change a2 z ≤ 1 at hz
  exact (norm3_sup z).trans (by nlinarith [norm3_sq z])

lemma view_rest (hb : 0 < β) (hu : β < 1) (u : Vel) (hh : a2 u ≤ 1) :
    0 < view β 0 u := by
  rw [at_rest]
  have hw : 0 < 3-(β+2)*a2 u := by nlinarith
  exact mul_pos (mul_pos (by positivity) hw) Band.bulb_pos

lemma nearby {f : Vel × Vel → ℝ} (hf : Continuous f)
    (hh : ∀ u : Vel, a2 u ≤ 1 → 0 < f (0,u)) :
    ∀ᶠ v in 𝓝 (0:Vel), ∀ u : Vel, a2 u ≤ 1 → 0 < f (v,u) := by
  have he : ({0}:Set Vel) ×ˢ {u : Vel | a2 u ≤ 1} ⊆ {p : Vel × Vel | 0 < f p} := by
    rintro ⟨v,u⟩ ⟨h₁,h₂⟩
    change v=0 at h₁
    subst v
    exact hh _ h₂
  have hs : IsOpen {p : Vel × Vel | 0 < f p} := isOpen_lt continuous_const hf
  obtain ⟨U,V,hU,_,hs,ht,hg⟩ := generalized_tube_lemma isCompact_singleton compact_unit hs he
  filter_upwards [hU.mem_nhds (hs (mem_singleton 0))] with v hv u hu
  exact hg (show (v,u) ∈ U ×ˢ V from ⟨hv,ht hu⟩)

theorem strict (hb : 0 < β) (hu : β < 1) :
    ∀ᶠ v in 𝓝 (0:Vel), ∀ b : Vel, 0 < amount (front β) v b := by
  have ha := nearby (view_cont β) (view_rest hb hu)
  have he : ∀ᶠ v in 𝓝 (0:Vel), norm3 v < 1/16 :=
    norm3_cont.continuousAt.eventually (gt_mem_nhds (by norm_num : norm3 0 < 1/16))
  filter_upwards [ha,he] with v hv hv' b
  rw [view_eq β hv'.le]
  have hh : 0 < view β v (stretch b) := hv _ (stretch_strict b).le
  exact mul_pos (Real.rpow_pos_of_pos (W_pos _) _) hh

theorem front_patch (hb : 0 < β) (hu : β < 1) : 0 ∈ Patch (front β) :=
  ⟨front_stable _,mem_interior_iff_mem_nhds.mpr <|
    (strict hb hu).mono fun _ hv b => (hv b).le⟩

end Gravity.QEI.Graded
