import Gpt.GravityAuditPulseBudget
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
A smooth positive superposition of freely translated null beams.
The shift by one unit of coordinate time makes every timelike worldline
meet the interior of a beam and leaves a common compact observation window
on the selected family of light lines.
-/

noncomputable section
namespace Gravity.Flash.Pulse.Dust
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal
open Gravity.Flash.Virial

abbrev Sky := ↥(Metric.sphere (0:Space) 1)
abbrev μ : Measure Sky := (volume : Measure Space).toSphere
local instance : CompactSpace Sky := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

def total : ℝ := μ.real univ

theorem total_pos : 0 ≤ total := measureReal_nonneg

theorem unit (n : Sky) : ‖n.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using n.property

def bump : ContDiffBump (0:Space) := ⟨1/8,1/4,by norm_num,by norm_num⟩

theorem bump_zero : bump (0:Space) = 1 := bump.one_of_mem_closedBall
  (Metric.mem_closedBall_self bump.rIn_pos.le)

theorem bump_small {z : Space} (h : bump z ≠ 0) : ‖z‖ < 1/4 := by
  have hh : z ∈ Function.support bump := h
  rw [bump.support_eq,Metric.mem_ball,dist_zero_right] at hh
  exact hh

def offset (p : Event) (n : Space) := p.2 - (p.1-1) • n
def weight (n : Space) (u : Event) := u.1 - ⟪u.2,n⟫

def packet (u w p : Event) (n : Space) :=
  weight n u * (bump (offset p n) * weight n w)

def value (u w p : Event) := ∫ n : Sky, packet u w p n.val ∂μ

lemma packet_smooth (u w : Event) : ContDiff ℝ ∞ (packet u w).uncurry := by
  have hh : ContDiff ℝ ∞ (fun z : Event × Space => bump (offset z.1 z.2)) := by
    apply bump.contDiff.comp
    unfold offset
    fun_prop
  unfold Function.uncurry packet weight
  exact (contDiff_const.sub (contDiff_const.inner ℝ contDiff_snd)).mul
    (hh.mul (contDiff_const.sub (contDiff_const.inner ℝ contDiff_snd)))

set_option maxHeartbeats 600000 in
lemma packet_cont (u w p : Event) : Continuous (fun n : Sky => packet u w p n.val) :=
  ((packet_smooth u w).continuous.comp (f := fun n : Sky => (p,n.val))
    (continuous_const.prodMk continuous_subtypeVal))

lemma packet_int (u w p : Event) : Integrable (fun n : Sky => packet u w p n.val) μ :=
  (packet_cont _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 600000 in
theorem smooth (u w : Event) : ContDiff ℝ ∞ (value u w) := by
  let ν : Measure Space := Measure.map (fun n : Sky => n.val) μ
  have hi : ∀ᵐ n ∂ν, n ∈ Metric.sphere (0:Space) 1 := by
    apply ae_map_iff (continuous_subtypeVal.measurable.aemeasurable)
      (isClosed_sphere.measurableSet) |>.mpr
    exact Eventually.of_forall fun n => n.property
  have eq : value u w = fun p => ∫ n in Metric.sphere (0:Space) 1, packet u w p n ∂ν := by
    funext p
    have hc : Continuous (packet u w p) :=
      (packet_smooth u w).continuous.comp (f := fun n : Space => (p,n))
        (continuous_const.prodMk continuous_id)
    rw [Measure.restrict_eq_self_of_ae_mem hi]
    exact (integral_map continuous_subtypeVal.measurable.aemeasurable
      hc.aestronglyMeasurable).symm
  rw [eq]
  exact (packet_smooth u w).parametric_integral (isCompact_sphere _ _) Subset.rfl
    (measure_ne_top ν _)

theorem value_symm (u w p : Event) : value u w p = value w u p := by
  apply integral_congr_ae
  filter_upwards with n
  unfold packet
  ring

theorem value_add (u x w p : Event) : value (u+x) w p = value u w p + value x w p := by
  unfold value
  rw [← integral_add (packet_int u w p) (packet_int x w p)]
  apply integral_congr_ae
  filter_upwards with n
  simp only [packet,weight,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

theorem value_mul (c : ℝ) (u w p : Event) : value (c • u) w p = c * value u w p := by
  unfold value
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with n
  simp only [packet,weight,show (c • u).1 = c*u.1 from rfl,show (c • u).2 = c • u.2 from rfl,
    real_inner_smul_left]
  ring

def field : Field := fun p => LinearMap.mk₂ ℝ (fun x y : Event => value x y p)
    (fun x y z => value_add x y z p)
    (fun r x y => value_mul r x y p)
    (fun x y z => by
      rw [value_symm x (y+z),value_add,value_symm y x,value_symm z x])
    (fun r x y => by
      rw [value_symm x (r • y),value_mul,value_symm y x]; rfl)

theorem field_eq (u w p : Event) : field p u w = value u w p := rfl

private def gradP (u w p : Event) (n : Sky) : Event →L[ℝ] ℝ :=
  (fderiv ℝ (packet u w).uncurry (p,n.val)).comp
    (ContinuousLinearMap.inl ℝ Event Space)

set_option maxHeartbeats 600000 in
private theorem partialP (u w p : Event) (n : Sky) :
    HasFDerivAt (fun q => packet u w q n.val) (gradP u w p n) p := by
  have hi : HasFDerivAt (fun q : Event => (q,n.val))
      (ContinuousLinearMap.inl ℝ Event Space) p :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact (((packet_smooth u w).differentiable (by simp) (p,n.val)).hasFDerivAt.comp p hi)

private theorem grad_cont (u w : Event) : Continuous (gradP u w).uncurry := by
  have hc := (packet_smooth u w).continuous_fderiv (by simp)
  have he : Continuous (fun p : Event × Sky => fderiv ℝ (packet u w).uncurry
      (p.1,p.2.val)) := hc.comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd))
  unfold Function.uncurry gradP
  fun_prop

private theorem grad_int (u w p : Event) : Integrable (gradP u w p) μ :=
  ((grad_cont u w).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem derivative (u w p v : Event) : fderiv ℝ (value u w) p v =
    ∫ n : Sky, fderiv ℝ (fun q => packet u w q n.val) p v ∂μ := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod (isCompact_univ (X:=Sky))).exists_bound_of_continuousOn
    (grad_cont u w).continuousOn
  have hh : HasFDerivAt (value u w) (∫ n, gradP u w p n ∂μ) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun q (n : Sky) => packet u w q n.val) (F' := gradP u w)
      (bound := fun _ => C) (Metric.closedBall_mem_nhds p one_pos)
      (Eventually.of_forall fun _ => (packet_int _ _ _).aestronglyMeasurable)
      (packet_int _ _ _) (grad_int u w p).aestronglyMeasurable
      ?_ (integrable_const _) (Eventually.of_forall fun n q _ => partialP u w q n)
    exact Eventually.of_forall fun n q hq => hC (q,n) ⟨hq,mem_univ _⟩
  rw [hh.fderiv,ContinuousLinearMap.integral_apply (grad_int u w p)]
  apply integral_congr_ae
  filter_upwards with n
  rw [(partialP u w p n).fderiv]

lemma divergence_packet (w p : Event) (n : Sky) :
    fderiv ℝ (fun q => packet (1,0) w q n.val) p (1,0) =
      ∑ i : Fin 3, fderiv ℝ (fun q => packet (0,axes i) w q n.val) p (0,axes i) := by
  let g := fun q => packet (1,0) w q n.val
  let k : Event := (1,n.val)
  have he (t : ℝ) : offset (p+t • k) n.val = offset p n.val := by
    simp only [offset,Prod.fst_add,Prod.snd_add,show (t • k).1 = t*1 from rfl,
      show (t • k).2 = t • n.val from rfl,mul_one]
    rw [show p.1 + t - 1 = p.1 - 1 + t by ring,add_smul]
    abel
  have hg : (fun t : ℝ => g (p+t • k)) = fun _ => g p := by
    funext t
    simp only [g,packet,he]
  have h₀ : fderiv ℝ g p k = 0 := by
    have hr : HasDerivAt (fun t : ℝ => p+t • k) k 0 :=
      by simpa using (((hasDerivAt_id' (0:ℝ)).smul_const k).const_add p)
    have hd := ((partialP (1,0) w (p+(0:ℝ) • k) n).comp_hasDerivAt 0 hr)
    change HasDerivAt (fun t : ℝ => g (p+t • k)) (gradP (1,0) w (p+(0:ℝ) • k) n k) 0 at hd
    rw [hg,zero_smul,add_zero] at hd
    change fderiv ℝ (fun q => packet (1,0) w q n.val) p k = _
    rw [(partialP _ _ _ _).fderiv]
    exact hd.unique (hasDerivAt_const _ _)
  have h₁ (i : Fin 3) : fderiv ℝ (fun q => packet (0,axes i) w q n.val) p (0,axes i) =
      -(⟪axes i,n.val⟫ * grad (axes i) g p) := by
    have hj : (fun q => packet (0,axes i) w q n.val) =
        fun q => (-⟪axes i,n.val⟫) * g q := by
      funext q
      simp only [packet,weight,g,inner_zero_left,sub_zero,one_mul,zero_sub]
    rw [hj,fderiv_const_mul ((partialP (1,0) w p n).differentiableAt)]
    change (-⟪axes i,n.val⟫) * grad (axes i) g p = _
    rw [neg_mul]
  rw [show k = (1,0) + ((0,n.val):Event) from by simp [k],map_add] at h₀
  simp_rw [h₁]
  rw [Finset.sum_neg_distrib,contract_grad]
  exact eq_neg_of_add_eq_zero_left h₀

set_option maxHeartbeats 600000 in
theorem conservation (w p : Event) :
    fderiv ℝ (value (1,0) w) p (1,0) =
      ∑ i : Fin 3, fderiv ℝ (value (0,axes i) w) p (0,axes i) := by
  have hi (i : Fin 3) : Integrable
      (fun n : Sky => fderiv ℝ (fun q => packet (0,axes i) w q n.val) p (0,axes i)) μ := by
    simp_rw [(partialP _ _ _ _).fderiv]
    have hc : Continuous (gradP (0,axes i) w p) :=
      (grad_cont (0,axes i) w).comp (f := fun n : Sky => (p,n))
        (continuous_const.prodMk continuous_id)
    exact (hc.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [derivative]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with n
  exact divergence_packet w p n

theorem regular : Regular field :=
  ⟨fun u w => (smooth u w).of_le (by simp),fun _ _ _ => value_symm _ _ _,conservation⟩

theorem trace (p : Event) : Trace field p = 0 := by
  simp only [Trace,field_eq,value]
  rw [← integral_finsetSum _ (fun i _ => packet_int _ _ _),neg_add_eq_zero]
  apply integral_congr_ae
  filter_upwards with n
  have he (i : Fin 3) : packet (0,axes i) (0,axes i) p n.val =
      ⟪axes i,n.val⟫^2 * bump (offset p n.val) := by
    simp only [packet,weight,zero_sub]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul,coord_sq (unit n)]
  simp [packet,weight]

theorem nonneg (u p : Event) : 0 ≤ field p u u := by
  rw [field_eq,value]
  apply integral_nonneg
  intro n
  change 0 ≤ packet u u p n.val
  rw [packet,mul_left_comm]
  exact mul_nonneg bump.nonneg (mul_self_nonneg _)

theorem weight_bound (n : Sky) (u : Event) : |weight n.val u| ≤ |u.1| + ‖u.2‖ :=
  (abs_sub _ _).trans (add_le_add le_rfl ((abs_real_inner_le_norm _ _).trans_eq
    (by rw [unit,mul_one])))

theorem bounded (u w p : Event) :
    |field p u w| ≤ total * ((|u.1|+‖u.2‖) * (|w.1|+‖w.2‖)) := by
  rw [field_eq,value]
  apply abs_integral_le_integral_abs.trans
  rw [← smul_eq_mul,show total = μ.real univ from rfl,← integral_const]
  apply integral_mono (packet_int u w p).abs (integrable_const _)
  intro n
  change |packet u w p n.val| ≤ (|u.1|+‖u.2‖) * (|w.1|+‖w.2‖)
  rw [packet,abs_mul,abs_mul,abs_of_nonneg bump.nonneg]
  exact mul_le_mul (weight_bound n u) ((mul_le_of_le_one_left (abs_nonneg _) bump.le_one).trans
    (weight_bound n w)) (mul_nonneg bump.nonneg (abs_nonneg _)) (by positivity)

variable {p U : Event} {t : ℝ} {v : Space}

private lemma radius (n : Sky) (p : Event) (h : bump (offset p n.val) ≠ 0) :
    abs (‖p.2‖ - |p.1-1|) < 1/4 := by
  have hh := abs_norm_sub_norm_le p.2 ((p.1-1) • n.val)
  rw [norm_smul,unit,mul_one,Real.norm_eq_abs] at hh
  exact hh.trans_lt (bump_small h)

theorem support (p : Event) (hp : p ∉ shell) (u w : Event) : field p u w = 0 := by
  have hz (n : Sky) : bump (offset p n.val) = 0 := by
    by_contra hn
    obtain ⟨hl,hu⟩ := abs_lt.mp (radius n p hn)
    apply hp
    change abs (‖p.2‖-|p.1|) ≤ 3/2
    have hh := abs_sub (p.1-1) (-1)
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_one] at hh
    have hh' := abs_sub p.1 1
    rw [abs_one] at hh'
    rw [abs_le]
    constructor <;> linarith
  simp [field_eq,value,packet,hz]

private lemma nonzero (u w : Event) (p : Event) (hp : field p u w ≠ 0) :
    ∃ n : Sky, bump (offset p n.val) ≠ 0 := by
  by_contra! hz
  exact hp (by simp [field_eq,value,packet,hz])

theorem time_compact (p : Event) (ht : ‖U.2‖ < |U.1|) (u w : Event) :
    HasCompactSupport (fun t => field (ray p U t) u w) := by
  let R := (1/4 + |p.1-1| + ‖p.2‖) / (|U.1|-‖U.2‖)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
  intro t hh
  obtain ⟨n,hn⟩ := nonzero u w (ray p U t) hh
  have he := (abs_lt.mp (radius n _ hn)).1
  change -(1/4) < ‖p.2 + t • U.2‖ - |p.1+t*U.1-1| at he
  have ha := abs_sub (p.1+t*U.1-1) (p.1-1)
  rw [show p.1+t*U.1-1-(p.1-1) = t*U.1 by ring,abs_mul] at ha
  have hb := norm_add_le p.2 (t • U.2)
  rw [norm_smul,Real.norm_eq_abs] at hb
  apply abs_le.mp
  unfold R
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  linarith

theorem light_zero (hp : p ∈ patch) (hv : ‖U.2‖ = |U.1|) (t : ℝ)
    (ht : 1 ≤ |t| * |U.1|) (u w : Event) : field (ray p U t) u w = 0 := by
  by_contra hx
  obtain ⟨n,hn⟩ := nonzero u w _ hx
  have he := radius n _ hn
  change abs (‖p.2+t • U.2‖ - |p.1+t*U.1-1|) < 1/4 at he
  have ha := abs_norm_sub_norm_le (p.2+t • U.2) (t • U.2)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,hv] at ha
  have hb := abs_sub (p.1+t*U.1-1) p.1
  rw [show p.1+t*U.1-1-p.1 = t*U.1-1 by ring] at hb
  have hc := abs_add_le p.1 (t*U.1-1)
  rw [show p.1+(t*U.1-1)= p.1+t*U.1-1 by ring] at hc
  change |p.1|+‖p.2‖ < 1/2 at hp
  rw [← abs_mul] at ht ha
  rcases le_or_gt 0 (t*U.1) with hv₀|hv₀
  · rw [abs_of_nonneg hv₀] at ht ha
    rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hc
    linarith [(abs_lt.mp he).2,(abs_le.mp ha).1]
  rw [abs_of_neg hv₀] at ha
  rw [abs_of_neg (by linarith : t*U.1-1 < 0)] at hb
  linarith [(abs_lt.mp he).1,(abs_le.mp ha).2]

theorem light_compact (hp : p ∈ patch) (hU : U.1 ≠ 0) (hv : ‖U.2‖ = |U.1|) (u w : Event) :
    HasCompactSupport (fun t => field (ray p U t) u w) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1/|U.1|)) (b := 1/|U.1|))
  intro t hh
  apply abs_le.mp
  exact le_of_not_gt fun hn =>
    hh (light_zero hp hv t ((div_lt_iff₀ (abs_pos.mpr hU)).mp hn).le u w)

private lemma hits (p : Event) (ht : ‖U.2‖ < |U.1|) :
    ∃ t : ℝ, ‖(ray p U t).2‖ = |(ray p U t).1-1| := by
  let f := fun t : ℝ => ‖p.2+t • U.2‖ - |p.1+t*U.1-1|
  have hf : Continuous f := by unfold f; fun_prop
  let a := (1-p.1)/U.1
  have hU := (norm_nonneg _).trans_lt ht
  have ha : 0 ≤ f a := by
    have he : p.1+a*U.1-1 = 0 := by
      unfold a
      rw [div_mul_cancel₀ _ (abs_pos.mp hU)]
      ring
    unfold f
    rw [he,abs_zero,sub_zero]
    exact norm_nonneg _
  obtain ⟨b,hb,hb'⟩ := exists_gt (max |a| ((‖p.2‖+|p.1-1|)/(|U.1|-‖U.2‖))) |>.imp
    fun b h => max_lt_iff.mp h
  have hb₀ : 0 < b := (abs_nonneg _).trans_lt hb
  have hb₁ : f b ≤ 0 := by
    have h₁ := abs_sub (p.1+b*U.1-1) (p.1-1)
    rw [show p.1+b*U.1-1-(p.1-1) = b*U.1 by ring,abs_mul,abs_of_pos hb₀] at h₁
    have h₂ := norm_add_le p.2 (b • U.2)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb₀] at h₂
    unfold f
    linarith [(div_lt_iff₀ (sub_pos.mpr ht)).mp hb']
  obtain ⟨t,_,he⟩ := intermediate_value_Icc'
    ((le_abs_self a).trans hb.le) hf.continuousOn ⟨hb₁,ha⟩
  exact ⟨t,sub_eq_zero.mp he⟩

private lemma direction {q : Event} (he : ‖q.2‖ = |q.1-1|) :
    ∃ n : Sky, offset q n.val = 0 := by
  by_cases hx : q.1 - 1 = 0
  · have hh : q.2 = 0 := norm_eq_zero.mp (he.trans (by rw [hx,abs_zero]))
    have h₁ : axes 0 ∈ Metric.sphere (0:Space) 1 := by
      rw [Metric.mem_sphere,dist_zero_right]
      exact axes.orthonormal.norm_eq_one _
    exact ⟨⟨axes 0,h₁⟩,by simp [offset,hx,hh]⟩
  have h₁ : (q.1-1)⁻¹ • q.2 ∈ Metric.sphere (0:Space) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,he,
      inv_mul_cancel₀ (abs_ne_zero.mpr hx)]
  refine ⟨⟨_,h₁⟩,?_⟩
  unfold offset
  exact sub_eq_zero.mpr (smul_inv_smul₀ hx q.2).symm

lemma along_cont (p U u w : Event) : Continuous (fun t => field (ray p U t) u w) :=
  (smooth u w).continuous.comp (show Continuous (ray p U) by unfold ray; fun_prop)

lemma time_int (p : Event) (ht : ‖U.2‖ < |U.1|) (u w : Event) :
    Integrable (fun t => field (ray p U t) u w) :=
  (along_cont p U u w).integrable_of_hasCompactSupport (time_compact p ht u w)

lemma light_int (hp : p ∈ patch) (hU : U.1 ≠ 0) (hv : ‖U.2‖ = |U.1|) (u w : Event) :
    Integrable (fun t => field (ray p U t) u w) :=
  (along_cont p U u w).integrable_of_hasCompactSupport (light_compact hp hU hv u w)

private theorem positive_hit (hi : Integrable (fun t => field (ray p U t) U U))
    (n : Sky) (he : offset (ray p U t) n.val = 0) (hw : weight n.val U ≠ 0) :
    0 < ∫ s, field (ray p U s) U U := by
  refine integral_pos_of_integrable_nonneg_ne_zero (along_cont p U U U) hi
    (fun s => nonneg _ _) (x := t) (ne_of_gt ?_)
  rw [field_eq,value]
  refine integral_pos_of_integrable_nonneg_ne_zero (packet_cont _ _ _) (packet_int _ _ _)
    ?_ (x := n) ?_
  · intro m
    change 0 ≤ packet U U (ray p U t) m.val
    rw [packet,mul_left_comm]
    exact mul_nonneg bump.nonneg (mul_self_nonneg _)
  · rw [packet,he,bump_zero,one_mul]
    exact mul_ne_zero hw hw

theorem strict (p : Event) (ht : ‖U.2‖ < |U.1|) :
    0 < ∫ t, field (ray p U t) U U := by
  obtain ⟨t,h⟩ := hits p ht
  obtain ⟨n,he⟩ := direction h
  apply positive_hit (time_int p ht U U) n he
  intro hw
  have hh := abs_real_inner_le_norm U.2 n.val
  rw [unit,mul_one,← sub_eq_zero.mp hw] at hh
  exact ht.not_ge hh

def mean (p : Event) (v : Space) :=
  ∫ t, field (ray p (1,v) t) (1,v) (1,v)

private lemma hits_light (hp : p ∈ patch) (hv : ‖v‖ = 1) :
    ∃ (t : ℝ) (n : Sky), offset (ray p (1,v) t) n.val = 0 := by
  let f := fun t : ℝ => ‖p.2+t • v‖ - |p.1+t-1|
  have hf : Continuous f := by unfold f; fun_prop
  have ha : f (-p.1) ≤ 0 := by
    have hh := norm_add_le p.2 ((-p.1) • v)
    rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_neg] at hh
    unfold f
    rw [add_neg_cancel,zero_sub,abs_neg,abs_one]
    change |p.1|+‖p.2‖ < 1/2 at hp
    linarith
  have hb : 0 ≤ f (1-p.1) := by
    unfold f
    rw [show p.1 + (1-p.1) - 1 = 0 by ring,abs_zero,sub_zero]
    exact norm_nonneg _
  obtain ⟨t,_,he⟩ := intermediate_value_Icc (show -p.1 ≤ 1-p.1 by linarith)
    hf.continuousOn ⟨ha,hb⟩
  have hx : ‖(ray p (1,v) t).2‖ = |(ray p (1,v) t).1-1| := by
    change ‖p.2 + t • v‖ = |p.1+t*1-1|
    rw [mul_one]
    exact sub_eq_zero.mp he
  exact ⟨t,direction hx⟩

private lemma mismatch (hp : p ∈ patch) (n : Sky) (hn : offset (ray p (1,v) t) n.val = 0) :
    weight n.val (1,v) ≠ 0 := by
  intro hw
  change (1:ℝ) - ⟪v,n.val⟫ = 0 at hw
  have hu : ⟪v,n.val⟫ = 1 := (sub_eq_zero.mp hw).symm
  have h₁ := congrArg (fun x : Space => ⟪x,n.val⟫) hn
  change ⟪p.2 + t • v - (p.1+t*1-1) • n.val,n.val⟫ = ⟪(0:Space),n.val⟫ at h₁
  rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    hu,real_inner_self_eq_norm_sq,unit,inner_zero_left] at h₁
  have h₂ := abs_real_inner_le_norm p.2 n.val
  rw [unit,mul_one] at h₂
  change |p.1|+‖p.2‖ < 1/2 at hp
  linarith [(abs_le.mp h₂).1,le_abs_self p.1]

theorem strict_light (hp : p ∈ patch) (hv : ‖v‖ = 1) : 0 < mean p v := by
  obtain ⟨t,n,hn⟩ := hits_light hp hv
  have hi := light_int (U:=(1,v)) hp one_ne_zero (hv.trans abs_one.symm) (1,v) (1,v)
  exact positive_hit (U:=(1,v)) (t:=t) hi n hn (mismatch hp n hn)

/-! The contraction with the measuring observer gains two powers of the
angular mismatch. This gives one integrable bound including the light cone. -/

def cap (t : ℝ) : ℝ := 8 * (1+t^2)⁻¹
def envelope (t : ℝ) : ℝ := total * cap t
def allowance : ℝ := 1 + ∫ t : ℝ, envelope t

lemma envelope_pos (t : ℝ) : 0 ≤ envelope t := mul_nonneg total_pos (by unfold cap; positivity)

lemma envelope_int : Integrable envelope :=
  (integrable_inv_one_add_sq.const_mul 8).const_mul total

lemma allowance_pos : 0 < allowance :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg envelope_pos)

private theorem packet_estimate (hp : p ∈ patch) (hv : ‖v‖ ≤ 1) (t : ℝ) (n : Sky) :
    ‖packet (1,v) (1,v) (ray p (1,v) t) n.val‖ ≤ cap t := by
  let z := offset (ray p (1,v) t) n.val
  let e := weight n.val (1,v)
  have he : |e| ≤ 2 := by
    have hh := weight_bound n (1,v)
    change |e| ≤ |(1:ℝ)|+‖v‖ at hh
    rw [abs_one] at hh
    linarith
  by_cases hb : bump z = 0
  · change ‖e*(bump z*e)‖ ≤ cap t
    rw [hb,zero_mul,mul_zero,norm_zero]
    unfold cap
    positivity
  have he' : |t*e| ≤ 2 := by
    have hc : t * e = ⟪offset p n.val - z,n.val⟫ := by
      change t * (1-⟪v,n.val⟫) =
        ⟪p.2 - (p.1-1) • n.val - (p.2 + t • v - (p.1+t*1-1) • n.val),n.val⟫
      simp only [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
      ring
    rw [hc]
    apply (abs_real_inner_le_norm _ _).trans
    rw [unit,mul_one]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) (bump_small hb).le).trans
    rw [norm_smul,unit,mul_one,Real.norm_eq_abs]
    have hh := abs_sub p.1 1
    rw [abs_one] at hh
    change |p.1|+‖p.2‖ < 1/2 at hp
    linarith
  have hl : e^2 ≤ 4 := by nlinarith [(abs_le.mp he).1,(abs_le.mp he).2]
  have hl' : (t*e)^2 ≤ 4 := by nlinarith [(abs_le.mp he').1,(abs_le.mp he').2]
  change ‖e*(bump z*e)‖ ≤ cap t
  rw [Real.norm_eq_abs,mul_left_comm,← sq,abs_of_nonneg (mul_nonneg bump.nonneg (sq_nonneg _))]
  apply (mul_le_of_le_one_left (sq_nonneg e) bump.le_one).trans
  rw [cap,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith

theorem point_estimate (hp : p ∈ patch) (hv : ‖v‖ ≤ 1) (t : ℝ) :
    ‖field (ray p (1,v) t) (1,v) (1,v)‖ ≤ envelope t := by
  rw [field_eq,value]
  apply (norm_integral_le_integral_norm _).trans
  rw [envelope,total,← smul_eq_mul,← integral_const]
  exact integral_mono (packet_int _ _ _).norm (integrable_const _) (packet_estimate hp hv t)

theorem mean_bound (hp : p ∈ patch) (hv : ‖v‖ ≤ 1) : mean p v ≤ allowance := by
  have hc := (along_cont p (1,v) (1,v) (1,v)).aestronglyMeasurable (μ:=volume)
  have hh := Eventually.of_forall (f := ae (volume : Measure ℝ)) (point_estimate hp hv)
  have hi := envelope_int.mono' hc hh
  exact (integral_mono hi envelope_int (fun t =>
    (le_abs_self _).trans (point_estimate hp hv t))).trans
      (le_add_of_nonneg_left one_pos.le)

set_option maxHeartbeats 600000 in
theorem mean_cont (hp : p ∈ patch) : ContinuousOn (mean p) (closedBall (0:Space) 1) := by
  have h₀ (u : Space) (hu : u ∈ closedBall (0:Space) 1) : ‖u‖ ≤ 1 := by
    simpa [Metric.mem_closedBall] using hu
  refine continuousOn_of_dominated
    (F := fun u t => field (ray p (1,u) t) (1,u) (1,u))
    (fun u _ => (along_cont _ _ _ _).aestronglyMeasurable)
    (fun u hu => Eventually.of_forall (point_estimate hp (h₀ u hu)))
    envelope_int (Eventually.of_forall fun t => ?_)
  refine continuousOn_of_dominated
    (F := fun u (n : Sky) => packet (1,u) (1,u) (ray p (1,u) t) n.val)
    (bound := fun _ => cap t) (μ:=μ) (fun u _ => (packet_int _ _ _).aestronglyMeasurable)
    (fun u hu => Eventually.of_forall (packet_estimate hp (h₀ u hu) t))
    (integrable_const _) (Eventually.of_forall fun n => ?_)
  apply Continuous.continuousOn
  have hc : Continuous (fun u : Space => bump (offset (ray p (1,u) t) n.val)) := by
    apply bump.continuous.comp
    unfold offset ray
    fun_prop
  unfold packet weight
  fun_prop

theorem normalize (p : Event) (hU : U.1 ≠ 0) : (∫ t, field (ray p U t) U U) =
    |U.1| * mean p (speed U) := by
  let k : Event := (1,speed U)
  have he : U.1 • k = U := by
    apply Prod.ext
    · change U.1 * 1 = U.1
      rw [mul_one]
    exact smul_inv_smul₀ hU _
  have hx (t : ℝ) : field (ray p U t) U U = |U.1|^2 * field (ray p k (U.1*t)) k k := by
    have hh : ray p k (U.1*t) = ray p U t := by
      rw [ray,mul_comm,mul_smul,he,ray]
    rw [hh]
    calc
      _ = field (ray p U t) (U.1 • k) (U.1 • k) := by rw [he]
      _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sq_abs]; ring
  simp_rw [hx]
  rw [integral_const_mul,Measure.integral_comp_mul_left
    (fun t => field (ray p k t) k k),abs_inv,smul_eq_mul,← mul_assoc,
    show |U.1|^2 * |U.1|⁻¹ = |U.1| by
      rw [sq,mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hU),mul_one]]
  rfl

theorem mean_pos (hp : p ∈ patch) (hv : ‖v‖ ≤ 1) : 0 < mean p v := by
  rcases hv.eq_or_lt with he|hl
  · exact strict_light hp he
  exact strict (U:=(1,v)) p (hl.trans_eq abs_one.symm)

theorem light_bound (hp : p ∈ patch) (hU : U.1 ≠ 0) (hv : ‖U.2‖ = |U.1|) :
    (∫ t, field (ray p U t) U U) ≤ |U.1| * allowance := by
  rw [normalize p hU]
  apply mul_le_mul_of_nonneg_left (mean_bound hp _) (abs_nonneg _)
  rw [speed_eq,hv,div_self (abs_ne_zero.mpr hU)]

#print axioms regular
#print axioms trace
#print axioms support
#print axioms time_compact
#print axioms light_zero
#print axioms strict
#print axioms mean_cont
#print axioms mean_pos
#print axioms normalize
#print axioms light_bound

end Gravity.Flash.Pulse.Dust
