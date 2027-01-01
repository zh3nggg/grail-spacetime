import Gpt.GravityAuditPulseOuter
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
Scalar null observations. At fixed event, vanishing on any nonempty
open patch of null directions determines a quadratic form up to the
metric. A polynomial reflection extends the null identity. Only its
direction argument is analytic. The physical field remains C¹.
-/

noncomputable section
namespace Gravity.Flash.Pulse.Angles
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone

variable {S : Field} {q : Event} {n v : Space}

private def reflect (n z : Space) := ⟪z,z⟫ • n - (2*⟪n,z⟫) • z
private def lift (n z : Space) : Event := (⟪z,z⟫,reflect n z)
private def direction (n z : Space) := ⟪z,z⟫⁻¹ • reflect n z

private lemma reflected (hn : ‖n‖ = 1) (z : Space) : ‖reflect n z‖ = ⟪z,z⟫ := by
  apply (sq_eq_sq₀ (norm_nonneg _) real_inner_self_nonneg).mp
  rw [reflect,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,hn,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,
    sq_abs,sq_abs,real_inner_self_eq_norm_sq]
  ring

private lemma reflected_hit (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) :
    lift n (n-v) = ⟪n-v,n-v⟫ • ((1,v):Event) := by
  have he : ⟪n-v,n-v⟫ = 2*⟪n,n-v⟫ := by
    rw [real_inner_self_eq_norm_sq,norm_sub_sq_real,inner_sub_right,
      real_inner_self_eq_norm_sq,hn,hv]
    ring
  apply Prod.ext
  · change ⟪n-v,n-v⟫ = ⟪n-v,n-v⟫ * 1
    rw [mul_one]
  change reflect n (n-v) = ⟪n-v,n-v⟫ • v
  rw [reflect,he,smul_sub,sub_sub_cancel]

private lemma exists_pole (hn : ‖n‖ = 1) : ∃ z : Space, z ≠ 0 ∧ ⟪n,z⟫ = 0 := by
  let _ : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
  have h₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have he := Submodule.finrank_orthogonal_span_singleton (𝕜:=ℝ) (n:=2) h₀
  let Z := (Submodule.span ℝ ({n} : Set Space))ᗮ
  have h₂ : 0 < Module.finrank ℝ Z := by rw [he]; norm_num
  have hnt : Nontrivial Z := Module.finrank_pos_iff.mp h₂
  obtain ⟨z,hz⟩ := exists_ne (0:Z)
  exact ⟨z.val,show z.val ≠ 0 from fun h => hz (Subtype.ext h),
    z.property n (Submodule.subset_span (mem_singleton n))⟩

private def linearize (S : Field) (q : Event) : Event →L[ℝ] Event →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (S q x).toContinuousLinearMap
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro z
      change S q (x+y) z = S q x z + S q y z
      rw [map_add,LinearMap.add_apply]
    map_smul' := by
      intro c x
      apply ContinuousLinearMap.ext
      intro z
      change S q (c • x) z = c • S q x z
      rw [map_smul,LinearMap.smul_apply]
  }

private lemma poly (S : Field) (q : Event) (n : Space) :
    AnalyticOnNhd ℝ (fun z => S q (lift n z) (lift n z)) univ := by
  intro z _
  have hx : AnalyticAt ℝ (fun w : Space => ⟪w,w⟫) z :=
    ((innerSL ℝ (E:=Space)).analyticAt_bilinear (z,z)).comp (f := fun w : Space => (w,w)) (analyticAt_id.prod analyticAt_id)
  have hy : AnalyticAt ℝ (fun w : Space => ⟪n,w⟫) z :=
    (innerSL ℝ n).analyticAt z
  have hl : AnalyticAt ℝ (lift n) z :=
    hx.prod ((hx.smul analyticAt_const).sub ((analyticAt_const.mul hy).smul analyticAt_id))
  exact ((linearize S q).analyticAt_bilinear (lift n z,lift n z)).comp (f:=fun w=> (lift n w,lift n w)) (hl.prod hl)

theorem propagate (S : Field) (q : Event) (hn : ‖n‖ = 1)
    (h : ∀ᶠ z : Space in 𝓝 n, ‖z‖ = 1 → S q (1,z) (1,z) = 0)
    (hv : ‖v‖ = 1) : S q (1,v) (1,v) = 0 := by
  obtain ⟨a,ha,ha'⟩ := exists_pole hn
  have hne : ⟪a,a⟫ ≠ 0 := inner_self_ne_zero.mpr ha
  have he : direction n a = n := by
    rw [direction,reflect,ha',mul_zero,zero_smul,sub_zero,inv_smul_smul₀ hne]
  have hc : ContinuousAt (direction n) a := by
    unfold direction reflect
    fun_prop (disch := assumption)
  rw [← he] at h
  have hg : (fun z => S q (lift n z) (lift n z)) =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [hc.eventually h,eventually_ne_nhds ha] with z hz hz'
    have hm : ⟪z,z⟫ ≠ 0 := inner_self_ne_zero.mpr hz'
    have hw : ‖direction n z‖ = 1 := by
      rw [direction,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg real_inner_self_nonneg,
        reflected hn,inv_mul_cancel₀ hm]
    have hl : lift n z = ⟪z,z⟫ • ((1,direction n z):Event) := by
      apply Prod.ext
      · change ⟪z,z⟫ = ⟪z,z⟫ * 1
        rw [mul_one]
      change _ = ⟪z,z⟫ • (⟪z,z⟫⁻¹ • reflect n z)
      rw [smul_inv_smul₀ hm]
      rfl
    simp only [hl,map_smul,LinearMap.smul_apply,hz hw,smul_zero]
  have hall := (poly S q n).eq_of_eventuallyEq analyticOnNhd_const hg
  by_cases hv' : n = v
  · subst v
    rw [he] at h
    exact h.self_of_nhds hn
  have hnz : ⟪n-v,n-v⟫ ≠ 0 := inner_self_ne_zero.mpr (sub_ne_zero.mpr hv')
  have hf := congrFun hall (n-v)
  simpa only [reflected_hit hn hv,map_smul,LinearMap.smul_apply,smul_eq_mul,
    mul_eq_zero,hnz,false_or] using hf

private lemma expansion (hs : ∀ X Y, S q X Y = S q Y X) (t : ℝ) (x : Space) :
    S q (t,x) (t,x) = t^2*S q (1,0) (1,0) + 2*t*S q (1,0) (0,x) + S q (0,x) (0,x) := by
  have he : ((t,x):Event) = t • ((1,0):Event) + (0,x) := by simp
  rw [he]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hs (0,x) (1,0)]
  ring

private lemma split (hs : ∀ X Y, S q X Y = S q Y X)
    (hu : ∀ u : Space, ‖u‖ = 1 → S q (1,u) (1,u) = 0) (x : Space) :
    S q (1,0) (0,x) = 0 ∧ S q (0,x) (0,x) = -(‖x‖^2*S q (1,0) (1,0)) := by
  by_cases hx : x = 0
  · simp [hx,show ((0,0):Event) = 0 from rfl]
  have hn := norm_ne_zero_iff.mpr hx
  have h₀ : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn]
  have h₁ := hu _ h₀
  have h₂ := hu (- (‖x‖⁻¹ • x)) (by rw [norm_neg,h₀])
  have he : ‖x‖ • ((1,‖x‖⁻¹ • x):Event) = ((‖x‖,x):Event) :=
    Prod.ext (show ‖x‖*1=‖x‖ by rw [mul_one]) (smul_inv_smul₀ hn x)
  have he' : (-‖x‖) • ((1,- (‖x‖⁻¹ • x)):Event) = ((-‖x‖,x):Event) := by
    apply Prod.ext
    · change -‖x‖*1= -‖x‖
      rw [mul_one]
    change (-‖x‖) • -(‖x‖⁻¹ • x) = x
    rw [neg_smul,smul_neg,neg_neg,smul_inv_smul₀ hn]
  have ha : S q (‖x‖,x) (‖x‖,x) = 0 := by
    simp only [← he,map_smul,LinearMap.smul_apply,h₁,smul_zero]
  have hb : S q (-‖x‖,x) (-‖x‖,x) = 0 := by
    simp only [← he',map_smul,LinearMap.smul_apply,h₂,smul_zero]
  rw [expansion hs] at ha hb
  constructor
  · apply mul_left_cancel₀ hn
    linarith only [ha,hb]
  linarith only [ha,hb]

theorem pure_metric (hs : ∀ X Y, S q X Y = S q Y X) (hn : ‖n‖ = 1)
    (h : ∀ᶠ z : Space in 𝓝 n, ‖z‖ = 1 → S q (1,z) (1,z) = 0) (X : Event) :
    S q X X = (X.1^2 - ‖X.2‖^2) * S q (1,0) (1,0) := by
  rcases X with ⟨t,x⟩
  have hh := split hs (fun _ hv => propagate S q hn h hv) x
  rw [expansion hs,hh.1,hh.2]
  dsimp only
  ring

theorem null_patch_zero (hs : ∀ X Y, S q X Y = S q Y X) (hn : ‖n‖ = 1)
    (h : ∀ᶠ z : Space in 𝓝 n, ‖z‖ = 1 → S q (1,z) (1,z) = 0)
    (ht : Trace S q = 0) (X Y : Event) : S q X Y = 0 := by
  have he (i : Fin 3) : S q (0,axes i) (0,axes i) = -S q (1,0) (1,0) := by
    rw [pure_metric hs hn h]
    simp
  rw [Trace] at ht
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have h₀ : S q (1,0) (1,0) = 0 := by norm_num at ht; linarith
  have hh (Z : Event) : S q Z Z = 0 := by rw [pure_metric hs hn h,h₀,mul_zero]
  have ha := hh (X+Y)
  simp only [map_add,LinearMap.add_apply,hh X,hh Y,hs Y X] at ha
  linarith


def pressure (S : Field) (q : Event) := S q (1,0) (1,0)
def form (X Y : Event) := X.1*Y.1 - ⟪X.2,Y.2⟫

def MetricPart (S : Field) (q : Event) :=
  ∀ X Y : Event, S q X Y = form X Y * pressure S q

lemma metric_of_angles (hs : ∀ X Y, S q X Y = S q Y X) (hn : ‖n‖ = 1)
    (h : ∀ᶠ z : Space in 𝓝 n, ‖z‖ = 1 → S q (1,z) (1,z) = 0) : MetricPart S q := by
  intro X Y
  have he := pure_metric hs hn h (X+Y)
  simp only [map_add,LinearMap.add_apply,hs Y X,Prod.fst_add,Prod.snd_add,
    norm_add_sq_real] at he
  unfold form pressure
  linarith only [he,pure_metric hs hn h X,pure_metric hs hn h Y]

lemma pressure_smooth (h : Regular S) : Differentiable ℝ (pressure S) :=
  (h.smooth (1,0) (1,0)).differentiable one_ne_zero

lemma pressure_grad (h : Regular S) (hx : ∀ᶠ z in 𝓝 q, MetricPart S z) :
    fderiv ℝ (pressure S) q = 0 := by
  let L := fderiv ℝ (pressure S) q
  have hd (X Y Z : Event) : fderiv ℝ (fun z => S z X Y) q Z = form X Y * L Z := by
    have hg : (fun z => S z X Y) =ᶠ[𝓝 q] (fun z => form X Y * pressure S z) :=
      hx.mono fun _ hz => hz X Y
    rw [hg.fderiv_eq,fderiv_const_mul (pressure_smooth h q)]
    rfl
  have hc (X : Event) := h.conserved X q
  simp_rw [hd] at hc
  have h₀ : L (1,0) = 0 := by
    simpa [form] using hc (1,0)
  have he (i j : Fin 3) : form (0,axes i) (0,axes j) = if i = j then -1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [form]
    rw [form,axes.orthonormal.inner_eq_zero hij]
    simp [hij]
  have hi (j : Fin 3) : L (0,axes j) = 0 := by
    have hh := hc (0,axes j)
    simp_rw [he] at hh
    simpa [form,ite_mul] using hh.symm
  have hz (i : Fin 4) : L (axis i) = 0 := by
    cases i using Fin.cases with
    | zero => rw [axis_time,h₀]
    | succ i => rw [axis_space,hi]
  apply ContinuousLinearMap.ext
  intro X
  let U : Pt := Fin.cases X.1 (WithLp.ofLp X.2)
  have hx' : ∑ i, U i • axis i = X := cart_sum U
  change L X = 0
  rw [← hx',map_sum]
  simp only [map_smul,hz,smul_zero,Finset.sum_const_zero]

lemma pressure_constant (h : Regular S) (hx : ∀ᶠ z in 𝓝 q, MetricPart S z) :
    ∀ᶠ z in 𝓝 q, pressure S z = pressure S q := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hx
  have hh : Set.EqOn (fderiv ℝ (pressure S)) 0 (Metric.ball q r) := by
    intro z hz
    exact pressure_grad h (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun _ hw => hb hw))
  filter_upwards [Metric.ball_mem_nhds q hr] with z hz
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball q r).isPreconnected
    (pressure_smooth h).differentiableOn hh hz (Metric.mem_ball_self hr)

end Gravity.Flash.Pulse.Angles

namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone
open Angles

/-- Only observer energy and the same-direction scalar along each light
ray are tested. No trace assumption or null component support. -/
structure ScalarShell (S : Field) : Prop where
  regular : Regular S
  shell_support : ∀ p ∉ shell, ∀ x y, S p x y = 0
  observers : ∀ p ∈ patch, AWEC (coords S p) 0
  null : ∀ p ∈ patch, ∀ v : Vel, a2 v = 1 →
    HasCompactSupport (fun t => W (coords S p) 0 (t,v)) ∧
    response (coords S p) 0 v < 0

def Dark (S : Field) (o : Event) (n : Vel) (r N : ℝ) :=
  ∀ p : Event, dist p o < r → ∀ v, a2 v = 1 → dist v n < r →
    ∀ t : ℝ, N ≤ |t| → W (coords S p) 0 (t,v) = 0

variable {S : Field} {o p q : Event} {n v : Vel} {N r t : ℝ} {O : Set Event}

lemma ShellModel.scalar (h : ShellModel S) : ScalarShell S := by
  refine ⟨h.regular,h.shell_support,fun p _ => energy_transfer (h.energy p),?_⟩
  intro p hp v hv
  obtain ⟨hi,hl⟩ := h.light p hp (1,spatialVec v) one_ne_zero (by
    change ‖spatialVec v‖ = |(1:ℝ)|
    rw [norm_spatial,hv,Real.sqrt_one,abs_one])
  unfold response
  simp_rw [read_line]
  exact ⟨(hi _ _).1,hl.trans_lt (by norm_num)⟩

lemma Observed.scalar (h : Observed S) : ScalarShell S := by
  refine ⟨h.regular,h.shell_support,fun p _ => energy_transfer (h.energy p),?_⟩
  intro p hp v hv
  obtain ⟨hi,hl⟩ := h.light p hp (1,spatialVec v) one_ne_zero (by
    change ‖spatialVec v‖ = |(1:ℝ)|
    rw [norm_spatial,hv,Real.sqrt_one,abs_one])
  unfold response
  simp_rw [read_line]
  exact ⟨(hi _ _).1,hl.trans_lt (by norm_num)⟩

private def nullCutoff (S : Field) (k : ℕ) : Set (Event × ↥sky) :=
  {z | z.1 ∉ patch} ∪ ⋂ t : ℝ, ⋂ (_ : (k : ℝ) ≤ |t|), {z |
    W (coords S z.1) 0 (t,z.2.val) = 0}

private lemma nullCutoff_closed (h : ScalarShell S) (k : ℕ) :
    IsClosed (nullCutoff S k) := by
  apply IsClosed.union (patch_open.preimage continuous_fst).isClosed_compl
  refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  apply isClosed_eq _ continuous_const
  have h₁ (i j : Fin 4) : Continuous (fun z : Event × ↥sky =>
      F (coords S z.1) 0 i j (t,z.2.val)) := by
    apply (h.regular.smooth (axis i) (axis j)).continuous.comp
    exact continuous_fst.add (cart.continuous.comp ((ray_smooth 0).continuous.comp
      (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd))))
  have h₂ (i : Fin 4) : Continuous (fun z : Event × ↥sky => driver z.2.val i) :=
    ((continuous_apply i).comp driver_smooth.continuous).comp
      (continuous_subtypeVal.comp continuous_snd)
  unfold W reading
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((h₂ i).mul (h₁ i j)).mul (h₂ j)

private lemma nullCutoff_cover (h : ScalarShell S) : ⋃ k, nullCutoff S k = univ := by
  apply eq_univ_of_forall
  rintro ⟨p,v⟩
  apply mem_iUnion.mpr
  by_cases hp : p ∈ patch
  · have hc : IsCompact (tsupport (fun t => W (coords S p) 0 (t,v.val))) :=
      (h.null p hp v.val v.property).1
    obtain ⟨C,hb⟩ := hc.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
    obtain ⟨k,hk⟩ := exists_nat_gt C
    refine ⟨k,Or.inr ?_⟩
    simp only [mem_iInter,mem_ofPred_eq]
    intro t ht
    by_contra ht'
    have hh := hb t (subset_closure (show t ∈ Function.support
      (fun t => W (coords S p) 0 (t,v.val)) from ht'))
    rw [id,Real.norm_eq_abs] at hh
    exact hk.not_ge (ht.trans hh)
  exact ⟨0,Or.inl hp⟩


theorem ScalarShell.tube (h : ScalarShell S) (hO : IsOpen O) (ho : O.Nonempty)
    (hu : O ⊆ patch) :
    ∃ Q : Set Event, IsOpen Q ∧ Q.Nonempty ∧ Q ⊆ O ∧
      ∃ (n : Vel) (ρ N : ℝ), a2 n = 1 ∧ 0 < ρ ∧ 1 ≤ N ∧
        ∀ p ∈ Q, Dark S p n ρ N := by
  let : CompactSpace sky := isCompact_iff_compactSpace.mp sky_compact
  have hd := dense_iUnion_interior_of_closed (nullCutoff_closed h) (nullCutoff_cover h)
  have hn : ![1,0,0] ∈ sky := by
    change a2 ![1,0,0] = 1
    norm_num [a2,Fin.sum_univ_succ]
  obtain ⟨p,hp⟩ := ho
  have ht : (O ×ˢ (univ : Set ↥sky)).Nonempty :=
    ⟨(p,⟨_,hn⟩),hp,mem_univ _⟩
  obtain ⟨⟨q,v⟩,hq,hv⟩ := hd.inter_open_nonempty (O ×ˢ (univ : Set ↥sky))
    (hO.prod isOpen_univ) ht
  obtain ⟨k,hk⟩ := mem_iUnion.mp hv
  have hop : IsOpen ((O ×ˢ (univ : Set ↥sky)) ∩ interior (nullCutoff S k)) :=
    (hO.prod isOpen_univ).inter isOpen_interior
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hop
    (q,v) ⟨hq,hk⟩
  let Q := Metric.ball q (r/2)
  have hi {p : Event} (hp : dist p q < r) {w : ↥sky} (hw : dist w v < r) :
      p ∈ O ∧ (p,w) ∈ nullCutoff S k := by
    have hh : (p,w) ∈ Metric.ball (q,v) r := by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hp,hw⟩
    exact ⟨(hb hh).1.1,interior_subset (hb hh).2⟩
  have hQ : Q ⊆ O := by
    intro p hp
    exact (hi ((Metric.mem_ball.mp hp).trans (half_lt_self hr)) (w:=v)
      (by simpa using hr)).1
  refine ⟨Q,Metric.isOpen_ball,⟨q,Metric.mem_ball_self (half_pos hr)⟩,hQ,
    v.val,r/2,max (k:ℝ) 1,v.property,half_pos hr,le_max_right _ _,?_⟩
  intro o ho p hp w hw hw' t ht
  have hpq : dist p q < r := by
    have h₀ := Metric.mem_ball.mp ho
    linarith [dist_triangle p o q]
  obtain ⟨h₁,h₂⟩ := hi hpq (w:=⟨w,hw⟩) (hw'.trans (half_lt_self hr))
  have hs := h₂.resolve_left (fun hm => hm (hu h₁))
  simp only [mem_iInter,mem_ofPred_eq] at hs
  exact hs t ((le_max_left _ _).trans ht)

theorem ScalarShell.core (h : ScalarShell S) (ho : o ∈ patch) : Core S o 2 := by
  intro p hp u w
  apply h.shell_support
  intro hx
  change |o.1| + ‖o.2‖ < 1/2 at ho
  change abs (‖o.2+p.2‖ - |o.1+p.1|) ≤ 3/2 at hx
  have ht := abs_sub (o.1+p.1) o.1
  rw [add_sub_cancel_left] at ht
  linarith [(abs_le.mp hx).1,norm_add_le o.2 p.2]



set_option maxHeartbeats 600000 in
lemma Dark.metric_near (hy : Dark S o n r N) (hs : Regular S) (hp : dist p o < r)
    (hv : a2 v = 1) (hd : dist v n < r) (ht : N ≤ |t|) :
    ∀ᶠ z in 𝓝 (Gravity.Flash.ray p (1,spatialVec v) t), MetricPart S z := by
  have hp' : ∀ᶠ z in 𝓝 (Gravity.Flash.ray p (1,spatialVec v) t),
      dist (z - t • ((1,spatialVec v) : Event)) o < r := by
    have hc : Continuous (fun z : Event => z - t • ((1,spatialVec v) : Event)) :=
      continuous_id.sub continuous_const
    have h' : dist (Gravity.Flash.ray p (1,spatialVec v) t - t • ((1,spatialVec v) : Event)) o < r :=
      by simpa [Gravity.Flash.ray] using hp
    have hc' : Continuous (fun z : Event => dist (z - t • ((1,spatialVec v) : Event)) o) :=
      hc.dist continuous_const
    exact (hc'.tendsto _).eventually (gt_mem_nhds h')
  filter_upwards [hp'] with z hz
  have hn : ‖spatialVec v‖ = 1 := by rw [norm_spatial,hv,Real.sqrt_one]
  refine metric_of_angles (hs.symmetric z) hn ?_
  have h₁ : ∀ᶠ w : Space in 𝓝 (spatialVec v), dist (WithLp.ofLp w) n < r := by
    have hc : Continuous (fun w : Space => dist (WithLp.ofLp w) n) :=
      (PiLp.continuous_ofLp ..).dist continuous_const
    exact (hc.tendsto (spatialVec v)).eventually (gt_mem_nhds hd)
  have h₂ : ∀ᶠ w : Space in 𝓝 (spatialVec v), dist (z - t • ((1,w) : Event)) o < r := by
    have hc : Continuous (fun w : Space => dist (z - t • ((1,w) : Event)) o) := by fun_prop
    exact (hc.tendsto (spatialVec v)).eventually (gt_mem_nhds hz)
  filter_upwards [h₁,h₂] with w hw hpw
  intro hw'
  have hu : a2 (WithLp.ofLp w) = 1 := by
    have hc : ‖w‖ = Real.sqrt (a2 (WithLp.ofLp w)) := norm_spatial _
    rw [← Real.sq_sqrt (a2_pos (WithLp.ofLp w)),← hc,hw',one_pow]
  have hh := hy _ hpw _ hu hw t ht
  rw [read_line] at hh
  change S (z - t • ((1,w) : Event) + t • ((1,w) : Event)) (1,w) (1,w) = 0 at hh
  rwa [sub_add_cancel] at hh

lemma Dark.on_tail (hy : Dark S o n r N) (hs : Regular S) (hp : dist p o < r)
    (hv : a2 v = 1) (hd : dist v n < r) (ht : N < |t|) :
    pressure S (Gravity.Flash.ray p (1,spatialVec v) t) =
       pressure S (Gravity.Flash.ray p (1,spatialVec v)
         (if 0 < t then N+1 else -(N+1))) := by
  let f := Gravity.Flash.ray p (1,spatialVec v)
  have hf : Differentiable ℝ f := by unfold f Gravity.Flash.ray; fun_prop
  have hc : Differentiable ℝ (pressure S ∘ f) := (pressure_smooth hs).comp hf
  have hz (s : ℝ) (h : N ≤ |s|) : fderiv ℝ (pressure S ∘ f) s = 0 := by
    rw [fderiv_comp s (pressure_smooth hs _) (hf s)]
    have he : fderiv ℝ (pressure S) (f s) = 0 :=
      pressure_grad hs (hy.metric_near hs hp hv hd h)
    rw [he,ContinuousLinearMap.zero_comp]
  split_ifs with h
  · rw [abs_of_pos h] at ht
    exact isOpen_Ioi.is_const_of_fderiv_eq_zero (convex_Ioi N).isPreconnected
      hc.differentiableOn (fun s hs' => hz s ((le_of_lt hs').trans (le_abs_self _)))
      ht (by simp)
  · rw [abs_of_nonpos (not_lt.mp h)] at ht
    refine isOpen_Iio.is_const_of_fderiv_eq_zero (convex_Iio (-N)).isPreconnected
      hc.differentiableOn (fun s hs' => hz s ?_) ?_ ?_
    · change s < -N at hs'
      linarith [neg_le_abs s]
    all_goals simp only [mem_Iio]; linarith

private lemma Dark.local_level (hy : Dark S o n r N) (hs : Regular S) (hr : 0 < r)
    (hn : a2 n = 1) (ht : N ≤ |t|) :
    ∃ R : ℝ, 0 < R ∧ ∀ (p : Event) (v : Vel), dist p o < R → dist v n < R →
    pressure S (Gravity.Flash.ray p (1,spatialVec v) t) =
       pressure S (Gravity.Flash.ray o (1,spatialVec n) t) := by
  let f (z : Event × Vel) := Gravity.Flash.ray z.1 (1,spatialVec z.2) t
  have hf : Continuous f := by unfold f Gravity.Flash.ray spatialVec; fun_prop
  have h := pressure_constant hs (hy.metric_near hs (show dist o o < r by simpa using hr)
    hn (by simpa using hr) ht)
  obtain ⟨R,hR,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hf.tendsto (o,n)).eventually h)
  refine ⟨R,hR,fun p v hp hv => hb (y:=(p,v)) ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hp,hv⟩

private lemma Dark.levels (hy : Dark S o n r N) (hs : Regular S) (hr : 0 < r)
    (hn : a2 n = 1) :
    ∃ R a b : ℝ, 0 < R ∧ ∀ (p : Event) (v : Vel) (t : ℝ), dist p o < R →
      a2 v = 1 → dist v n < R → N < |t| → ∀ X Y : Event,
      S (Gravity.Flash.ray p (1,spatialVec v) t) X Y =
        form X Y * (if 0 < t then a else b) := by
  let c (s : ℝ) := pressure S (Gravity.Flash.ray o (1,spatialVec n) s)
  have he : N ≤ |N+1| := by linarith [le_abs_self (N+1)]
  obtain ⟨r₁,h₁,H₁⟩ := hy.local_level hs hr hn he
  obtain ⟨r₂,h₂,H₂⟩ := hy.local_level hs hr hn (t:=-(N+1)) (by rwa [abs_neg])
  refine ⟨min r (min r₁ r₂),c (N+1),c (-(N+1)),lt_min hr (lt_min h₁ h₂),?_⟩
  intro p v t hp hv hd ht X Y
  rw [lt_min_iff,lt_min_iff] at hp hd
  rw [(hy.metric_near hs hp.1 hv hd.1 ht.le).self_of_nhds X Y,
    hy.on_tail hs hp.1 hv hd.1 ht]
  split_ifs
  · rw [H₁ p v hp.2.1 hd.2.1]
  · rw [H₂ p v hp.2.2 hd.2.2]

private lemma pressure_ray (S : Field) (o : Event) (t : ℝ) (v : Vel) (i j : Fin 4) :
    F (coords S o) 0 i j (t,v) =
      S (Gravity.Flash.ray o (1,spatialVec v) t) (axis i) (axis j) := by
  have he : Gravity.QEI.Flux.ray (0:Pt) (t,v) = t • driver v := by
    funext i
    simp [Gravity.QEI.Flux.ray,affine]
  rw [F,coords,he,map_smul,cart_driver]
  rfl

private lemma radial_shift (hv : a2 v < 1) (hg : gap v < 1) :
    ∃ w, a2 w = 1 ∧ dist v w ≤ gap v ∧
      ‖spatialVec v - spatialVec w‖ ≤ gap v := by
  let c := Real.sqrt (a2 v)
  have hc : 0 < c := Real.sqrt_pos.mpr (by unfold gap at hg; linarith)
  have hs : c^2 = a2 v := Real.sq_sqrt (a2_pos v)
  have hc' : c < 1 := by nlinarith
  let w := c⁻¹ • v
  have hw : a2 w = 1 := by
    unfold w
    rw [a2_smul,inv_pow,hs,inv_mul_cancel₀ (by nlinarith)]
  have he : v - w = (c-1) • w := by
    rw [sub_smul,one_smul,show c • w = v from smul_inv_smul₀ hc.ne' _]
  have hb : |c-1| ≤ gap v := by
    rw [abs_of_neg (sub_neg.mpr hc')]
    unfold gap
    nlinarith
  refine ⟨w,hw,?_,?_⟩
  · rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs]
    have hn : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
      rw [Real.norm_eq_abs]
      exact coord_le hw.le i)
    exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans hb
  rw [show spatialVec v - spatialVec w = spatialVec (v-w) from rfl,he,
    norm_spatial,a2_smul,hw,mul_one,Real.sqrt_sq_eq_abs]
  exact hb


theorem Dark.tube_levels (hy : Dark S o n r N) (hs : Regular S) (hr : 0 < r)
    (hn : a2 n = 1) (hN : 1 ≤ N) :
    ∃ ρ a b : ℝ, 0 < ρ ∧ ∀ (t : ℝ) (v : Vel), N < |t| → a2 v < 1 → dist v n < ρ →
      |t| * gap v < ρ → ∀ i j, F (coords S o) 0 i j (t,v) =
        form (axis i) (axis j) * (if 0 < t then a else b) := by
  obtain ⟨R,a,b,hR,hL⟩ := hy.levels hs hr hn
  refine ⟨min (R/2) (1/2),a,b,lt_min (half_pos hR) (by norm_num),?_⟩
  intro t v ht hv hd hg i j
  have ha : 1 < |t| := hN.trans_lt ht
  have hb : gap v ≤ |t| * gap v := le_mul_of_one_le_left (sub_pos.mpr hv).le ha.le
  obtain ⟨w,hw,hw₁,hw₂⟩ := radial_shift hv
    (hb.trans_lt ((hg.trans_le (min_le_right _ _)).trans (by norm_num)))
  have hn : dist w n < R := by
    rw [dist_comm] at hw₁
    linarith only [dist_triangle w v n,hw₁,hb,
      hg.trans_le (min_le_left _ _),hd.trans_le (min_le_left _ _)]
  let d : Event := (0, t • (spatialVec v - spatialVec w))
  have hp : dist (o+d) o < R := by
    rw [dist_eq_norm,add_sub_cancel_left,Prod.norm_def]
    change max ‖(0:ℝ)‖ ‖t • (spatialVec v - spatialVec w)‖ < R
    rw [norm_zero,norm_smul,Real.norm_eq_abs]
    exact max_lt hR (((mul_le_mul_of_nonneg_left hw₂ (abs_nonneg _)).trans_lt
      (hg.trans_le (min_le_left _ _))).trans (half_lt_self hR))
  rw [pressure_ray,show Gravity.Flash.ray o (1,spatialVec v) t =
      Gravity.Flash.ray (o+d) (1,spatialVec w) t by
    simp only [Gravity.Flash.ray,d,add_assoc]
    congr 1
    apply Prod.ext
    · simp
    · simp [smul_sub]]
  exact hL _ w t hp hw hn ht _ _

end Gravity.Flash.Pulse

namespace Gravity.QEI.Flux.Virial
open Gravity.QEI.Cone

/-- A nonzero constant time column in a thin strip, on only one time end. -/
def ColumnStrip (S : Tensor) (o : Pt) (n : Vel) (r N σ c : ℝ) :=
  ∀ (t : ℝ) (v : Vel), N < |t| → 0 < σ*t → a2 v < 1 → dist v n < r →
    |t| * gap v < r → F S o 0 0 (t,v) = c ∧
      ∀ i : Fin 3, F S o i.succ 0 (t,v) = 0

end Gravity.QEI.Flux.Virial

namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology Metric
open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone
open Angles
variable {S : Field} {o : Event} {n : Vel} {N r : ℝ}

theorem Dark.alternative (hy : Dark S o n r N) (hs : Regular S) (hr : 0 < r)
    (hn : a2 n = 1) (hN : 1 ≤ N) :
    ∃ ρ : ℝ, 0 < ρ ∧ (Clear (coords S o) 0 n ρ N ∨
      ∃ σ c, |σ| = 1 ∧ c ≠ 0 ∧ ColumnStrip (coords S o) 0 n ρ N σ c) := by
  obtain ⟨ρ,a,b,hρ,h⟩ := hy.tube_levels hs hr hn hN
  refine ⟨ρ,hρ,?_⟩
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · left
      intro t v ht hv hd hg i j
      simp only [h t v ht hv hd hg i j,ha,hb,ite_self,mul_zero]
    right
    refine ⟨-1,b,by norm_num,hb,?_⟩
    intro t v ht hu hv hd hg
    have hu' : ¬ 0 < t := by linarith
    simp [h t v ht hv hd hg,form,hu']
  right
  refine ⟨1,a,by norm_num,ha,?_⟩
  intro t v ht hu hv hd hg
  rw [one_mul] at hu
  simp [h t v ht hv hd hg,form,hu]

lemma Dark.hard (hy : Dark S o n r N) (hr : 0 < r) (hn : a2 n = 1) (hN : 1 ≤ N)
    (h : ScalarShell S) (ho : o ∈ patch) :
    Gravity.QEI.Flux.hard (coords S o) 0 (N+1) n < 0 := by
  have he (s : ℝ) (hs : s ∉ Ioc (-(N+1)) (N+1)) : W (coords S o) 0 (s,n) = 0 := by
    refine hy o (by simpa using hr) n hn (by simpa using hr) s ?_
    exact (show N ≤ N+1 by simp).trans (le_of_not_gt fun hu =>
      hs ⟨(abs_lt.mp hu).1,(abs_lt.mp hu).2.le⟩)
  rw [Gravity.QEI.Flux.hard,Gravity.QEI.Flux.primitive,intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero he]
  exact (h.null o ho n hn).2

#print axioms Angles.metric_of_angles
#print axioms Angles.pressure_grad
#print axioms ScalarShell.tube
#print axioms Dark.tube_levels
#print axioms Dark.alternative

end Gravity.Flash.Pulse
