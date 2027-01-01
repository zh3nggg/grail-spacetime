import Gpt.GravityAuditPulseFive

/-!
Preserving the strict global timelike tests under local perturbations.
The positive background has an open cap of beam directions at every event
of a fixed exterior ball. Compactness gives a simultaneous amplitude
over all admissible pairs of unit probes.
-/
noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial

namespace Dust.Cap

/- The original V3 integral argument used private lemmas about linear
functionals on open solid angles. Here we give the pointwise argument,
including the preliminary nonvanishing step needed independently. -/

private lemma quadratic_global {x : Event} {n : Space}
    (hn : ∀ᶠ z : Space in 𝓝 n, x.1^2 * ‖z‖^2 = ⟪x.2,z⟫^2) (z : Space) :
    x.1^2 * ‖z‖^2 = ⟪x.2,z⟫^2 := by
  have hp : Tendsto (fun t : ℝ => n + t • z) (𝓝[>] 0) (𝓝 n) := by
    have hc : Continuous (fun t : ℝ => n + t • z) := by fun_prop
    simpa only [zero_smul,add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hm : Tendsto (fun t : ℝ => n - t • z) (𝓝[>] 0) (𝓝 n) := by
    have hc : Continuous (fun t : ℝ => n - t • z) := by fun_prop
    simpa only [zero_smul,sub_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,h₁,h₂,ht⟩ :=
    ((hp.eventually hn).and ((hm.eventually hn).and self_mem_nhdsWithin)).exists
  have ht' : 0 < t := ht
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_right,inner_sub_right,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h₁ h₂
  apply mul_left_cancel₀ (show (2:ℝ)*t^2 ≠ 0 by positivity)
  linear_combination h₁ + h₂ - 2*hn.self_of_nhds

private lemma quadratic_zero {x : Event}
    (hh : ∀ z : Space, x.1^2 * ‖z‖^2 = ⟪x.2,z⟫^2) : x = 0 := by
  have h₀ := hh (axes 0)
  have h₁ := hh (axes 1)
  have h₂ := hh (axes 0 + axes 1)
  rw [axes.orthonormal.norm_eq_one,one_pow,mul_one] at h₀ h₁
  rw [norm_add_sq_real,axes.orthonormal.norm_eq_one,axes.orthonormal.norm_eq_one,
    axes.orthonormal.inner_eq_zero (show (0:Fin 3) ≠ 1 by decide),inner_add_right] at h₂
  have he : ⟪x.2,axes 0⟫ * ⟪x.2,axes 1⟫ = 0 := by nlinarith only [h₀,h₁,h₂]
  have hx : x.1 = 0 := by
    rcases mul_eq_zero.mp he with hz|hz
    · rw [hz] at h₀
      nlinarith
    · rw [hz] at h₁
      nlinarith
  have hh' := hh x.2
  rw [hx,real_inner_self_eq_norm_sq] at hh'
  have hy : ‖x.2‖^2 = 0 := by nlinarith
  exact Prod.ext hx (norm_eq_zero.mp (sq_eq_zero_iff.mp hy))

private lemma off_equator {x : Event} (hx : x ≠ 0) {U : Set Space} (hu : IsOpen U)
    (n : Sky) (hn : n.val ∈ U) :
    ∃ m : Sky, m.val ∈ U ∧ weight m.val x ≠ 0 := by
  by_contra! h
  apply hx
  apply quadratic_zero
  have he : n.val ≠ 0 := norm_ne_zero_iff.mp ((unit n).trans_ne one_ne_zero)
  let f := fun z : Space => ‖z‖⁻¹ • z
  have hc : ContinuousAt f n.val := (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr he)).smul
    continuousAt_id
  have hu' : U ∈ 𝓝 (f n.val) := by
    rw [show f n.val = n.val by simp [f]]
    exact hu.mem_nhds hn
  refine quadratic_global (n:=n.val) ?_
  filter_upwards [hc.preimage_mem_nhds hu',eventually_ne_nhds he] with z hz hz'
  have hne := norm_ne_zero_iff.mpr hz'
  have hs : f z ∈ Metric.sphere (0:Space) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp only [f,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hne]
  have hw : x.1 - ⟪x.2,‖z‖⁻¹ • z⟫ = 0 := h ⟨_,hs⟩ hz
  rw [real_inner_smul_right] at hw
  rw [← mul_pow,sub_eq_zero.mp hw,mul_comm _ ‖z‖,← mul_assoc,mul_inv_cancel₀ hne,one_mul]

private lemma nonzero_packet {x y : Event} (hx : x ≠ 0) (hy : y ≠ 0)
    (q : Event) (n : Sky) (hn : bump (offset q n.val) ≠ 0) :
    ∃ m : Sky, packet x y q m.val ≠ 0 := by
  let U := {z : Space | bump (offset q z) ≠ 0}
  have hu : IsOpen U := by
    apply isOpen_ne_fun _ continuous_const
    apply bump.continuous.comp
    unfold offset
    fun_prop
  obtain ⟨m,hm,hw⟩ := off_equator hx hu n hn
  have h₁ : IsOpen {z : Space | weight z x ≠ 0} := by
    apply isOpen_ne_fun _ continuous_const
    unfold weight
    fun_prop
  obtain ⟨k,⟨hk,hk'⟩,hl⟩ := off_equator hy (hu.inter h₁) m ⟨hm,hw⟩
  exact ⟨k,mul_ne_zero hk' (mul_ne_zero hk hl)⟩

def admissible (x y : Event) := x = y ∨ (‖x.2‖ ≤ x.1 ∧ ‖y.2‖ ≤ y.1)

private lemma nonneg {x y : Event} (hx : admissible x y) (q : Event) (n : Sky) :
    0 ≤ packet x y q n.val := by
  rcases hx with rfl|⟨hx',hy'⟩
  · rw [packet,mul_left_comm]
    exact mul_nonneg bump.nonneg (mul_self_nonneg _)
  exact mul_nonneg (causal_weight n hx') (mul_nonneg bump.nonneg (causal_weight n hy'))

lemma weak {x y : Event} (hx : admissible x y) (q : Event) : 0 ≤ Dust.field q x y :=
  integral_nonneg (nonneg hx _)

theorem positive {x y q : Event} (hx : x ≠ 0) (hy : y ≠ 0) (ha : admissible x y)
    (hq : q ∈ closedBall Mask.centre (1/32)) : 0 < Dust.field q x y := by
  let n : Sky := ⟨-axes 0,by simp⟩
  have hn : bump (offset q n.val) ≠ 0 := by
    have hu : ‖offset q n.val‖ ≤ 1/8 := by
      have hh : offset q n.val = q.2-axes 0 + q.1 • axes 0 := by
        simp only [offset,n,smul_neg,sub_smul,one_smul]
        abel
      rw [mem_closedBall,dist_eq_norm,Prod.norm_def] at hq
      have hb₁ : ‖q.1‖ ≤ 1/32 := by
        simpa [Mask.centre] using (max_le_iff.mp hq).1
      have hb₂ : ‖q.2-axes 0‖ ≤ 1/32 := (max_le_iff.mp hq).2
      rw [hh]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,axes.norm_eq_one,mul_one]
      linarith
    have hw : offset q n.val ∈ closedBall (0:Space) bump.rIn := by
      rw [mem_closedBall,dist_zero_right];exact hu
    exact (bump.one_of_mem_closedBall hw).trans_ne one_ne_zero
  obtain ⟨m,hm⟩ := nonzero_packet hx hy _ n hn
  exact integral_pos_of_integrable_nonneg_ne_zero (packet_cont _ _ _) (packet_int _ _ _)
    (nonneg ha _) hm

end Dust.Cap

namespace Mask

open Dust.Cap

variable {V S : Field} {x y p : Event} {c : ℝ}

def region : Set (Event × Event × Event) :=
  closedBall centre (1/32) ×ˢ ((sphere 0 1 ×ˢ sphere 0 1) ∩
    {z : Event × Event | admissible z.1 z.2})

lemma compact_region : IsCompact region := by
  apply (isCompact_closedBall _ _).prod
  apply ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
  exact (isClosed_eq continuous_fst continuous_snd).union
    ((isClosed_le continuous_fst.snd.norm continuous_fst.fst).inter
      (isClosed_le continuous_snd.snd.norm continuous_snd.fst))

def joint (V : Field) (z : Event × Event × Event) := V z.1 z.2.1 z.2.2

lemma joint_cont (h : Regular V) : Continuous (joint V) := by
  have he : joint V = fun z => tested (dual z.2.1 z.2.2) V z.1 := by
    funext z;exact (dual_test V _ _ _).symm
  rw [he]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul ?_ (((h.smooth (axis i) (axis j)).continuous).comp continuous_fst)
  exact (((continuous_apply i).comp vector.continuous).comp continuous_snd.fst).mul
    (((continuous_apply j).comp vector.continuous).comp continuous_snd.snd)

lemma near (hp : sqDist p centre < 1/1024) : p ∈ closedBall centre (1/32) := by
  rw [mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  unfold sqDist at hp
  exact max_le (by nlinarith [sq_abs (p.1-centre.1),sq_nonneg ‖p.2-centre.2‖])
    (by nlinarith [sq_nonneg (p.1-centre.1)])

private lemma tube {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ht : ∀ z ∈ K, 0 < f z) : ∃ t : ℝ, 0 < t ∧ ∀ z ∈ K, 0 < f z + t*g z := by
  let W := {u : ℝ × X | 0 < f u.2 + u.1*g u.2}
  have hw : IsOpen W := isOpen_lt continuous_const
    ((hf.comp continuous_snd).add (continuous_fst.mul (hg.comp continuous_snd)))
  have hh : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨t,z⟩ ⟨ha,hz⟩
    change 0 < f z + t * g z
    rw [show t = 0 from ha,zero_mul,add_zero]
    exact ht z hz
  obtain ⟨U,W',ho,_,h₀,h₁,h₂⟩ := generalized_tube_lemma isCompact_singleton hk hw hh
  have ha : U ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (h₀ (mem_singleton _)))
  obtain ⟨t,ht,hu⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin ha)
  exact ⟨t,ht,fun z hz => h₂ (show (t,z) ∈ U ×ˢ W' from ⟨hu,h₁ hz⟩)⟩

lemma amplitude (h : Regular V) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ region, 0 < c/2*joint Dust.field z + t*joint V z := by
  refine tube compact_region (continuous_const.mul (joint_cont Dust.regular)) (joint_cont h) ?_
  intro z hz
  have hx : ‖z.2.1‖ = 1 := by simpa [mem_sphere] using hz.2.1.1
  have hy : ‖z.2.2‖ = 1 := by simpa [mem_sphere] using hz.2.1.2
  have hp : 0 < joint Dust.field z := positive
    (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
    (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) hz.2.2 hz.1
  exact mul_pos (half_pos hc) hp

private lemma unit_vec (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0:Event) 1 := by
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma normalized (ha : admissible x y) :
    admissible (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
  rcases ha with rfl|⟨hx,hy⟩
  · exact Or.inl rfl
  right
  have hu (z : Event) (h : ‖z.2‖ ≤ z.1) : ‖(‖z‖⁻¹ • z).2‖ ≤ (‖z‖⁻¹ • z).1 := by
    rw [Prod.smul_snd,Prod.smul_fst,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact ⟨hu x hx,hu y hy⟩

theorem dominate (h : Regular V) (hv : ∀ p, 1/1024 ≤ sqDist p centre → V p = 0)
    (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ ∀ p x y, x ≠ 0 → y ≠ 0 → admissible x y →
      c/2*Dust.field p x y ≤ c*Dust.field p x y + t*V p x y := by
  obtain ⟨t,ht,hu⟩ := amplitude h hc
  refine ⟨t,ht,?_⟩
  intro p x y hx hy ha
  by_cases hp : 1/1024 ≤ sqDist p centre
  · rw [hv p hp]
    simp only [LinearMap.zero_apply,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith) (weak ha p)
  have he := hu (p,‖x‖⁻¹ • x,‖y‖⁻¹ • y)
    ⟨near (lt_of_not_ge hp),⟨unit_vec hx,unit_vec hy⟩,normalized ha⟩
  simp only [joint,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
  have h₀ : 0 < ‖x‖⁻¹*‖y‖⁻¹ := mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx))
    (inv_pos.mpr (norm_pos_iff.mpr hy))
  apply (mul_le_mul_iff_right₀ h₀).mp
  linarith


structure Local (V : Field) : Prop where
  regular : Regular V
  smooth : ∀ x y, ContDiff ℝ ∞ (fun p => V p x y)
  vanish : ∀ p, 1/1024 ≤ sqDist p centre → V p = 0

lemma Local.smul (h : Local V) (t : ℝ) : Local (t • V) := by
  have hc (x y : Event) : ContDiff ℝ ∞ (fun p => (t • V) p x y) :=
    contDiff_const.mul (h.smooth x y)
  refine ⟨⟨fun x y => (hc x y).of_le (by simp),fun p x y => ?_,?_⟩,hc,?_⟩
  · exact congrArg (t * ·) (h.regular.symmetric p x y)
  · intro w p
    have he (x : Event) : fderiv ℝ (fun q => (t • V) q x w) p x =
        t * fderiv ℝ (fun q => V q x w) p x := by
      simp only [Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [fderiv_const_mul ((h.regular.smooth x w).differentiable one_ne_zero p)]
      rfl
    simp only [he,h.regular.conserved w p,Finset.mul_sum]
  intro p hp
  rw [Pi.smul_apply,h.vanish p hp,smul_zero]

lemma Local.exterior (h : Local V) : Exterior V :=
  Mask.exterior fun p hp => h.vanish p (by linarith)

lemma Local.uniform (h : Local V) : Twins.Uniform V := by
  intro x y
  obtain ⟨M,hM⟩ := (isCompact_closedBall centre (1/32)).exists_bound_of_continuousOn
    (h.smooth x y).continuous.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun p => ?_⟩
  rcases le_or_gt (1/1024) (sqDist p centre) with hp|hp
  · simp [h.vanish p hp]
  exact (hM p (near hp)).trans (le_max_left _ _)

lemma local_linear (h : Local V) (hs : LinearBound S) : LinearBound (S+V) := by
  intro x y
  obtain ⟨M,hm,hM⟩ := h.uniform x y
  obtain ⟨N,hn,hN⟩ := hs x y
  refine ⟨N+M,by positivity,fun p => ?_⟩
  rw [Pi.add_apply,LinearMap.add_apply,LinearMap.add_apply]
  refine (abs_add_le _ _).trans ?_
  nlinarith [hM p,hN p,mul_nonneg hm (abs_nonneg p.1)]

lemma local_full (h : Local V) (hs : Model S) (hc : 0 < c)
    (hd : ∀ p x y, x ≠ 0 → y ≠ 0 → admissible x y →
      c/2*Dust.field p x y ≤ c*Dust.field p x y + V p x y) :
    FullTests (augmented S c + V) := by
  intro p U x y hu hx hy ha
  have ht := Twins.time_compact (F:=fun q => V q x y) p hu (by
    intro q hq
    have hh : V q = 0 := by_contra fun hh => hq (h.exterior q hh).1
    rw [hh];rfl)
  have hi : Integrable (fun t => V (ray p U t) x y) :=
    ((h.smooth x y).continuous.comp
      (show Continuous (ray p U) by unfold ray; fun_prop)).integrable_of_hasCompactSupport ht
  have hj := Dust.time_int p hu x y
  have hb := integral_mono (hj.const_mul (c/2)) ((hj.const_mul c).add hi)
    (show (fun t => c/2 * Dust.field (ray p U t) x y) ≤
      (fun t => c*Dust.field (ray p U t) x y) + (fun t => V (ray p U t) x y)
        from fun t => hd _ _ _ hx hy ha)
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_add (hj.const_mul c) hi,integral_const_mul] at hb
  obtain ⟨_,hk,hz⟩ := hs.time p U hu x y
  simp only [Pi.add_apply,LinearMap.add_apply,augmented_apply]
  have hki : Integrable (fun t => S (ray p U t) x y + c * Dust.field (ray p U t) x y) :=
    hk.add (hj.const_mul c)
  rw [integral_add hki hi,integral_add hk (hj.const_mul c),
    hz,zero_add,integral_const_mul]
  exact (mul_pos (half_pos hc) (Dust.full_test p U x y hu hx hy ha)).trans_le hb

open Velocity

theorem local_strong (h : Local V) {ε : ℝ} (hs : Strong ε S) (hf : FullTests (S+V)) :
    Strong ε (S+V) := by
  have he := h.exterior
  have hx := he.preserve h.regular hs.1.scalar
  have hall (p : Event) (hp : p ∈ patch) (U : Event) (hu : ‖U.2‖ ≤ |U.1|) (t : ℝ) :
      (S+V) (ray p U t) = S (ray p U t) := by
    rw [Pi.add_apply,he.zero hp hu,add_zero]
  have hm (p : Event) (hp : p ∈ patch) (v : Space) (hv : ‖v‖ ≤ 1) :
      measured (S+V) p v = measured S p v := by
    unfold measured
    simp_rw [hall p hp (1,v) (hv.trans_eq abs_one.symm)]
  refine ⟨⟨hx,fun x y => (hs.1.smooth x y).add (h.smooth x y),?_,?_,?_,hf,?_⟩,
    local_linear h hs.2.1,?_⟩
  · intro p U hu x y
    obtain ⟨ha,hb⟩ := Higher.data_of_shell hx hu p x y
    exact ⟨hb,ha.integrable_of_hasCompactSupport hb⟩
  · intro p hp U hu hn
    unfold Twins.scanAlong
    simp_rw [hall p hp U hn.le]
    exact hs.1.light p hp U hu hn
  · intro p U hu
    have hu' : U ≠ 0 := by
      intro hz
      simp [hz] at hu
    exact hf p U U U hu hu' hu' (Or.inl rfl)
  · intro p hp
    obtain ⟨f,ha,hb,hc,hd⟩ := hs.1.jump p hp
    exact ⟨f,ha,hb,fun v hv => (hm p hp v hv.le).trans (hc v hv),
      fun v hv => (hm p hp v hv.le).le.trans (hd v hv)⟩
  intro p hp v hv
  rw [hm p hp v hv.le]
  exact hs.2.2 p hp v hv

lemma smul_ne (hv : V ≠ 0) {t : ℝ} (ht : t ≠ 0) : t • V ≠ 0 := by
  intro hh
  have hx := congrArg (fun A : Field => t⁻¹ • A) hh
  simp only [inv_smul_smul₀ ht,smul_zero] at hx
  exact hv hx

lemma trace_smul (t : ℝ) (V : Field) (p : Event) : Trace (t • V) p = t*Trace V p := by
  simp only [Trace,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_add,mul_neg]

lemma tested_add (S T : Field) (L : Test) (p : Event) (t : ℝ) :
    tested L (S+t • T) p = tested L S p + t * tested L T p := by
  simp only [tested,Pi.add_apply,LinearMap.add_apply,LinearMap.smul_apply,Pi.smul_apply,
    smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm _ t]

/-- The base model is fixed first. A local perturbation may be selected
against any list of up to five probes. Optionally require zero trace as
one of the five probes. -/
theorem perturb_local (hs : Model S) (hl : LinearBound S) {ε : ℝ} (hc : 0 < c)
    (hb : c * Dust.allowance ≤ 1) (he : c * Dust.allowance < ε)
    (h : Local V) (hv : V ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ augmented S c + t • V ≠ augmented S c ∧
      Strong ε (augmented S c + t • V) ∧
      ∀ p ∈ patch, ∀ U : Event, ‖U.2‖ ≤ |U.1| → ∀ u,
        (augmented S c + t • V) (ray p U u) = augmented S c (ray p U u) := by
  obtain ⟨t,ht,hd⟩ := dominate h.regular h.vanish hc
  have hh := h.smul t
  have h₀ := (strong_background hs hl hc hb he).1
  refine ⟨t,ht,perturbed_ne (smul_ne hv ht.ne'),local_strong hh h₀
    (local_full hh hs hc hd),?_⟩
  intro p hp U hu u
  rw [Pi.add_apply,hh.exterior.zero hp hu,add_zero]

theorem strong_fibre {ε : ℝ} (he : 0 < ε) :
    ∃ S : Field, Strong ε S ∧ ZeroTrace S ∧
      ∀ {k : ℕ}, ∀ L : Fin k → Test, k ≤ 5 → ∃ T : Field, T ≠ S ∧
        Strong ε T ∧ (∀ p a, tested (L a) T p = tested (L a) S p) ∧
        ∀ p ∈ patch, ∀ U : Event, ‖U.2‖ ≤ |U.1| → ∀ u, T (ray p U u) = S (ray p U u) := by
  obtain ⟨c,hc,hb,hc'⟩ := small_amplitude he
  obtain ⟨K⟩ := mollifier_exists
  have ha := strong_background (model K) (linear K) hc hb hc'
  refine ⟨_,ha.1,ha.2,?_⟩
  intro k L hk
  obtain ⟨V,hv,hk',hs,ho,hz⟩ := local_kernel L hk centre (r:=1/1024) (by norm_num)
  obtain ⟨t,_,hne,hT,hp⟩ := perturb_local (model K) (linear K) hc hb hc'
    ⟨hk',hs,ho⟩ hv
  refine ⟨_,hne,hT,fun p a => ?_,hp⟩
  rw [tested_add,show tested (L a) V p = 0 from hz p a,mul_zero,add_zero]

end Mask

namespace Velocity

open Mask Higher

variable {k : ℕ} {S T : Field} {J : Set ℕ} {ε : ℝ}

/-- The design may even be chosen after the true field is fixed.
It must separate that field from every alternative using those data. -/
def Isolates (k : ℕ) (J : Set ℕ) (C : Field → Prop) :=
  ∀ S, C S → ∃ V : Fin k → Event, (∀ i, ‖(V i).2‖ < |(V i).1|) ∧
    ∀ T, C T → (∀ i, Read J (V i) S T) → S = T

lemma isolate {C : Field → Prop} (h : Determines k J C) : Isolates k J C := by
  obtain ⟨V,hv,he⟩ := h
  exact fun _ hs => ⟨V,hv,fun _ ht => he _ _ hs ht⟩

private lemma all_bound (h : Isolates k J (Strong ε)) (he : 0 < ε) :
    6 ≤ k ∧ ¬ BddAbove J := by
  constructor
  · by_contra hk
    obtain ⟨S,hs,_,hh⟩ := strong_fibre he
    obtain ⟨V,_,ho⟩ := h S hs
    obtain ⟨T,ht,ht',hz,_⟩ := hh (fun i => dual (V i) (V i)) (by omega)
    apply ht
    symm
    apply ho _ ht'
    intro i
    apply read_of_equal
    funext p
    have hu := hz p i
    rw [dual_test,dual_test] at hu
    exact sub_eq_zero.mpr hu.symm
  intro hJ
  obtain ⟨S,T,hs,ht,_,_,hm,hn⟩ := finite_trace he hJ
  obtain ⟨V,hv,ho⟩ := h S hs
  exact hn (ho _ ht fun i => read_of_matching hm (hv i))

private lemma trace_bound (h : Isolates k J (fun S => Strong ε S ∧ ZeroTrace S))
    (he : 0 < ε) : 5 ≤ k ∧ ¬ BddAbove J := by
  constructor
  · by_contra hk
    obtain ⟨S,hs,hs',hh⟩ := strong_fibre he
    obtain ⟨V,_,ho⟩ := h S ⟨hs,hs'⟩
    let L : Fin (k+1) → Test := Fin.cases traceTest (fun i => dual (V i) (V i))
    obtain ⟨T,ht,ht',hz,_⟩ := hh L (by omega)
    have htr : ZeroTrace T := by
      intro p
      rw [← trace_test]
      exact (hz p 0).trans ((trace_test S p).trans (hs' p))
    apply ht
    symm
    apply ho _ ⟨ht',htr⟩
    intro i
    apply read_of_equal
    funext p
    have hu : tested (dual (V i) (V i)) T p = tested (dual (V i) (V i)) S p := hz p i.succ
    rw [dual_test,dual_test] at hu
    exact sub_eq_zero.mpr hu.symm
  intro hJ
  obtain ⟨S,T,hs,ht,hs',ht',hm,hn⟩ := finite_trace he hJ
  obtain ⟨V,hv,ho⟩ := h S ⟨hs,hs'⟩
  exact hn (ho _ ⟨ht,ht'⟩ fun i => read_of_matching hm (hv i))

/-- The same counts are optimal on the smooth strict class, even with
an arbitrarily small positive upper bound for normalized timelike
responses on the patch. -/
theorem strict_iff (k : ℕ) (J : Set ℕ) (he : 0 < ε) :
    (Determines k J (Strong ε) ↔ 6 ≤ k ∧ ¬ BddAbove J) ∧
    (Isolates k J (Strong ε) ↔ 6 ≤ k ∧ ¬ BddAbove J) ∧
    (Determines k J (fun S => Strong ε S ∧ ZeroTrace S) ↔ 5 ≤ k ∧ ¬ BddAbove J) ∧
    (Isolates k J (fun S => Strong ε S ∧ ZeroTrace S) ↔ 5 ≤ k ∧ ¬ BddAbove J) := by
  have ha (h : 6 ≤ k ∧ ¬ BddAbove J) : Determines k J (Strong ε) :=
    monotone (C:=ScalarShell) ((six_iff k J).mpr h) fun _ hh => hh.1.scalar
  have hb (h : 5 ≤ k ∧ ¬ BddAbove J) :
      Determines k J (fun S => Strong ε S ∧ ZeroTrace S) :=
    monotone (((five_iff k J).2).mpr h) fun _ hh => ⟨hh.1.1.scalar,hh.2⟩
  exact ⟨⟨fun h => all_bound (isolate h) he,ha⟩,
    ⟨fun h => all_bound h he,fun h => isolate (ha h)⟩,
    ⟨fun h => trace_bound (isolate h) he,hb⟩,
    ⟨fun h => trace_bound h he,fun h => isolate (hb h)⟩⟩

#print axioms Dust.Cap.positive
#print axioms Mask.dominate
#print axioms Mask.local_full
#print axioms Mask.local_strong
#print axioms Mask.perturb_local
#print axioms Mask.strong_fibre
#print axioms strict_iff

end Velocity
end Gravity.Flash.Pulse
