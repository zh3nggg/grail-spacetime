import Gpt.GravityAuditPulseFront

/-!
Two smooth conserved shells with identical complete timelike tensor
scans and identical tangential null scans through the observation patch.
One has bounded components. The other is traceless and has linear
component peaks and cubic interior mass peaks. The comparison remains
valid after adding the very same strictly positive timelike background.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Twins
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

open Gravity.Flash.Virial
open Gravity.QEI.Flux.Virial

variable {S T : Field} {o U : Event} {v b : Space} {A B C D : ℝ → ℝ} {c : ℝ}

/-- The bounded companion drops only the improvement term. -/
def companion (K : Mollifier) : Field := tensor (wave_smooth (regular K raw_input))

def Uniform (S : Field) :=
  ∀ x y, ∃ M : ℝ, 0 ≤ M ∧ ∀ p, |S p x y| ≤ M

def scanAlong (S : Field) (p U x y : Event) :=
  ∫ t : ℝ, S (ray p U t) x y

/-- All component probes on every timelike line. On the null family
only the contraction with the tangent is compared. -/
def Same (S T : Field) :=
  (∀ p U : Event, ‖U.2‖ < |U.1| → ∀ x y, scanAlong S p U x y = scanAlong T p U x y) ∧
  (∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    scanAlong S p U U U = scanAlong T p U U U)

theorem bounded (K : Mollifier) : Uniform (companion K) :=
  fun x y => Front.stress_bound (packet_avg K) (regular K raw_input) x.2 y.2

private lemma companion_packet (K : Mollifier) (x y : Event) :
    Packet (fun p => companion K p x y) :=
  ((((packet_avg K).box.jet (0,y.2)).jet (0,x.2)).lin
    (packet_avg K).box.laplacian ⟪x.2,y.2⟫)

private lemma flat_stress (K : Mollifier) (hv : ‖v‖ < 1) (x y : Event) :
    Flat v 0 (fun p => companion K p x y) :=
  ((((flat_time K hv).box.jet (0,y.2)).jet (0,x.2)).sub
    (flat_time K hv).box.laplacian ⟪x.2,y.2⟫)

private lemma shift_stress (K : Mollifier) (a b : Space) :
    stress (wave (K.avg (weighted shifted))) a b =
      stress (wave (K.avg (weighted raw))) a b := by
  rw [shifted_wave,stress_add_const]

private lemma compact_light (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    ∃ R, ∀ x y, Silent (fun p => companion K p x y) v b R := by
  obtain ⟨R,_,s⟩ := (stable (stable_null hv hb)).silent K
  refine ⟨R,fun x y => ?_⟩
  change Silent (stress (wave (K.avg (weighted raw))) x.2 y.2) v b R
  rw [← shift_stress K]
  have h := regular K shifted_input
  exact (silent_wave s h).stress (wave_smooth h) x.2 y.2

theorem companion_value (K : Mollifier) (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|)
    (hp : |⟪base o (speed U),speed U⟫| < 1/2) :
    (∫ t, companion K (ray o U t) U U) =
      -64 * |U.1| * coefficient K (speed U) (base o (speed U)) := by
  have ha := abs_pos.mpr hU
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hn,div_self ha.ne']
  let k : Event := (1,speed U)
  have he : U.1 • k = U := by
    apply Prod.ext
    · change U.1 * 1 = U.1
      rw [mul_one]
    exact smul_inv_smul₀ hU _
  have hx (x : Event) : companion K x U U = |U.1|^2 * companion K x k k := by
    calc
      _ = companion K x (U.1 • k) (U.1 • k) := by rw [he]
      _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sq_abs]; ring
  simp_rw [hx]
  rw [integral_const_mul,ray_integral (fun x => companion K x k k) hU,← mul_assoc,
    show |U.1|^2 * |U.1|⁻¹ = |U.1| by rw [sq,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]]
  change |U.1| * scan (stress (wave (K.avg (weighted raw))) (speed U) (speed U))
    (speed U) (base o (speed U)) = _
  rw [← shift_stress K,stress_scan K hv hp]
  ring


theorem match_light (K : Mollifier) (hp : o ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) :
    scanAlong (companion K) o U U U = scanAlong (field K) o U U U := by
  have ha := abs_pos.mpr hu
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hn,div_self ha.ne']
  have hb := impact_patch hp hv
  unfold scanAlong
  rw [companion_value K hu hn hb,ray_value K hu hn hb]

theorem shell (K : Mollifier) : ShellModel (companion K) := by
  have h := wave_smooth (regular K raw_input)
  have hc (p U x y : Event) : Continuous (fun t => companion K (ray p U t) x y) :=
    (stress_smooth h x.2 y.2).continuous.comp
      (show Continuous (ray p U) by unfold ray; fun_prop)
  refine ⟨fun x y => stress_smooth h x.2 y.2,
    fun p x y => congrFun (stress_symm h x.2 y.2) p,
    conservation h,fun _ hp x y => (companion_packet K x y).off hp,?_,?_⟩
  · intro p U hu x y
    have hu' : 0 < |U.1| := (norm_nonneg _).trans_lt hu
    have hx := abs_pos.mp hu'
    have hv : ‖speed U‖ < 1 := by rw [speed_eq];exact (div_lt_one hu').mpr hu
    have hh := flat_stress K hv x y
    obtain ⟨_,hs⟩ := hh.support (base p (speed U))
    have ht := ray_support hx hs
    refine ⟨ht,(hc p U x y).integrable_of_hasCompactSupport ht,?_⟩
    rw [ray_integral (fun q => companion K q x y) hx,hh.value,mul_zero]
  intro p hp U hu hU
  have hu' := abs_pos.mpr hu
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hU,div_self hu'.ne']
  have hb := impact_patch hp hv
  obtain ⟨_,s⟩ := compact_light K hv hb
  constructor
  · intro x y
    have ht := ray_support hu (s x y)
    exact ⟨ht,(hc p U x y).integrable_of_hasCompactSupport ht⟩
  exact (match_light K hp hu hU).le.trans (((model K).shell.light p hp U hu hU).2)

theorem same (K : Mollifier) : Same (companion K) (field K) := by
  refine ⟨?_,fun _ hp _ hu hn => match_light K hp hu hn⟩
  intro p U ht x y
  exact ((shell K).time p U ht x y).2.2.trans ((model K).time p U ht x y).2.2.symm

def Precise (S T : Field) :=
  ShellModel S ∧ Uniform S ∧ Model T ∧ LinearBound T ∧ Same S T

theorem precise (K : Mollifier) : Precise (companion K) (field K) :=
  ⟨shell K,bounded K,model K,linear K,same K⟩

theorem Same.add (he : Same S T) (h : ShellModel S) (h' : ShellModel T) (c : ℝ) :
    Same (augmented S c) (augmented T c) := by
  constructor
  · intro p U ht x y
    obtain ⟨_,hi,hz⟩ := h.time p U ht x y
    obtain ⟨_,hi',hz'⟩ := h'.time p U ht x y
    simp only [scanAlong,augmented_apply]
    rw [integral_add hi ((Dust.time_int p ht x y).const_mul c),
      integral_add hi' ((Dust.time_int p ht x y).const_mul c),hz,hz']
  intro p hp U hu hn
  have hs := ((h.light p hp U hu hn).1 U U).2
  have ht := ((h'.light p hp U hu hn).1 U U).2
  have hd := Dust.light_int hp hu hn U U
  have hh := he.2 p hp U hu hn
  unfold scanAlong at hh ⊢
  rw [augmented_integral c hs hd,augmented_integral c ht hd,hh]

theorem Uniform.add (h : Uniform S) (c : ℝ) : Uniform (augmented S c) := by
  intro u w
  obtain ⟨M,hM,hb⟩ := h u w
  let L := |c| * (Dust.total * ((|u.1|+‖u.2‖) * (|w.1|+‖w.2‖)))
  have ht := Dust.total_pos
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨M+L,by positivity,?_⟩
  intro p
  rw [augmented_apply]
  apply (abs_add_le _ _).trans (add_le_add (hb p) _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Dust.bounded u w p) (abs_nonneg c)

theorem Same.measured_eq (h : Same S T) (hp : o ∈ patch) (hv : ‖v‖ ≤ 1) :
    measured S o v = measured T o v := by
  rcases hv.eq_or_lt with he|hl
  · exact h.2 o hp (1,v) one_ne_zero (he.trans abs_one.symm)
  exact h.1 o (1,v) (hl.trans_eq abs_one.symm) _ _

theorem Same.positive (h : Same S T) (hp : PositiveTime T) : PositiveTime S := by
  intro p U ht
  change 0 < scanAlong S p U U U
  rw [h.1 p U ht]
  exact hp p U ht

theorem Same.full (h : Same S T) (hf : FullTests T) : FullTests S := by
  intro p U x y ht hx hy hh
  change 0 < scanAlong S p U x y
  rw [h.1 p U ht]
  exact hf p U x y ht hx hy hh

theorem Same.jump (h : Same S T) (hp : o ∈ patch) (hj : PositiveJump T o) :
    PositiveJump S o := by
  obtain ⟨f,hf,hb,hm,hl⟩ := hj
  exact ⟨f,hf,hb,fun v hv => (h.measured_eq hp hv.le).trans (hm v hv),
    fun v hv => (h.measured_eq hp hv.le).le.trans (hl v hv)⟩

/-- The extra line tests on the bounded member omit any trace constraint. -/
structure Positive (S : Field) : Prop where
  scalar : ScalarShell S
  smooth : ∀ x y, ContDiff ℝ ∞ (fun p => S p x y)
  time : ∀ p U : Event, ‖U.2‖ < |U.1| → ∀ x y,
    HasCompactSupport (fun t => S (ray p U t) x y) ∧ Integrable (fun t => S (ray p U t) x y)
  light : ∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    (∀ x y, HasCompactSupport (fun t => S (ray p U t) x y) ∧
      Integrable (fun t => S (ray p U t) x y)) ∧ scanAlong S p U U U ≤ -4*|U.1|
  strict : PositiveTime S
  full : FullTests S
  jump : ∀ p ∈ patch, PositiveJump S p

private theorem extra_smooth (h : ShellModel S) (c : ℝ) (x y : Event) :
    ContDiff ℝ ∞ (fun p => augmented S c p x y) :=
  (h.smooth x y).add (contDiff_const.mul (Dust.smooth x y))

private lemma extra_derivative (h : ShellModel S) (c : ℝ) (x y p u : Event) :
    fderiv ℝ (fun q => augmented S c q x y) p u =
      fderiv ℝ (fun q => S q x y) p u + c * fderiv ℝ (fun q => Dust.field q x y) p u := by
  have hd : DifferentiableAt ℝ (fun q => Dust.field q x y) p :=
    (Dust.smooth x y).differentiable (by simp) p
  change fderiv ℝ ((fun q => S q x y) + fun q => c * Dust.field q x y) p u = _
  rw [fderiv_add ((h.smooth x y).differentiable (by simp) p) (hd.const_mul c),
    fderiv_const_mul hd]
  rfl

private theorem extra_cons (h : ShellModel S) (c : ℝ) (w p : Event) :
    fderiv ℝ (fun q => augmented S c q (1,0) w) p (1,0) =
      ∑ i : Fin 3, fderiv ℝ (fun q => augmented S c q (0,axes i) w) p (0,axes i) := by
  simp_rw [extra_derivative h]
  rw [h.conserved,Finset.sum_add_distrib,← Finset.mul_sum]
  exact congrArg (fun z : ℝ => (∑ i : Fin 3,
    fderiv ℝ (fun q => S q (0,axes i) w) p (0,axes i)) + c*z) (Dust.conservation w p)

private theorem transfer (h : ShellModel S) (he : Same (augmented S c) T)
    (ht : Strict T) (hf : FullTests T) : Positive (augmented S c) := by
  have hp := he.positive ht.2.1
  have hl (p : Event) (h₀ : p ∈ patch) (U : Event) (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) :
      (∀ x y, HasCompactSupport (fun t => augmented S c (ray p U t) x y) ∧
        Integrable (fun t => augmented S c (ray p U t) x y)) ∧
      scanAlong (augmented S c) p U U U ≤ -4*|U.1| :=
    ⟨fun x y => augmented_compact c ((h.light p h₀ U hu hn).1 x y)
      ⟨Dust.light_compact h₀ hu hn x y,Dust.light_int h₀ hu hn x y⟩,
      (he.2 p h₀ U hu hn).le.trans (ht.1.light p h₀ U hu hn).2⟩
  have hr : Regular (augmented S c) := by
    refine ⟨fun x y => (extra_smooth h c x y).of_le (by simp),?_,extra_cons h c⟩
    intro p x y
    rw [augmented_apply,augmented_apply,h.symm p x y,Dust.regular.symmetric p x y]
  refine ⟨⟨hr,?_,?_,?_⟩,extra_smooth h c,?_,hl,hp,he.full hf,fun _ h₀ => he.jump h₀ (ht.2.2 _ h₀)⟩
  · intro p h₀ x y
    rw [augmented_apply,h.shell_support p h₀,Dust.support p h₀,mul_zero,add_zero]
  · intro p _
    exact energy_transfer (S:=augmented S c) (o:=p) (fun U hu => (hp p U hu).le)
  · intro p h₀ v hv
    obtain ⟨hi,hj⟩ := hl p h₀ (1,spatialVec v) one_ne_zero (by
      change ‖spatialVec v‖ = |(1:ℝ)|
      rw [norm_spatial,hv,Real.sqrt_one,abs_one])
    unfold response
    simp_rw [read_line]
    exact ⟨(hi _ _).1,hj.trans_lt (by norm_num)⟩
  intro p U hu x y
  obtain ⟨hs,hi,_⟩ := h.time p U hu x y
  exact augmented_compact c ⟨hs,hi⟩ ⟨Dust.time_compact p hu x y,Dust.time_int p hu x y⟩

section
open Gravity.QEI.Flux Gravity.QEI.Cone
private theorem area_bound (h : ScalarShell S) (ho : o ∈ patch)
    (hb : ComponentPower S o 0) : Growth (coords S o) 0 2 := by
  obtain ⟨C,hC,hc⟩ := hb
  have hp := unitSize_nonneg
  refine ⟨96*C*unitSize+1,by positivity,?_⟩
  intro t ht
  have ht' := zero_lt_one.trans ht
  have ha (v : Vel) (i j : Fin 4) : |F (coords S o) 0 i j (t,v)| ≤ C := by
    let p := cart (Gravity.QEI.Flux.ray 0 (t,v))
    have he : p.1 = t := by
      change Gravity.QEI.Flux.ray 0 (t,v) 0 = t
      simp [Gravity.QEI.Flux.ray,Gravity.QEI.Cone.affine]
    change |S (o+p) (axis i) (axis j)| ≤ _
    have hx := hc t ht p.2 i j
    rwa [Real.rpow_zero,mul_one,← he,Prod.mk.eta] at hx
  have hx : massChart (coords S o) 0 t * |t| ≤ 96*C*unitSize+1 := by
    rcases le_or_gt |t| 2 with ht₂|ht₂
    · have h₀ := small_size (h.regular.c1 o) (o:=0) (t:=t) (M:=C) (fun v _ => ha v)
      have h₁ := mul_le_mul h₀ ht₂ ht'.le (by positivity)
      linarith only [h₁,mul_nonneg hC.le hp]
    have h₀ := shell_size (h.regular.c1 o) (by norm_num) (core_transfer (h.core ho)) ht₂
      (M:=C/|t|) (by positivity) (fun v _ i j => by
        rw [div_mul_cancel₀ _ ht'.ne']
        exact ha v i j)
    calc
      _ ≤ 48 * (C/|t|) * 2 * unitSize * |t| := mul_le_mul_of_nonneg_right h₀ ht'.le
      _ = 96 * C * unitSize := by field_simp; ring
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  rw [mass_identity _ _ (abs_pos.mp ht')] at hx
  have hy : interiorMass (coords S o) 0 t / |t|^3 * |t| =
      interiorMass (coords S o) 0 t / |t|^2 := by field_simp
  rw [hy,div_le_iff₀ (by positivity)] at hx
  norm_num
  rwa [sq_abs] at hx

private theorem area_joint (h : ScalarShell S) (ho : o ∈ patch)
    (hd : ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |S p u w| ≤ C)
    : Joint S o 0 2 0 2 := by
  have h₀ : ComponentPower S o 0 := by
    choose C hc hf using hd
    let M := ∑ i, ∑ j, C (axis i) (axis j)
    have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hc _ _
    refine ⟨M+1,by positivity,?_⟩
    intro t ht x i j
    rw [Real.rpow_zero,mul_one]
    apply (hf _ _ _).trans
    apply le_trans _ (le_add_of_nonneg_right (a:=M) zero_le_one)
    refine (Finset.single_le_sum (f := fun a => C (axis i) (axis a))
      (fun a _ => hc _ _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun a => ∑ j, C (axis a) (axis j))
      (fun a _ => Finset.sum_nonneg fun b _ => hc _ _) (Finset.mem_univ i)
  have h₂ := area_bound h ho h₀
  exact ⟨h₀,h₂,h₀.negative,shadow_growth h.regular h₂⟩

end

theorem Uniform.area (h : Uniform S) (hs : ScalarShell S) (hp : o ∈ patch)
    (hc : AreaCosts A B) : Budget S o A B :=
  (area_joint hs hp h).area_budget hc

private def areaScale (u : ℝ) := u^2
private def constantScale (_ : ℝ) := (1:ℝ)

private lemma area_scale : AreaCosts constantScale areaScale :=
  ⟨1,1,one_pos,one_pos,Eventually.of_forall fun u => ⟨le_rfl,by simp [areaScale]⟩⟩

private lemma not_linear : ¬ CoversCosts constantScale areaScale := by
  rintro ⟨a,b,ha,_,h⟩
  obtain ⟨u,hu,hu'⟩ := (h.and (eventually_gt_atTop (1/a))).exists
  have he : a*u ≤ 1 := hu.1
  exact he.not_gt (by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hu')

private lemma monoA : MonotoneOn constantScale (Ici 0) := fun _ _ _ _ _ => le_rfl

private lemma monoB : MonotoneOn areaScale (Ici 0) :=
  fun _ hx _ _ hxy => pow_le_pow_left₀ (mem_Ici.mp hx) hxy _

def tightSet (S : Field) :=
  {p | p ∈ patch ∧ TraceTight (coords S p) 0}

theorem Uniform.achronal (h : Uniform S) (hs : ScalarShell S) :
    Achronal (closure (tightSet S)) ∧ volume (closure (tightSet S)) = 0 := by
  have he : feasibleTight S constantScale areaScale = tightSet S := by
    ext p
    exact ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,h.area hs x.1 area_scale⟩,x.2⟩⟩
  rw [← he]
  exact hs.tight_obstruction monoA monoB not_linear

theorem Uniform.negative_trace (h : Uniform S) (hs : ScalarShell S) :
    ∃ p, Trace S p < 0 := by
  by_contra! hh
  apply not_linear
  refine hs.nonnegative_cost hh ?_ monoA monoB
  refine ⟨_,patch_zero,Vertex.split_of_often ?_ patch_zero⟩
  intro O _ hx hu
  obtain ⟨p,hp⟩ := hx
  exact ⟨p,hp,h.area hs (hu hp) area_scale⟩

theorem unbounded (h : Observed T) : ¬ Uniform T := by
  intro hu
  obtain ⟨p,hp⟩ := hu.negative_trace h.scalar
  exact hp.ne (h.traceless p)


/-- Null flux tested against every vector orthogonal to the tangent,
including every transverse polarization. -/
def SameFlux (S T : Field) :=
  ∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    ∀ x : Event, η U x = 0 → scanAlong S p U U x = scanAlong T p U U x

private lemma match_scan (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2)
    (x : Event) (hx : η (1,v) x = 0) :
    scan (fun p => companion K p (1,v) x) v b =
      scan (fun p => field K p (1,v) x) v b := by
  obtain ⟨_,_,s⟩ := (stable (stable_null hv hb)).silent K
  have hf := regular K shifted_input
  have hs := ((silent_wave s hf).stress (wave_smooth hf) v x.2).integrable
    (stress_smooth (wave_smooth hf) _ _).continuous
  have hc := (silent_correction (lap_smooth hf) (silent_lap s hf) (1,v) x).integrable
    (correction_smooth (lap_smooth hf) _ _).continuous
  let Q := lap (K.avg (weighted shifted))
  have hz : scan (correction Q (1,v) x) v b = 0 := by
    have he : correction Q (1,v) x = d (1,v) (d x Q) := by
      funext p
      rw [correction,hx,zero_mul,sub_zero]
    rw [he]
    exact scan_along (d_smooth (lap_smooth hf) x) (silent_d (silent_lap s hf) _)
  change scan (stress (wave (K.avg (weighted raw))) v x.2) v b =
    scan (component (K.avg (weighted raw)) (1,v) x) v b
  rw [← shift_stress K,← shift_component K]
  simp only [scan,component]
  rw [integral_sub hs (hc.const_mul _),integral_const_mul]
  change _ = _ - 2/3 * scan (correction Q (1,v) x) v b
  rw [hz,mul_zero,sub_zero]

theorem same_flux (K : Mollifier) : SameFlux (companion K) (field K) := by
  intro p hp U hU hn x hx
  have ha := abs_pos.mpr hU
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hn,div_self ha.ne']
  let k : Event := (1,speed U)
  have he : U.1 • k = U := by
    apply Prod.ext
    · change U.1 * 1 = U.1
      rw [mul_one]
    exact smul_inv_smul₀ hU _
  have hx' : η k x = 0 := by
    have h₀ : U.1 * η k x = η (U.1 • k) x := by
      simp only [η,Prod.smul_snd,Prod.smul_fst,real_inner_smul_left,smul_eq_mul]
      ring
    exact (mul_eq_zero.mp (h₀.trans ((congrArg (fun z => η z x) he).trans hx))).resolve_left hU
  have hh (S : Field) : scanAlong S p U U x =
      U.1 * (|U.1|⁻¹ * scan (fun q => S q k x) (speed U) (base p (speed U))) := by
    have hz (q : Event) : S q U x = U.1 * S q k x := by
      calc
        _ = S q (U.1 • k) x := by rw [he]
        _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    unfold scanAlong
    simp_rw [hz]
    rw [integral_const_mul,ray_integral (fun q => S q k x) hU]
  rw [hh,hh]
  unfold k
  rw [match_scan K hv (impact_patch hp hv) x hx']

theorem SameFlux.add (he : SameFlux S T) (h : ShellModel S) (h' : ShellModel T) (c : ℝ) :
    SameFlux (augmented S c) (augmented T c) := by
  intro p hp U hu hn x hx
  have hs := ((h.light p hp U hu hn).1 U x).2
  have ht := ((h'.light p hp U hu hn).1 U x).2
  have hd := (Dust.light_int hp hu hn U x).const_mul c
  have hh := he p hp U hu hn x hx
  unfold scanAlong at hh ⊢
  simp only [augmented_apply]
  rw [integral_add hs hd,integral_add ht hd,hh]


def Small (S : Field) (ε : ℝ) :=
  ∀ p ∈ patch, ∀ v : Space, ‖v‖ < 1 → 0 < measured S p v ∧ measured S p v < ε

/-- Both members see exactly the same nonzero complete timelike tests.
The first has bounded components, while the second is traceless. -/
structure PositivePair (S T : Field) (ε : ℝ) : Prop where
  lower : Positive S
  higher : Strict T
  higher_full : FullTests T
  bounded : Uniform S
  linear : LinearBound T
  same : Same S T
  flux : SameFlux S T
  small : Small S ε ∧ Small T ε

theorem PositivePair.separation {ε : ℝ} (h : PositivePair S T ε) :
    S ≠ T ∧ (∃ p, Trace S p < 0) ∧ (∀ p, Trace T p = 0) ∧
    Uniform S ∧ ¬ Uniform T ∧
    Achronal (closure (tightSet S)) ∧ volume (closure (tightSet S)) = 0 := by
  have h₀ := unbounded h.higher.1
  exact ⟨fun he => h₀ (he ▸ h.bounded),h.bounded.negative_trace h.lower.scalar,
    h.higher.1.traceless,h.bounded,h₀,h.bounded.achronal h.lower.scalar⟩

theorem perturb (h : Precise S T) (hf : SameFlux S T) {ε : ℝ} (he : 0 < ε) :
    ∃ c ∈ Ioo (0:ℝ) ε, PositivePair (augmented S c) (augmented T c) ε := by
  obtain ⟨hs,hb,ht,hl,hm⟩ := h
  obtain ⟨c,hc,hc',h₁,h₂,h₃⟩ := ht.perturb hl he
  have hx := hm.add hs ht.shell c
  have hz := ht.augmented_tests hc
  refine ⟨c,⟨hc,hc'⟩,transfer hs hx h₁ hz,h₁,hz,hb.add c,h₂,hx,hf.add hs ht.shell c,?_,h₃⟩
  intro p hp v hv
  rw [hx.measured_eq hp hv.le]
  exact h₃ p hp v hv

def Fits (S T : Field) (A B C D : ℝ → ℝ) :=
  ∀ p ∈ patch, Budget S p A B ∧ Budget T p C D

/-- Fixed unperturbed fields are chosen before the small positive
background amplitude. The same amplitude is added to both members. -/
structure Family (S T : Field) (A B C D : ℝ → ℝ) : Prop where
  base : Precise S T
  flux : SameFlux S T
  exact_high : ∀ p ∈ patch, ExactCost T p
  fits : Fits S T A B C D
  positive : ∀ ε : ℝ, 0 < ε → ∃ c ∈ Ioo (0:ℝ) ε,
    PositivePair (augmented S c) (augmented T c) ε ∧
    Fits (augmented S c) (augmented T c) A B C D

theorem realization (K : Mollifier) (ha : AreaCosts A B) (hc : CoversCosts C D) :
    Family (companion K) (field K) A B C D := by
  refine ⟨precise K,same_flux K,fun _ hp => (model K).exact_cost (linear K) hp,?_,?_⟩
  · intro p hp
    exact ⟨(bounded K).area (shell K).scalar hp ha,(model K).budget (linear K) hp hc⟩
  intro ε he
  obtain ⟨c,hc',h⟩ := perturb (precise K) (same_flux K) he
  exact ⟨c,hc',h,fun _ hp => ⟨h.bounded.area h.lower.scalar hp ha,
    h.higher.1.budget h.linear hp hc⟩⟩

/-- In the weak formulation, the two budgets can use unrelated
endpoints, possibly outside the patch. In the strong formulation
every vertex in the patch works, including after perturbation. -/
theorem inverse_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0))
    (hc : MonotoneOn C (Ici 0)) (hd : MonotoneOn D (Ici 0)) :
    ((∃ S T, Family S T A B C D) ↔ AreaCosts A B ∧ CoversCosts C D) ∧
    ((∃ S T, ScalarShell S ∧ Observed T ∧ Same S T ∧ SameFlux S T ∧
      Vertex.Split S A B ∧ Vertex.Split T C D) ↔ AreaCosts A B ∧ CoversCosts C D) ∧
    (∀ ε > (0:ℝ), (∃ S T, PositivePair S T ε ∧ Fits S T A B C D) ↔
      AreaCosts A B ∧ CoversCosts C D) := by
  have he (h : AreaCosts A B ∧ CoversCosts C D) : ∃ S T, Family S T A B C D := by
    obtain ⟨K⟩ := mollifier_exists
    exact ⟨_,_,realization K h.1 h.2⟩
  have ends {X : Field} {E F : ℝ → ℝ} (h : ∀ p ∈ patch, Budget X p E F) :
      Vertex.Split X E F := by
    refine ⟨_,patch_zero,Vertex.split_of_often ?_ patch_zero⟩
    intro O _ hx hu
    obtain ⟨p,hp⟩ := hx
    exact ⟨p,hp,h p (hu hp)⟩
  have costs {S T : Field} (h : ScalarShell S) (k : Observed T) (hf : Fits S T A B C D) :
      AreaCosts A B ∧ CoversCosts C D :=
    ⟨h.area_of_split (ends (fun p hp => (hf p hp).1)) ha hb,
      k.costs_of_split (ends (fun p hp => (hf p hp).2)) hc hd⟩
  refine ⟨⟨?_,he⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨_,_,h⟩
    exact costs h.base.1.scalar h.base.2.2.1.observed h.fits
  · rintro ⟨_,_,h,h',_,_,h₁,h₂⟩
    exact ⟨h.area_of_split h₁ ha hb,h'.costs_of_split h₂ hc hd⟩
  · intro h
    obtain ⟨_,_,k⟩ := he h
    exact ⟨_,_,k.base.1.scalar,k.base.2.2.1.observed,k.base.2.2.2.2,k.flux,
      ends (fun p hp => (k.fits p hp).1),ends (fun p hp => (k.fits p hp).2)⟩
  intro ε hε
  constructor
  · rintro ⟨_,_,h,hf⟩
    exact costs h.lower.scalar h.higher.1 hf
  intro h
  obtain ⟨_,_,k⟩ := he h
  obtain ⟨_,_,hh,hf⟩ := k.positive ε hε
  exact ⟨_,_,hh,hf⟩

theorem sharp_pair :
    ∃ S T : Field, Family S T (fun _ => 1) (fun u => u^2) (fun u => u) (fun u => u^3) := by
  obtain ⟨K⟩ := mollifier_exists
  exact ⟨_,_,realization K area_scale ⟨1,1,one_pos,one_pos,
    Eventually.of_forall fun _ => by simp⟩⟩

#print axioms bounded
#print axioms companion_value
#print axioms same
#print axioms same_flux
#print axioms Uniform.achronal
#print axioms Uniform.negative_trace
#print axioms unbounded
#print axioms PositivePair.separation
#print axioms perturb
#print axioms realization
#print axioms inverse_iff
#print axioms sharp_pair

end Gravity.Flash.Pulse.Twins
