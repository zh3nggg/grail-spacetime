import Gpt.GravityAuditPulseHigher

/-!
For each n, a pair with exact first separating timelike moment n + 4.
The two growth classes and the null mixed flux comparison remain unchanged.
All fields and all thresholds are fixed before choosing the positive background.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Higher
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open Gravity.QEI.Flux.Virial
open Twins

variable {S T : Field} {o U : Event} {v b : Space} {A B C D : ℝ → ℝ} {n : ℕ}

def low (K : Mollifier) (n : ℕ) : Field :=
  tensor (wave_smooth (raise_smooth n (regular K raw_input)))

def high (K : Mollifier) (n : ℕ) : Field :=
  lift (raise_smooth n (regular K raw_input))

theorem low_eq (K : Mollifier) (n : ℕ) (x y : Event) :
    (fun p => low K n p x y) = raiseBy n (fun p => companion K p x y) :=
  raise_stress n (regular K raw_input) x.2 y.2

theorem high_eq (K : Mollifier) (n : ℕ) (x y : Event) :
    (fun p => high K n p x y) = raiseBy n (fun p => field K p x y) :=
  raise_component n (regular K raw_input) x y

theorem base_low (K : Mollifier) (x y : Event) : Base (fun p => companion K p x y) :=
  ⟨(Twins.shell K).smooth x y,
    ((((packet_avg K).box.jet (0,y.2)).jet (0,x.2)).lin
      (packet_avg K).box.laplacian ⟪x.2,y.2⟫),
    fun _ hv => ((((flat_time K hv).box.jet (0,y.2)).jet (0,x.2)).sub
      (flat_time K hv).box.laplacian ⟪x.2,y.2⟫),
    fun p _ ht _ hj => (four_missing K p ht x y hj).1⟩

theorem base_high (K : Mollifier) (x y : Event) : Base (fun p => field K p x y) :=
  ⟨(model K).smooth x y,field_packet K x y,fun _ hv => (flat_time K hv).component x y,
    fun p _ ht _ hj => (four_missing K p ht x y hj).2⟩

theorem zeros (K : Mollifier) (n : ℕ) (p : Event) (ht : ‖U.2‖ < |U.1|)
    (x y : Event) (j : ℕ) (hj : j < n+4) :
    Twins.measured j (low K n) p U x y = 0 ∧ Twins.measured j (high K n) p U x y = 0 := by
  unfold Twins.measured
  rw [low_eq,high_eq]
  exact ⟨raise_low n (base_low K x y) p ht j hj,raise_low n (base_high K x y) p ht j hj⟩

theorem leading (K : Mollifier) (n : ℕ) (p : Event) :
    Twins.measured (n+4) (low K n) p clock clock clock -
      Twins.measured (n+4) (high K n) p clock clock clock = multiplier n * 960 := by
  have he := fourth_difference K p (U:=clock) (by simp [clock])
  have he' : Twins.measured 4 (companion K) p clock clock clock -
      Twins.measured 4 (field K) p clock clock clock = 960 := by
    refine he.trans ?_
    norm_num [speed,clock,fourthProfile]
  unfold Twins.measured
  rw [low_eq,high_eq,raise_lead n (base_low K clock clock),raise_lead n (base_high K clock clock),
    ← mul_sub]
  exact congrArg (multiplier n * ·) he'

/-- The support and mixed scan statements are used on the entire phase slab.
The patch restriction is imposed only after differentiation. -/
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

private lemma first_light (K : Mollifier) (hv : ‖v‖ = 1) (x y : Event) :
    ∀ b, |⟪b,v⟫| < 1/2 → ∃ R, Silent (fun p => companion K p x y) v b R := by
  intro b hb
  obtain ⟨R,h⟩ := compact_light K hv hb
  exact ⟨R,h x y⟩

private lemma second_light (K : Mollifier) (hv : ‖v‖ = 1) (x y : Event) :
    ∀ b, |⟪b,v⟫| < 1/2 → ∃ R, Silent (fun p => field K p x y) v b R := by
  intro b hb
  obtain ⟨R,h⟩ := light_support K hv hb
  exact ⟨R,h x y⟩

theorem equal_scan (K : Mollifier) (n : ℕ) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2)
    (x : Event) (hx : η (1,v) x = 0) :
    scan (fun p => low K n p (1,v) x) v b =
      scan (fun p => high K n p (1,v) x) v b := by
  have hs := first_light K hv (1,v) x
  have ht := second_light K hv (1,v) x
  obtain ⟨_,ha⟩ := hs _ hb
  obtain ⟨_,hb'⟩ := ht _ hb
  have hp := (base_low K (1,v) x).smooth
  have hq := (base_high K (1,v) x).smooth
  have he (m : ℕ) := rise_equal m hp hq hs ht (fun _ hz => match_scan K hv hz x hx) hb
  rw [low_eq,high_eq,raise_scan n hp ha,raise_scan n hq hb',he n,he (reserve n)]

theorem profile (K : Mollifier) (n : ℕ) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    scan (fun p => high K n p (1,v) (1,v)) v b =
      -64 * (average K n v b + 4 * average K (reserve n) v b) := by
  have hs := second_light K hv (1,v) (1,v)
  obtain ⟨_,ha⟩ := hs _ hb
  have hp := (base_high K (1,v) (1,v)).smooth
  have he (m : ℕ) := rise_scan K m hv hp hs (fun _ hz => light_scan K hv hz) hb
  rw [high_eq,raise_scan n hp ha,he n,he (reserve n)]
  ring

theorem flux (K : Mollifier) (n : ℕ) : SameFlux (low K n) (high K n) := by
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
  rw [equal_scan K n hv (impact_patch hp hv) x hx']

theorem null_upper (K : Mollifier) (n : ℕ) (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|)
    (hp : |⟪base o (speed U),speed U⟫| < 1/2) :
    (∫ t, high K n (ray o U t) U U) ≤ -64 * |U.1| := by
  have ha := abs_pos.mpr hU
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hn,div_self ha.ne']
  let k : Event := (1,speed U)
  have he : U.1 • k = U := by
    apply Prod.ext
    · change U.1 * 1 = U.1
      rw [mul_one]
    exact smul_inv_smul₀ hU _
  have hx (x : Event) : high K n x U U = |U.1|^2 * high K n x k k := by
    calc
      _ = high K n x (U.1 • k) (U.1 • k) := by rw [he]
      _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sq_abs]; ring
  simp_rw [hx]
  rw [integral_const_mul,ray_integral (fun x => high K n x k k) hU,← mul_assoc,
    show |U.1|^2 * |U.1|⁻¹ = |U.1| by rw [sq,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]]
  change |U.1| * scan (fun q => high K n q (1,speed U) (1,speed U))
    (speed U) (base o (speed U)) ≤ _
  rw [profile K n hv hp]
  nlinarith [mul_le_mul_of_nonneg_left (avg_sum K n hv hp) ha.le]


private lemma common_time {P Q : Event → ℝ} (n : ℕ) (h : Base P) (hq : Q = raiseBy n P)
    (p : Event) (ht : ‖U.2‖ < |U.1|) :
    HasCompactSupport (fun t => Q (ray p U t)) ∧ Integrable (fun t => Q (ray p U t)) ∧
    (∫ t, Q (ray p U t)) = 0 := by
  subst Q
  have hc := time_compact (F:=raiseBy n P) p ht (fun _ => (raise_packet n h.packet).off)
  have hi := (raise_smooth n h.smooth).continuous.comp
    (show Continuous (ray p U) by unfold ray; fun_prop)
  refine ⟨hc,hi.integrable_of_hasCompactSupport hc,?_⟩
  simpa only [moment,pow_zero,one_mul] using raise_low n h p ht 0 (by omega)

private lemma common_light {P Q : Event → ℝ} (n : ℕ) (h : Base P) (hq : Q = raiseBy n P)
    (p : Event) (hu : U.1 ≠ 0) (hs : ∃ R, Silent P (speed U) (base p (speed U)) R) :
    HasCompactSupport (fun t => Q (ray p U t)) ∧ Integrable (fun t => Q (ray p U t)) := by
  subst Q
  obtain ⟨_,h₀⟩ := hs
  have hc := ray_support hu (raise_silent n h₀)
  have hi := (raise_smooth n h.smooth).continuous.comp
    (show Continuous (ray p U) by unfold ray; fun_prop)
  exact ⟨hc,hi.integrable_of_hasCompactSupport hc⟩

theorem upper (K : Mollifier) (n : ℕ) : Model (high K n) := by
  have h := raise_smooth n (regular K raw_input)
  have hs := raise_packet n (packet_avg K)
  refine ⟨component_smooth h,fun p x y => congrFun (component_symm h x y) p,
    conserved h,trace h,fun _ hp x y => (hs.component x y).off hp,?_,?_⟩
  · intro p U ht x y
    exact common_time n (base_high K x y) (high_eq K n x y) p ht
  intro p hp U hu hn
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hn,div_self (abs_pos.mpr hu).ne']
  have hb := impact_patch hp hv
  exact ⟨fun x y => common_light n (base_high K x y) (high_eq K n x y) p hu
    (second_light K hv x y _ hb),null_upper K n hu hn hb⟩

theorem same_null (K : Mollifier) (n : ℕ) (hp : o ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) :
    scanAlong (low K n) o U U U = scanAlong (high K n) o U U U := by
  apply flux K n o hp U hu hn U
  rw [η,real_inner_self_eq_norm_sq,hn,sq_abs]
  ring

theorem lower (K : Mollifier) (n : ℕ) : ShellModel (low K n) := by
  have h := wave_smooth (raise_smooth n (regular K raw_input))
  have hs := (raise_packet n (packet_avg K)).box
  refine ⟨fun x y => stress_smooth h x.2 y.2,
    fun p x y => congrFun (stress_symm h x.2 y.2) p,
    conservation h,fun _ hp x y =>
      (((hs.jet (0,y.2)).jet (0,x.2)).lin hs.laplacian ⟪x.2,y.2⟫).off hp,?_,?_⟩
  · intro p U ht x y
    exact common_time n (base_low K x y) (low_eq K n x y) p ht
  intro p hp U hu hn
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hn,div_self (abs_pos.mpr hu).ne']
  have hb := impact_patch hp hv
  exact ⟨fun x y => common_light n (base_low K x y) (low_eq K n x y) p hu
    (first_light K hv x y _ hb),(same_null K n hp hu hn).le.trans
      (((upper K n).shell.light p hp U hu hn).2)⟩

theorem paired (K : Mollifier) (n : ℕ) : Precise (low K n) (high K n) := by
  have h := raise_smooth n (regular K raw_input)
  have hs := raise_packet n (packet_avg K)
  have h₀ := lower K n
  have h₁ := upper K n
  refine ⟨h₀,fun x y => Front.stress_bound hs h x.2 y.2,h₁,
    fun x y => (hs.component x y).linear,?_,fun _ hp _ hu hn => same_null K n hp hu hn⟩
  intro p U ht x y
  exact ((h₀.time p U ht x y).2.2).trans (h₁.time p U ht x y).2.2.symm

/-- All components on all timelike lines agree up to the stated order.
At the first separating order the rest ray with the given probes works at every base point. -/
structure FirstAt (S T : Field) (n : ℕ) : Prop where
  agree : ∀ p U : Event, ‖U.2‖ < |U.1| → ∀ x y, ∀ j < n+4,
    Twins.measured j S p U x y = Twins.measured j T p U x y
  gap : ∀ p, Twins.measured (n+4) S p clock clock clock -
      Twins.measured (n+4) T p clock clock clock = multiplier n * 960

theorem first (K : Mollifier) (n : ℕ) : FirstAt (low K n) (high K n) n :=
  ⟨fun p _ ht x y j hj => (zeros K n p ht x y j hj).1.trans (zeros K n p ht x y j hj).2.symm,
    leading K n⟩

theorem FirstAt.distinct (h : FirstAt S T n) : S ≠ T := by
  intro he
  have hg := h.gap 0
  rw [he,sub_self] at hg
  exact (mul_pos (multiplier_pos n) (by norm_num : (0:ℝ) < 960)).ne hg

theorem shifted_difference (h : ShellModel S) (k : ShellModel T) (c : ℝ)
    (p : Event) (ht : ‖U.2‖ < |U.1|) (x y : Event) (j : ℕ) :
    Twins.measured j (augmented S c) p U x y - Twins.measured j (augmented T c) p U x y =
      Twins.measured j S p U x y - Twins.measured j T p U x y := by
  have hc : Continuous (ray p U) := by unfold ray; fun_prop
  have hi := int_mul j (f:=fun t => S (ray p U t) x y)
    ((h.smooth x y).continuous.comp hc) (h.time p U ht x y).1
  have hj := int_mul j (f:=fun t => T (ray p U t) x y)
    ((k.smooth x y).continuous.comp hc) (k.time p U ht x y).1
  have hk := (int_mul j (f:=fun t => Dust.field (ray p U t) x y)
    ((Dust.smooth x y).continuous.comp hc) (Dust.time_compact p ht x y)).const_mul c
  simp only [Twins.measured,moment,augmented_apply,mul_add,mul_left_comm _ c]
  rw [integral_add hi hk,integral_add hj hk,add_sub_add_right_eq_sub]

theorem FirstAt.add (h : FirstAt S T n) (hs : ShellModel S) (ht : ShellModel T) (c : ℝ) :
    FirstAt (augmented S c) (augmented T c) n := by
  constructor
  · intro p U hu x y j hj
    rw [← sub_eq_zero,shifted_difference hs ht c p hu,h.agree p U hu x y j hj,sub_self]
  intro p
  rw [shifted_difference hs ht c p (by simp [clock]),h.gap]

theorem family (K : Mollifier) (n : ℕ) (ha : AreaCosts A B) (hc : CoversCosts C D) :
    Family (low K n) (high K n) A B C D := by
  have h := paired K n
  have hu := h.2.2.1
  have hl := h.2.2.2.1
  refine ⟨h,flux K n,fun _ hp => hu.exact_cost hl hp,?_,?_⟩
  · intro p hp
    exact ⟨h.2.1.area h.1.scalar hp ha,hu.budget hl hp hc⟩
  intro ε he
  obtain ⟨c,hc',h'⟩ := perturb h (flux K n) he
  exact ⟨c,hc',h',fun _ hp => ⟨h'.bounded.area h'.lower.scalar hp ha,
    h'.higher.1.budget h'.linear hp hc⟩⟩

theorem ladder_iff (n : ℕ) (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0))
    (hc : MonotoneOn C (Ici 0)) (hd : MonotoneOn D (Ici 0)) :
    ((∃ S T, Family S T A B C D ∧ FirstAt S T n) ↔ AreaCosts A B ∧ CoversCosts C D) ∧
    (∀ ε > (0:ℝ), (∃ S T, PositivePair S T ε ∧ Fits S T A B C D ∧ FirstAt S T n) ↔
      AreaCosts A B ∧ CoversCosts C D) := by
  have h := inverse_iff ha hb hc hd
  have get (hz : AreaCosts A B ∧ CoversCosts C D) : ∃ S T, Family S T A B C D ∧ FirstAt S T n := by
    obtain ⟨K⟩ := mollifier_exists
    exact ⟨_,_,family K n hz.1 hz.2,first K n⟩
  refine ⟨⟨?_,get⟩,?_⟩
  · rintro ⟨_,_,h₀,_⟩
    exact h.1.mp ⟨_,_,h₀⟩
  intro ε he
  constructor
  · rintro ⟨_,_,h₀,h₁,_⟩
    exact (h.2.2 ε he).mp ⟨_,_,h₀,h₁⟩
  intro hz
  obtain ⟨_,_,hf,hs⟩ := get hz
  obtain ⟨c,_,hp,hh⟩ := hf.positive ε he
  exact ⟨_,_,hp,hh,hs.add hf.base.1 hf.base.2.2.1.shell c⟩

theorem sharp_ladder (n : ℕ) :
    ∃ S T, Family S T (fun _ => 1) (fun u => u^2) (fun u => u) (fun u => u^3) ∧ FirstAt S T n := by
  obtain ⟨K⟩ := mollifier_exists
  exact ⟨_,_,family K n ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ => by simp⟩
    ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ => by simp⟩,first K n⟩

#print axioms zeros
#print axioms leading
#print axioms equal_scan
#print axioms profile
#print axioms flux
#print axioms null_upper
#print axioms upper
#print axioms lower
#print axioms paired
#print axioms first
#print axioms FirstAt.distinct
#print axioms FirstAt.add
#print axioms family
#print axioms ladder_iff
#print axioms sharp_ladder

end Gravity.Flash.Pulse.Higher
