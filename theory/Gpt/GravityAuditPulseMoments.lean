import Mathlib.Analysis.InnerProductSpace.Calculus
import Gpt.GravityAuditPulseProbe

/-!
Sharp timelike moment order. Differentiating a full ray integral with
respect to its tangent inserts a factor t. Every strictly timelike
direction has a uniform cutoff in a neighborhood. No cutoff uniform
near the null cone is assumed.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Twins
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {F G : Event → ℝ} {U X Y p : Event} {i j k : ℕ} {a v : Space}

def moment (j : ℕ) (F : Event → ℝ) (p U : Event) : ℝ :=
  ∫ t : ℝ, t^j * F (ray p U t)

def measured (j : ℕ) (S : Field) (p U X Y : Event) : ℝ :=
  moment j (fun o => S o X Y) p U

private def limitTime (p U : Event) := (3/2 + |p.1| + ‖p.2‖)/(|U.1|-‖U.2‖)

private lemma cutoff (p : Event) (ht : ‖U.2‖ < |U.1|) {t : ℝ}
    (h : ray p U t ∈ Gravity.Flash.shell) : |t| ≤ limitTime p U := by
  change abs (‖p.2+t • U.2‖ - |p.1+t*U.1|) ≤ 3/2 at h
  have ha := abs_sub (p.1+t*U.1) p.1
  rw [add_sub_cancel_left,abs_mul] at ha
  have hb := norm_add_le p.2 (t • U.2)
  rw [norm_smul,Real.norm_eq_abs] at hb
  rw [limitTime,le_div_iff₀ (sub_pos.mpr ht)]
  linarith [(abs_le.mp h).1]

theorem time_compact (p : Event) (ht : ‖U.2‖ < |U.1|)
    (h : ∀ o, o ∉ Gravity.Flash.shell → F o = 0) :
    HasCompactSupport (fun t => F (ray p U t)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=-limitTime p U) (b:=limitTime p U))
  intro t hh
  exact abs_le.mp (cutoff p ht (by_contra fun he => hh (h _ he)))

private lemma at_cut (j : ℕ) (h : Packet F) (p : Event) (ht : ‖U.2‖ < |U.1|)
    {R : ℝ} (hr : limitTime p U ≤ R) :
    (∫ t in Icc (-R) R, t^j * F (ray p U t)) = moment j F p U := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t he
  exact mul_eq_zero_of_right _ (h.off fun hh => he (abs_le.mp ((cutoff p ht hh).trans hr)))

theorem moment_deriv (j : ℕ) (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (p : Event) (ht : ‖U.2‖ < |U.1|) (X : Event) :
    HasDerivAt (fun s : ℝ => moment j F p (U+s • X))
      (moment (j+1) (d X F) p U) 0 := by
  let L (s : ℝ) (t : ℝ) := ray p (U+s • X) t
  let H (s t : ℝ) := t^j*F (L s t)
  let G (s t : ℝ) := t^(j+1)*d X F (L s t)
  have hc : Continuous (Function.uncurry L) := by
    unfold Function.uncurry L ray
    fun_prop
  have hh : Continuous (Function.uncurry H) :=
    (continuous_snd.pow j).mul (hf.continuous.comp hc)
  have hg : Continuous (Function.uncurry G) :=
    (continuous_snd.pow (j+1)).mul ((d_smooth hf X).continuous.comp hc)
  have hd (s t : ℝ) : HasDerivAt (fun r => H r t) (G s t) s := by
    have hl : HasDerivAt (fun r : ℝ => L r t) (t • X) s := by
      have hx : (fun r : ℝ => L r t) = (fun r : ℝ => ray p U t+r • (t • X)) := by
        funext r
        simp only [L,ray,smul_add,add_assoc,smul_comm t r]
      rw [hx]
      simpa using (((hasDerivAt_id' s).smul_const (t • X)).const_add (ray p U t))
    have hw := (hf.differentiable (by simp) (L s t)).hasFDerivAt.comp_hasDerivAt s hl
    simpa only [H,G,d,pow_succ,mul_assoc,map_smul,smul_eq_mul] using! hw.const_mul (t^j)
  let R := limitTime p U + 1
  have hm : ∀ᶠ s : ℝ in 𝓝 0,
      ‖(U+s • X).2‖ < |(U+s • X).1| ∧ limitTime p (U+s • X) ≤ R := by
    have ha : ContinuousAt (fun s : ℝ => limitTime p (U+s • X)) 0 := by
      unfold limitTime
      have hc : Continuous (fun s : ℝ => |(U+s • X).1|-‖(U+s • X).2‖) := by fun_prop
      have hz : |(U+(0:ℝ) • X).1|-‖(U+(0:ℝ) • X).2‖ ≠ 0 :=
        by simpa only [zero_smul,add_zero] using (sub_pos.mpr ht).ne'
      exact ContinuousAt.div (f:=fun _ : ℝ => 3/2+|p.1|+‖p.2‖)
        (g:=fun s => |(U+s • X).1|-‖(U+s • X).2‖) continuousAt_const hc.continuousAt hz
    have hb : ∀ᶠ s : ℝ in 𝓝 0, ‖(U+s • X).2‖ < |(U+s • X).1| :=
      (isOpen_lt (show Continuous (fun s : ℝ => ‖(U+s • X).2‖) by fun_prop)
        (show Continuous (fun s : ℝ => |(U+s • X).1|) by fun_prop)).eventually_mem
        (by simpa using ht)
    exact hb.and (ha.eventually (gt_mem_nhds (show limitTime p (U+(0:ℝ) • X) < R by
      simp [R])) |>.mono fun _ he => le_of_lt he)
  have hz : (fun s : ℝ => moment j F p (U+s • X)) =ᶠ[𝓝 0]
      (fun r => ∫ t in Icc (-R) R, H r t) :=
    hm.mono fun _ he => (at_cut j h p he.1 he.2).symm
  have hx := (finite_deriv hh hg hd 0 R).congr_of_eventuallyEq hz
  have hy : (∫ t in Icc (-R) R, G 0 t) = moment (j+1) (d X F) p U := by
    simp only [G,L,zero_smul,add_zero]
    exact at_cut _ (h.jet X) p ht (by unfold R; linarith)
  rwa [hy] at hx

lemma int_mul {f : ℝ → ℝ} (j : ℕ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun t : ℝ => t^j * f t) :=
  ((continuous_id.pow j).mul hf).integrable_of_hasCompactSupport hs.mul_left

lemma int_moment (j : ℕ) (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (p : Event) (ht : ‖U.2‖ < |U.1|) :
    Integrable (fun t : ℝ => t^j * F (ray p U t)) :=
  int_mul j (hf.continuous.comp (show Continuous (ray p U) by unfold ray; fun_prop))
    (time_compact p ht fun _ => h.off)

lemma moment_lap (j : ℕ) (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (p : Event) (ht : ‖U.2‖ < |U.1|) :
    moment j (lap F) p U =
    ∑ i, moment j (spatial (axes i) (axes i) F) p U := by
  simp only [moment,lap,Finset.mul_sum]
  exact integral_finsetSum _ (fun i _ =>
    int_moment _ ((h.jet (0,axes i)).jet (0,axes i)) (spatial_smooth hf _ _) p ht)

private structure Low (k : ℕ) (F : Event → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  packet : Packet F
  flat : ∀ v : Space, ‖v‖ < 1 → Flat v 0 F
  low : ∀ p U : Event, ‖U.2‖ < |U.1| → ∀ j ≤ k, moment j F p U = 0

private lemma flat_zero (h : ∀ v : Space, ‖v‖ < 1 → Flat v 0 F)
    (p : Event) (ht : ‖U.2‖ < |U.1|) : moment 0 F p U = 0 := by
  have h₀ : 0 < |U.1| := (norm_nonneg _).trans_lt ht
  have hv : ‖speed U‖ < 1 := by rw [speed_eq,div_lt_one h₀]; exact ht
  simp only [moment,pow_zero,one_mul,ray_integral F (abs_pos.mp h₀),(h _ hv).value,mul_zero]

private lemma low_first (K : Mollifier) (X : Event) :
    Low 0 (d X (K.avg (weighted raw))) := by
  have hs (v : Space) (hv : ‖v‖ < 1) := (flat_time K hv).jet X
  refine ⟨d_smooth (regular K raw_input) _,(packet_avg K).jet X,hs,?_⟩
  intro p U ht j hj
  rw [Nat.eq_zero_of_le_zero hj]
  exact flat_zero hs p ht

private lemma Low.jet (h : Low k F) (X : Event) : Low (k+1) (d X F) := by
  have hs (v : Space) (hv : ‖v‖ < 1) := (h.flat _ hv).jet X
  refine ⟨d_smooth h.smooth _,h.packet.jet X,hs,?_⟩
  intro p U ht j hj
  cases j with
  | zero => exact flat_zero hs p ht
  | succ j =>
    have he : (fun s : ℝ => moment j F p (U+s • X)) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
      have hc : Continuous (fun s : ℝ => U+s • X) := by fun_prop
      have hs : IsOpen {V : Event | ‖V.2‖ < |V.1|} :=
        isOpen_lt continuous_snd.norm continuous_fst.abs
      filter_upwards [((hs.preimage hc).eventually_mem (x:=0) (by simpa using ht))] with s h₀
      exact h.low p (U+s • X) h₀ _ (Nat.le_of_succ_le_succ hj)
    exact (moment_deriv j h.packet h.smooth p ht X).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

private lemma Low.lin (h : Low k F) (g : Low k G) (c : ℝ) :
    Low k (fun p => F p - c * G p) := by
  refine ⟨h.smooth.sub (contDiff_const.mul g.smooth),h.packet.lin g.packet c,
    fun v hv => (h.flat v hv).sub (g.flat v hv) c,?_⟩
  intro p U ht j hj
  simp only [moment,mul_sub,mul_left_comm _ c]
  rw [integral_sub (int_moment j h.packet h.smooth p ht)
    ((int_moment j g.packet g.smooth p ht).const_mul c),integral_const_mul]
  change moment j F p U - c*moment j G p U = _
  rw [h.low p U ht _ hj,g.low p U ht _ hj,mul_zero,sub_zero]

private lemma low_lap (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (hf₀ : ∀ v : Space, ‖v‖ < 1 → ∃ m, Flat v m F)
    (hd : ∀ x : Event, Low k (d x F)) : Low (k+1) (lap F) := by
  refine ⟨lap_smooth hf,h.laplacian,fun v hv => (hf₀ v hv).choose_spec.laplacian,?_⟩
  intro p U ht j hj
  rw [moment_lap _ h hf p ht]
  exact Finset.sum_eq_zero fun i _ =>
    ((hd (0,axes i)).jet (0,axes i)).low p U ht j hj

private lemma low_wave (h : Low (k+1) (lap F)) (hd : ∀ x : Event, Low k (d x F)) :
    Low (k+1) (wave F) := by
  simpa only [one_mul] using! h.lin ((hd clock).jet clock) 1

private lemma Low.laplacian (h : Low k F) : Low (k+2) (lap F) :=
  low_lap h.packet h.smooth (fun v hv => ⟨0,h.flat v hv⟩) h.jet

private lemma Low.box (h : Low k F) : Low (k+2) (wave F) :=
  low_wave h.laplacian h.jet

/-- All timelike moments up to and including degree three vanish componentwise
for both base fields, even when the vertex is outside the observation patch. -/
theorem four_missing (K : Mollifier) (p : Event) (ht : ‖U.2‖ < |U.1|)
    (X Y : Event) {j : ℕ} (hj : j ≤ 3) :
    measured j (companion K) p U X Y = 0 ∧ measured j (field K) p U X Y = 0 := by
  have hl := low_lap (packet_avg K) (regular K raw_input)
    (fun _ hv => ⟨_,flat_time K hv⟩) (low_first K)
  have hw := low_wave hl (low_first K)
  have hs := ((hw.jet (0,Y.2)).jet (0,X.2)).lin hw.laplacian ⟪X.2,Y.2⟫
  have hc := ((hl.jet Y).jet X).lin hl.box (η X Y)
  exact ⟨hs.low p U ht _ hj,(hs.lin hc (2/3)).low p U ht _ hj⟩

private lemma radial_dir (j : ℕ) (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (p : Event) (hv : ‖v‖ < 1) (a : Space) :
    HasDerivAt (fun s : ℝ => moment j F p (1,v+s • a))
      (moment (j+1) (d (0,a) F) p (1,v)) 0 := by
  have ht : ‖((1,v):Event).2‖ < |((1,v):Event).1| := by
    change ‖v‖ < |(1:ℝ)|
    rwa [abs_one]
  have H (s : ℝ) : ((1,v):Event)+s • ((0,a):Event) = (1,v+s • a) := by
    apply Prod.ext
    · change 1+s*0 = (1:ℝ)
      ring
    rfl
  simpa only [H] using moment_deriv j h hf p ht (0,a)

set_option maxHeartbeats 650000 in
private lemma radial_first {f f' : ℝ → ℝ} (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (hp : ∀ v : Space, ‖v‖ < 1 → moment j F p (1,v) = f (‖v‖^2))
    (hr : ∀ z : ℝ, z < 1 → HasDerivAt f (f' z) z)
    (hv : ‖v‖ < 1) (a : Space) :
    moment (j+1) (d (0,a) F) p (1,v) = f' (‖v‖^2) * (2 * ⟪v,a⟫) := by
  have he : (fun s : ℝ => moment j F p (1,v+s • a)) =ᶠ[𝓝 0]
      (fun s => f (‖v+s • a‖^2)) := by
    have hc : Continuous (fun s : ℝ => ‖v+s • a‖) := by fun_prop
    have ho : ∀ᶠ s in 𝓝 (0:ℝ), ‖v+s • a‖ < 1 :=
      hc.continuousAt.eventually (gt_mem_nhds (show ‖v+(0:ℝ) • a‖ < 1 by simpa using hv))
    filter_upwards [ho] with s hs
    exact hp (v+s • a) hs
  apply (radial_dir j h hf p hv a).unique
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hd : HasDerivAt (fun s : ℝ => v+s • a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add v)
  have he' : HasDerivAt f (f' (‖v‖^2)) (‖v+(0:ℝ) • a‖^2) := by
    rw [zero_smul,add_zero]
    exact hr _ (by nlinarith [norm_nonneg v])
  simpa only [zero_smul,add_zero,Function.comp_def] using! he'.comp 0 hd.norm_sq

set_option maxHeartbeats 650000 in
private lemma radial_second {f f' f'' : ℝ → ℝ} (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (hp : ∀ v : Space, ‖v‖ < 1 → moment j F p (1,v) = f (‖v‖^2))
    (hr : ∀ z : ℝ, z < 1 → HasDerivAt f (f' z) z)
    (hs : ∀ z : ℝ, z < 1 → HasDerivAt f' (f'' z) z)
    (hv : ‖v‖ < 1) (a : Space) :
    moment (j+2) (spatial a a F) p (1,v) =
      2 * f' (‖v‖^2) * ‖a‖^2 + 4 * f'' (‖v‖^2) * ⟪v,a⟫^2 := by
  have he : (fun s : ℝ => moment (j+1) (d (0,a) F) p (1,v+s • a)) =ᶠ[𝓝 0]
      (fun s => f' (‖v+s • a‖^2) * (2 * ⟪v+s • a,a⟫)) := by
    have hc : Continuous (fun s : ℝ => ‖v+s • a‖) := by fun_prop
    have ho : ∀ᶠ s in 𝓝 (0:ℝ), ‖v+s • a‖ < 1 :=
      hc.continuousAt.eventually (gt_mem_nhds (show ‖v+(0:ℝ) • a‖ < 1 by simpa using hv))
    filter_upwards [ho] with s hv'
    exact radial_first h hf hp hr (v:=v+s • a) hv' a
  change moment (j+1+1) (d (0,a) (d (0,a) F)) p (1,v) = _
  apply (radial_dir (j+1) (h.jet (0,a)) (d_smooth hf _) p hv a).unique
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hd : HasDerivAt (fun s : ℝ => v+s • a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add v)
  have he' : HasDerivAt f' (f'' (‖v‖^2)) (‖v+(0:ℝ) • a‖^2) := by
    rw [zero_smul,add_zero]
    exact hs _ (by nlinarith [norm_nonneg v])
  have hm := (he'.comp 0 hd.norm_sq).mul ((hd.inner ℝ (hasDerivAt_const _ a)).const_mul 2)
  simp only [Function.comp_def,zero_smul,add_zero,inner_zero_right,zero_add,
    real_inner_self_eq_norm_sq] at hm
  convert hm using 1
  ring

private lemma radial_lap {f f' f'' : ℝ → ℝ} (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (hp : ∀ v : Space, ‖v‖ < 1 → moment j F p (1,v) = f (‖v‖^2))
    (hr : ∀ z : ℝ, z < 1 → HasDerivAt f (f' z) z)
    (hs : ∀ z : ℝ, z < 1 → HasDerivAt f' (f'' z) z)
    (hv : ‖v‖ < 1) :
    moment (j+2) (lap F) p (1,v) = 6 * f' (‖v‖^2) + 4 * f'' (‖v‖^2) * ‖v‖^2 := by
  have ht : ‖((1,v):Event).2‖ < |((1,v):Event).1| := by simpa only [abs_one] using hv
  rw [moment_lap _ h hf p ht]
  have hw : ∑ i : Fin 3, ⟪v,axes i⟫^2 = ‖v‖^2 := by
    calc
      _ = ∑ i : Fin 3, ⟪v,axes i⟫ * ⟪axes i,v⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm v (axes i),pow_two]
      _ = _ := by rw [axes.sum_inner_mul_inner,real_inner_self_eq_norm_sq]
  simp only [radial_second h hf hp hr hs hv,axes.orthonormal.1,one_pow,mul_one,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,hw]
  norm_num
  ring

private def r₀ (s : ℝ) := timeValue (1-s)
private def r₁ (s : ℝ) := 4*(5+3*s)/(3*(1-s)^3)
private def r₂ (s : ℝ) := 8*(3+s)/(1-s)^4
private def q₀ (s : ℝ) := 8*(5+10*s+s^2)/(1-s)^4
private def q₁ (s : ℝ) := 16*(15+16*s+s^2)/(1-s)^5
private def q₂ (s : ℝ) := 16*(91+66*s+3*s^2)/(1-s)^6

private lemma r₀_deriv (s : ℝ) (hs : s < 1) : HasDerivAt r₀ (r₁ s) s := by
  have hn := (sub_pos.mpr hs).ne'
  have h := (hasDerivAt_id' s).const_sub 1
  unfold r₀ r₁ timeValue
  convert ((hasDerivAt_const s (-4:ℝ)).div h hn).add
    ((hasDerivAt_const s (16:ℝ)).div ((h.pow 2).const_mul 3) (by dsimp; positivity)) using 1
  dsimp
  field_simp
  ring

private lemma r₁_deriv (s : ℝ) (hs : s < 1) : HasDerivAt r₁ (r₂ s) s := by
  have hn := (sub_pos.mpr hs).ne'
  have h := hasDerivAt_id' s
  unfold r₁ r₂
  convert ((((h.const_mul 3).const_add 5).const_mul 4).div
    (((h.const_sub 1).pow 3).const_mul 3) (by dsimp; positivity)) using 1
  dsimp
  field_simp
  ring

private lemma q₀_deriv (s : ℝ) (hs : s < 1) : HasDerivAt q₀ (q₁ s) s := by
  have hn := (sub_pos.mpr hs).ne'
  have h := hasDerivAt_id' s
  unfold q₀ q₁
  convert (((((h.const_mul 10).const_add 5).add (h.pow 2)).const_mul 8).div
    ((h.const_sub 1).pow 4) (by dsimp; positivity)) using 1
  dsimp
  field_simp
  ring

private lemma q₁_deriv (s : ℝ) (hs : s < 1) : HasDerivAt q₁ (q₂ s) s := by
  have hn := (sub_pos.mpr hs).ne'
  have h := hasDerivAt_id' s
  unfold q₁ q₂
  convert (((((h.const_mul 16).const_add 15).add (h.pow 2)).const_mul 16).div
    ((h.const_sub 1).pow 5) (by dsimp; positivity)) using 1
  dsimp
  field_simp
  ring

/-- Fourth moment of the fixed time-time component at unit time speed. -/
def fourthProfile (z : ℝ) :=
  (2/3) * ((1440+5920*z+2784*z^2+96*z^3)/(1-z)^6)

theorem fourth_lower {z : ℝ} (h : 0 ≤ z) (hu : z < 1) :
    960 ≤ fourthProfile z := by
  have ha := sub_pos.mpr hu
  have hb : (1-z)^6 ≤ 1 := pow_le_one₀ ha.le (by linarith)
  unfold fourthProfile
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hb,h,sq_nonneg z,pow_nonneg h 3]

private lemma radial_base (K : Mollifier) (p : Event) (v : Space) (hv : ‖v‖ < 1) :
    moment 2 (lap (K.avg (weighted raw))) p (1,v) = q₀ (‖v‖^2) := by
  let F := K.avg (weighted raw)
  have hf : ContDiff ℝ ∞ F := regular K raw_input
  have hr (v : Space) (h : ‖v‖ < 1) : moment 0 F p (1,v) = r₀ (‖v‖^2) := by
    have hu : ((1,v):Event).1 ≠ 0 := one_ne_zero
    simp only [moment,pow_zero,one_mul,ray_integral F hu]
    simp [F,speed,time_scan K h,r₀]
  have hq (v : Space) (h : ‖v‖ < 1) : moment 2 (lap F) p (1,v) = q₀ (‖v‖^2) := by
    have hl := radial_lap (packet_avg K) hf hr r₀_deriv r₁_deriv h
    change moment 2 (lap F) p (1,v) = _ at hl
    have hn : 0 < 1-‖v‖^2 := by nlinarith [norm_nonneg v]
    rw [hl,r₁,r₂,q₀]
    field_simp
    ring
  exact hq v hv

private lemma bi_lap (K : Mollifier) (p : Event) (hv : ‖v‖ < 1) :
    (2/3) * moment 4 (lap (lap (K.avg (weighted raw)))) p (1,v) =
      fourthProfile (‖v‖^2) := by
  have hf := regular K raw_input
  have hq := radial_base K p
  have h₄ := radial_lap (packet_avg K).laplacian (lap_smooth hf) hq q₀_deriv q₁_deriv hv
  change moment 4 (lap (lap (K.avg (weighted raw)))) p (1,v) = _ at h₄
  have hn : 0 < 1-‖v‖^2 := by nlinarith [norm_nonneg v]
  rw [h₄,q₁,q₂,fourthProfile]
  field_simp
  ring

private lemma fourth_unit (K : Mollifier) (p : Event) (hv : ‖v‖ < 1) :
    measured 4 (companion K) p (1,v) clock clock -
      measured 4 (field K) p (1,v) clock clock = fourthProfile (‖v‖^2) := by
  have hs : (fun q => companion K q clock clock) = (fun _ => 0) := by
    funext q
    change stress (wave (K.avg (weighted raw))) 0 0 q = 0
    simp [stress,spatial,grad,show ((0,0):Event) = 0 from rfl]
  have ht : (fun q => field K q clock clock) =
      fun q => -(2/3) * lap (lap (K.avg (weighted raw))) q := by
    funext q
    change companion K q clock clock - (2/3) *
      correction (lap (K.avg (weighted raw))) clock clock q = _
    have he : η clock clock = -1 := by simp [clock,η]
    rw [show companion K q clock clock = 0 from congrFun hs q,
      correction,he,wave]
    ring
  rw [measured,measured,hs,ht,← bi_lap K p hv]
  simp only [moment,mul_zero,integral_zero,zero_sub,mul_left_comm _ (-(2/3:ℝ)),integral_const_mul]
  ring

private lemma measured_scale (S : Field) (p X Y : Event) (hu : U.1 ≠ 0) :
    measured 4 S p U X Y = |U.1|⁻¹^5 * measured 4 S p (1,speed U) X Y := by
  have he : U.1 • ((1,speed U):Event) = U := by
    apply Prod.ext
    · change U.1 * 1 = U.1
      rw [mul_one]
    exact smul_inv_smul₀ hu _
  let f (s : ℝ) := s^4 * S (ray p (1,speed U) s) X Y
  have hh (t : ℝ) : t^4 * S (ray p U t) X Y = |U.1|⁻¹^4 * f (U.1*t) := by
    unfold f
    rw [ray,ray,mul_comm U.1 t,mul_smul,he,mul_pow,← mul_assoc,← mul_assoc,mul_right_comm (|U.1|⁻¹^4),
      ← mul_pow]
    have ha : (|U.1|⁻¹ * U.1)^4 = 1 := by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,mul_pow,inv_pow,sq_abs,
        inv_mul_cancel₀ (pow_ne_zero _ hu),one_pow]
    rw [ha,one_mul]
  unfold measured moment
  simp_rw [hh]
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,← mul_assoc,
    ← pow_succ]

theorem fourth_difference (K : Mollifier) (p : Event) (ht : ‖U.2‖ < |U.1|) :
    measured 4 (companion K) p U clock clock - measured 4 (field K) p U clock clock =
      |U.1|⁻¹^5 * fourthProfile (‖speed U‖^2) := by
  have ha := (norm_nonneg _).trans_lt ht
  have hv : ‖speed U‖ < 1 := by rw [speed_eq,div_lt_one ha]; exact ht
  rw [measured_scale _ _ _ _ (abs_pos.mp ha),measured_scale (field K) _ _ _ (abs_pos.mp ha),
    ← mul_sub,fourth_unit K p hv]


/-- A common smooth perturbation cancels at every finite moment for which
the three ray restrictions have compact support. -/
theorem augmented_moment (K : Mollifier) (c : ℝ) (p U X Y : Event) (j : ℕ)
    (hs : HasCompactSupport (fun t => companion K (ray p U t) X Y))
    (ht : HasCompactSupport (fun t => field K (ray p U t) X Y))
    (hd : HasCompactSupport (fun t => Dust.field (ray p U t) X Y)) :
    measured j (augmented (companion K) c) p U X Y - measured j (augmented (field K) c) p U X Y =
      measured j (companion K) p U X Y - measured j (field K) p U X Y := by
  have hc : Continuous (ray p U) := by unfold ray; fun_prop
  have hi := int_mul j (f:=fun t => companion K (ray p U t) X Y)
    (((shell K).smooth X Y).continuous.comp hc) hs
  have hj := int_mul j (f:=fun t => field K (ray p U t) X Y)
    (((model K).smooth X Y).continuous.comp hc) ht
  have hk := (int_mul j (f:=fun t => Dust.field (ray p U t) X Y)
    ((Dust.smooth X Y).continuous.comp hc) hd).const_mul c
  simp only [measured,moment,augmented_apply,mul_add,mul_left_comm _ c]
  rw [integral_add hi hk,integral_add hj hk,add_sub_add_right_eq_sub]

theorem time_perturbed (K : Mollifier) (c : ℝ) (p : Event) (ht : ‖U.2‖ < |U.1|)
    (X Y : Event) (j : ℕ) :
    measured j (augmented (companion K) c) p U X Y - measured j (augmented (field K) c) p U X Y =
      measured j (companion K) p U X Y - measured j (field K) p U X Y :=
  augmented_moment K c p U X Y j ((shell K).time p U ht X Y).1 ((model K).time p U ht X Y).1
    (Dust.time_compact p ht X Y)

theorem null_perturbed (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (X Y : Event) (j : ℕ) :
    measured j (augmented (companion K) c) p U X Y - measured j (augmented (field K) c) p U X Y =
      measured j (companion K) p U X Y - measured j (field K) p U X Y :=
  augmented_moment K c p U X Y j (((shell K).light p hp U hU hn).1 X Y).1
    (((model K).light p hp U hU hn).1 X Y).1 (Dust.light_compact hp hU hn X Y)

/-- Integration by parts with any nonzero-degree time weight. Only the
two stated ray restrictions need compact support. -/
theorem moment_tangent (j : ℕ) (h : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport (fun t => F (ray p U t)))
    (hd : HasCompactSupport (fun t => d U F (ray p U t))) :
    moment (j+1) (d U F) p U = -((j:ℝ)+1) * moment j F p U := by
  let a := (j:ℝ)+1
  have he (t : ℝ) : HasDerivAt (fun s : ℝ => s^(j+1) * F (ray p U s))
      (a * (t^j * F (ray p U t)) + t^(j+1) * d U F (ray p U t)) t := by
    simpa only [a,ray,mul_one,Nat.cast_succ,Nat.add_sub_cancel,mul_assoc]
      using! ((hasDerivAt_id' t).pow (j+1)).mul (ray_deriv h p U t)
  have hr : Continuous (ray p U) := by unfold ray; fun_prop
  have hi (k : ℕ) := int_mul k (f:=fun t => F (ray p U t)) (h.continuous.comp hr) hc
  have hj := int_mul (j+1) (f:=fun t => d U F (ray p U t))
    ((d_smooth h U).continuous.comp hr) hd
  have hx := integral_eq_zero_of_hasDerivAt_of_integrable he (((hi j).const_mul a).add hj)
    (hi (j+1))
  rw [integral_add ((hi j).const_mul a) hj,integral_const_mul] at hx
  change ((j:ℝ)+1)* moment j F p U + moment (j+1) (d U F) p U = 0 at hx
  linarith

theorem moment_lin (j : ℕ) (c : ℝ)
    (hi : Integrable (fun t : ℝ => t^j * F (ray p U t)))
    (hj : Integrable (fun t : ℝ => t^j * G (ray p U t))) :
    moment j (fun q => F q - c * G q) p U = moment j F p U - c * moment j G p U := by
  simp only [moment,mul_sub,mul_left_comm _ c]
  rw [integral_sub hi (hj.const_mul c),integral_const_mul]

private lemma moment_wave (j : ℕ) (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (p : Event) (ht : ‖U.2‖ < |U.1|) :
    moment j (wave F) p U = moment j (lap F) p U - moment j (d clock (d clock F)) p U := by
  simpa only [one_mul] using! moment_lin j 1
    (int_moment j h.laplacian (lap_smooth hf) p ht)
    (int_moment j ((h.jet clock).jet clock) (d_smooth (d_smooth hf _) _) p ht)

private lemma hessian_clock (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (p : Event) (hv : ‖v‖ < 1) :
    moment 4 (d clock (d clock F)) p (1,v) =
      moment 4 (d (1,v) (d (1,v) F)) p (1,v) - 2*moment 4 (d (1,v) (d (0,v) F)) p (1,v) +
      moment 4 (d (0,v) (d (0,v) F)) p (1,v) := by
  let V : Event := (1,v)
  let W : Event := (0,v)
  let H (X Y : Event) := d X (d Y F)
  have ht : ‖V.2‖ < |V.1| := by change ‖v‖ < |(1:ℝ)|; rwa [abs_one]
  have hi (X Y : Event) := int_moment 4 ((h.jet Y).jet X) (d_smooth (d_smooth hf _) _) p ht
  have he : d clock (d clock F) = fun q => (H V V q - 2 * H V W q) + H W W q := by
    have hc : clock = V-W := by
      apply Prod.ext
      · change (1:ℝ) = 1-0
        ring
      change (0:Space) = v-v
      rw [sub_self]
    have hm (Q : Event → ℝ) : d (V-W) Q = fun q => d V Q q-d W Q q := by
      funext q; simp only [d,map_sub]
    rw [hc,hm,hm,d_sub (d_smooth hf _) (d_smooth hf _),d_sub (d_smooth hf _) (d_smooth hf _)]
    funext q
    unfold H
    rw [d_comm hf W V]
    ring
  have hj : Integrable (fun t : ℝ => t^4 * (H V V (ray p V t) - 2 * H V W (ray p V t))) := by
    simp only [mul_sub,mul_left_comm _ (2:ℝ)]
    exact (hi V V).sub ((hi V W).const_mul 2)
  rw [he,← moment_lin 4 2 (hi V V) (hi V W)]
  simp only [moment,mul_add]
  exact integral_add hj (hi W W)

private lemma moment_axis (j : ℕ) (h : Packet F) (hf : ContDiff ℝ ∞ F)
    (p : Event) (ht : ‖U.2‖ < |U.1|) :
    moment (j+1) (d U F) p U = -((j:ℝ)+1)*moment j F p U :=
  moment_tangent j hf (time_compact p ht fun _ => h.off)
    (time_compact p ht fun _ => (h.jet U).off)

theorem timelike_correction (K : Mollifier) (p : Event) (ht : ‖U.2‖ < |U.1|)
    (X Y : Event) :
    measured 4 (companion K) p U X Y - measured 4 (field K) p U X Y =
      2/3*(moment 4 (d X (d Y (lap (K.avg (weighted raw))))) p U -
         η X Y * moment 4 (wave (lap (K.avg (weighted raw)))) p U) := by
  let Q := lap (K.avg (weighted raw))
  have h : Packet Q := (packet_avg K).laplacian
  have hf : ContDiff ℝ ∞ Q := lap_smooth (regular K raw_input)
  have hs := int_mul 4 (f:=fun t => companion K (ray p U t) X Y)
    (((shell K).smooth X Y).continuous.comp (show Continuous (ray p U) by unfold ray; fun_prop))
    ((shell K).time p U ht X Y).1
  have hc : Packet (correction Q X Y) :=
    ((h.jet Y).jet X).lin h.box (η X Y)
  have hi := int_moment 4 hc (correction_smooth hf X Y) p ht
  have he : measured 4 (field K) p U X Y =
      measured 4 (companion K) p U X Y - 2/3 * moment 4 (correction Q X Y) p U :=
    moment_lin 4 (2/3) (F:=fun q => companion K q X Y) (G:=correction Q X Y) hs hi
  rw [he,sub_sub_cancel]
  exact congrArg (fun z : ℝ => 2/3*z) (moment_lin 4 (η X Y)
    (int_moment _ ((h.jet Y).jet X) (d_smooth (d_smooth hf _) _) p ht)
    (int_moment _ h.box (wave_smooth hf) p ht))

/-- The measured energy itself separates at degree four on every
timelike line. This profile uses a tangent with time component one. -/
def energyProfile (z : ℝ) :=
  (2/3) * ((1440+3520*z+672*z^2)/(1-z)^4)

theorem energy_lower {z : ℝ} (h : 0 ≤ z) (hu : z < 1) :
    960 ≤ energyProfile z := by
  have ha := sub_pos.mpr hu
  have hb : (1-z)^4 ≤ 1 := pow_le_one₀ ha.le (by linarith)
  unfold energyProfile
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hb,h,sq_nonneg z]

private lemma energy_unit (K : Mollifier) (p : Event) (hv : ‖v‖ < 1) :
    measured 4 (companion K) p (1,v) (1,v) (1,v) -
      measured 4 (field K) p (1,v) (1,v) (1,v) = energyProfile (‖v‖^2) := by
  let Q := lap (K.avg (weighted raw))
  have h : Packet Q := (packet_avg K).laplacian
  have hf : ContDiff ℝ ∞ Q := lap_smooth (regular K raw_input)
  have hr := radial_base K p
  have ht : ‖((1,v):Event).2‖ < |((1,v):Event).1| := by
    change ‖v‖ < |(1:ℝ)|
    rwa [abs_one]
  have ha : η (1,v) (1,v) = ‖v‖^2-1 := by simp [η]
  have hd (X : Event) : moment 4 (d (1,v) (d X Q)) p (1,v) =
      -4 * moment 3 (d X Q) p (1,v) := by
    have hh := moment_axis 3 (h.jet X) (d_smooth hf X) p ht
    norm_num at hh ⊢
    exact hh
  have hx : moment 3 (d (1,v) Q) p (1,v) = -3 * q₀ (‖v‖^2) := by
    have he := moment_axis 2 h hf p ht
    rw [show moment 2 Q p (1,v) = _ from hr _ hv] at he
    norm_num at he ⊢
    exact he
  rw [timelike_correction K p ht,ha]
  change 2/3*(moment 4 (d (1,v) (d (1,v) Q)) p (1,v) -
    (‖v‖^2-1)*moment 4 (wave Q) p (1,v)) = _
  rw [moment_wave _ h hf p ht,hessian_clock h hf p hv,hd,hd,hx]
  have hw := radial_lap h hf hr q₀_deriv q₁_deriv hv
  have he := radial_first h hf hr q₀_deriv hv v
  have hy := radial_second h hf hr q₀_deriv q₁_deriv hv v
  change moment 4 (lap Q) _ _ = _ at hw
  change moment 3 (d (0,v) Q) _ _ = _ at he
  change moment 4 (d (0,v) (d (0,v) Q)) _ _ = _ at hy
  rw [hw,he,hy,real_inner_self_eq_norm_sq,q₀,q₁,q₂,energyProfile]
  have hn : 0 < 1-‖v‖^2 := by nlinarith [norm_nonneg v]
  field_simp
  ring

private lemma energy_scale (S : Field) (p : Event) (hu : U.1 ≠ 0) :
    measured 4 S p U U U = |U.1|⁻¹^3 *
      measured 4 S p (1,speed U) (1,speed U) (1,speed U) := by
  let V : Event := (1,speed U)
  have he : U.1 • V = U := by
    apply Prod.ext
    · change U.1 * 1 = U.1
      rw [mul_one]
    exact smul_inv_smul₀ hu _
  have hx (q : Event) : S q U U = |U.1|^2 * S q V V := by
    calc
      _ = S q (U.1 • V) (U.1 • V) := by rw [he]
      _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sq_abs]; ring
  have hh : measured 4 S p U U U = |U.1|^2 * measured 4 S p U V V := by
    simp only [measured,moment,hx,mul_left_comm _ (|U.1|^2),integral_const_mul]
  rw [hh,measured_scale _ _ _ _ hu,← mul_assoc]
  have ha := abs_pos.mpr hu
  rw [show |U.1|^2 * |U.1|⁻¹^5 = |U.1|⁻¹^3 by field_simp]

theorem energy_difference (K : Mollifier) (p : Event) (ht : ‖U.2‖ < |U.1|) :
    measured 4 (companion K) p U U U - measured 4 (field K) p U U U =
      |U.1|⁻¹^3 * energyProfile (‖speed U‖^2) := by
  have ha := (norm_nonneg _).trans_lt ht
  have hv : ‖speed U‖ < 1 := by rw [speed_eq,div_lt_one ha]; exact ht
  rw [energy_scale _ _ (abs_pos.mp ha),energy_scale (field K) _ (abs_pos.mp ha),
    ← mul_sub,energy_unit K p hv]

def TimeOrder (S T : Field) :=
  ∀ p U : Event, ‖U.2‖ < |U.1| →
    (∀ X Y : Event, ∀ j ≤ 3, measured j S p U X Y = measured j T p U X Y) ∧
    measured 4 S p U clock clock - measured 4 T p U clock clock =
      |U.1|⁻¹^5 * fourthProfile (‖speed U‖^2) ∧
    measured 4 S p U U U - measured 4 T p U U U =
      |U.1|⁻¹^3 * energyProfile (‖speed U‖^2)

theorem time_order (K : Mollifier) (c : ℝ) :
    TimeOrder (augmented (companion K) c) (augmented (field K) c) := by
  intro p U ht
  refine ⟨?_,(time_perturbed K c p ht clock clock 4).trans (fourth_difference K p ht),
    (time_perturbed K c p ht U U 4).trans (energy_difference K p ht)⟩
  intro X Y j hj
  obtain ⟨hs,hf⟩ := four_missing K p ht X Y hj
  rw [← sub_eq_zero,time_perturbed K c p ht X Y j,hs,hf,sub_zero]

theorem TimeOrder.threshold {S T : Field} (h : TimeOrder S T) (p : Event)
    (ht : ‖U.2‖ < |U.1|) (k : ℕ) :
    (∀ j ≤ k, measured j S p U U U = measured j T p U U U) ↔ k < 4 := by
  have hx := h p U ht
  refine ⟨?_,fun hk j hj => hx.1 U U j (by omega)⟩
  intro he
  by_contra! hh
  have ha := (norm_nonneg _).trans_lt ht
  have hv : ‖speed U‖ < 1 := by rw [speed_eq,div_lt_one ha]; exact ht
  have he' := hx.2.2
  rw [he 4 hh,sub_self] at he'
  have hg : 0 < energyProfile (‖speed U‖^2) :=
    lt_of_lt_of_le (by norm_num) (energy_lower (sq_nonneg _) (by nlinarith [norm_nonneg (speed U)]))
  exact (ne_of_gt (by positivity)) he'.symm

#print axioms moment_deriv
#print axioms four_missing
#print axioms fourth_difference
#print axioms energy_difference
#print axioms fourth_lower
#print axioms energy_lower
#print axioms time_order
#print axioms TimeOrder.threshold

end Gravity.Flash.Pulse.Twins
