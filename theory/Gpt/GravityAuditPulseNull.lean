import Gpt.GravityAuditPulseMoments

/-!
For fixed null tangent and any finite open aperture, the orders zero,
one and two detect successively smaller test spaces. At most four zeros
of the second-moment difference can lie on any transverse affine line.
All identities use the compactly restricted potential, with the
quadratic background restored before restricting to null lines.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Twins
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {F : Event → ℝ} {a b v : Space} {p U X : Event} {R : ℝ}

/-- n ordered samples cannot all give zero. -/
def Detected (n : ℕ) (f : ℝ → ℝ) :=
  ∀ t : Fin n → ℝ, StrictMono t → ∃ i, f (t i) ≠ 0

private lemma Detected.step {n : ℕ} {f g : ℝ → ℝ}
    (hd : Detected n g) (h : ∀ s, HasDerivAt f (g s) s) :
    Detected (n+1) f := by
  intro t ht
  by_contra! hz
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  have hh (i : Fin n) : ∃ c ∈ Ioo (t i.castSucc) (t i.succ), g c = 0 :=
    exists_hasDerivAt_eq_zero (ht (Fin.castSucc_lt_succ_iff.mpr le_rfl)) hc.continuousOn
      ((hz _).trans (hz _).symm) (fun s _ => h s)
  choose y hy he using hh
  have hm : StrictMono y := by
    intro i j hij
    have hu : i.succ ≤ j.castSucc := by
      change i.val+1 ≤ j.val
      exact hij
    exact (hy i).2.trans_le ((ht.monotone hu).trans (hy j).1.le)
  obtain ⟨i,hi⟩ := hd y hm
  exact hi (he i)

private lemma flat_second (h : ContDiff ℝ ∞ F) (c : ℝ)
    (hs : ∀ t : ℝ, (∃ R, Silent F v (b+t • a) R) ∧ scan F v (b+t • a) = c) :
    scan (spatial a a F) v b = 0 := by
  have hh (t : ℝ) : scan (grad a F) v (b+t • a) = 0 := by
    obtain ⟨R,hR⟩ := (hs t).1
    have hd := scan_deriv h hR
    have he : (fun s : ℝ => scan F v (b+s • a)) =ᶠ[𝓝 t] (fun _ => c) :=
      Eventually.of_forall fun s => (hs s).2
    exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
  obtain ⟨R,hR⟩ := (hs 0).1
  have hd := scan_deriv (grad_smooth h a) (hR.grad h a)
  have he : (fun s : ℝ => scan (grad a F) v (b+s • a)) =ᶠ[𝓝 0] (fun _ => 0) :=
    Eventually.of_forall hh
  have hx := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
  simpa only [spatial,zero_smul,add_zero] using hx

private lemma axis_identity (h : ContDiff ℝ ∞ F) (hs : Silent F v b R) (hv : ‖v‖ = 1)
    (ha : ∀ a : Space, ⟪a,v⟫ = 0 → scan (spatial a a F) v b = 0) :
    scan (spatial v v F) v b = scan (lap F) v b := by
  let a := fun i : Fin 3 => screenProj (axes i) v
  have hi (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :=
    (hs.second h (a i) (a i)).integrable (spatial_smooth h _ _).continuous
  have hx : scan (stress F v v) v b = 0 := by
    simp only [scan,light_trace h hv,integral_neg]
    rw [integral_finsetSum _ hi]
    change -(∑ i, scan (spatial (a i) (a i) F) v b) = 0
    simp only [fun i => ha (a i) (screenProj_orth hv _),Finset.sum_const_zero,neg_zero]
  have hi' := (hs.second h v v).integrable (spatial_smooth h _ _).continuous
  have hj := (silent_lap hs h).integrable (lap_smooth h).continuous
  simp only [scan,stress,real_inner_self_eq_norm_sq,hv,one_pow,one_mul] at hx
  rw [integral_sub hi' hj] at hx
  exact sub_eq_zero.mp hx

private lemma curvature (K : Mollifier) (m : ℝ) (hm : 0 ≤ m)
    (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) (h : ContDiff ℝ ∞ F)
    (hs : ∀ z, |⟪z,v⟫| < 1/2 → ∃ R, Silent F v z R)
    (he : ∀ z, |⟪z,v⟫| < 1/2 → scan F v z = m * coefficient K v z) :
    4*m ≤ scan (lap F) v b := by
  obtain ⟨_,hs₀⟩ := hs b hb
  have ha (a : Space) (ha : ⟪a,v⟫ = 0) : scan (spatial a a F) v b = 0 := by
    apply flat_second h (m * coefficient K v b)
    intro t
    have hh := trans_impact ha hb t
    exact ⟨hs _ hh,(he _ hh).trans (congrArg (fun y => m*y) (transverse_coef K ha b t))⟩
  have hh : ∀ᶠ t : ℝ in 𝓝 0, |⟪b+t • v,v⟫| < 1/2 :=
    (along b v).eventually ((isOpen_lt (show Continuous (fun z : Space => |⟪z,v⟫|) by
      fun_prop) continuous_const).eventually_mem hb)
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  rw [← axis_identity h hs₀ hv ha]
  apply second_lower (f:=fun s => scan F v (b+s • v)) (g:=fun s => scan (grad v F) v (b+s • v))
  · filter_upwards [hh] with t ht
    obtain ⟨_,hh⟩ := hs _ ht
    exact scan_deriv h hh
  · obtain ⟨_,hh⟩ := hs _ hh.self_of_nhds
    simpa only [zero_smul,add_zero] using! scan_deriv (grad_smooth h v) (hh.grad h v)
  filter_upwards [hh,hn.eventually hh] with t hu hl
  rw [diff,he _ hu,he _ hl,zero_smul,add_zero,he _ hb]
  linarith only [mul_le_mul_of_nonneg_left (axial_convexity K hv hb hu hl) hm]

private lemma spatial_lap (h : ContDiff ℝ ∞ F) (a : Space) :
    spatial a a (lap F) = lap (spatial a a F) := by
  change d (0,a) (d (0,a) (lap F)) = lap (d (0,a) (d (0,a) F))
  rw [d_lap h,d_lap (d_smooth h _)]

def primitiveNull (K : Mollifier) := K.avg (weighted shifted)
def densityNull (K : Mollifier) := lap (primitiveNull K)
def pressureNull (K : Mollifier) := lap (wave (primitiveNull K))

private lemma regular_null (K : Mollifier) : ContDiff ℝ ∞ (primitiveNull K) :=
  regular K shifted_input

private lemma silent_null (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    ∃ R, Silent (primitiveNull K) v b R := by
  obtain ⟨R,_,h⟩ := (stable (stable_null hv hb)).silent K
  exact ⟨R,h⟩

theorem pulse_curv (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2)
    (ha : ⟪a,v⟫ = 0) :
    128 * ‖a‖^2 ≤ scan (spatial a a (pressureNull K)) v b := by
  have hp := regular_null K
  rw [pressureNull,spatial_lap (wave_smooth hp),
    show (128:ℝ)*‖a‖^2 = 4*(32*‖a‖^2) by ring]
  apply curvature K _ (by positivity) hv hb (spatial_smooth (wave_smooth hp) a a)
  · intro z hz
    obtain ⟨R,hs⟩ := silent_null K hv hz
    exact ⟨R,(silent_wave hs hp).second (wave_smooth hp) a a⟩
  exact fun _ hz => screen_scan K hv hz ha

theorem pulse_fourth (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2)
    (ha : ⟪a,v⟫ = 0) :
    96 * ‖a‖^4 ≤ scan (spatial a a (spatial a a (densityNull K))) v b := by
  have hp := regular_null K
  rw [densityNull,spatial_lap hp,spatial_lap (spatial_smooth hp _ _),
    show (96:ℝ)*‖a‖^4 = 4*(24*‖a‖^4) by ring]
  apply curvature K _ (by positivity) hv hb (spatial_smooth (spatial_smooth hp a a) a a)
  · intro z hz
    obtain ⟨R,hs⟩ := silent_null K hv hz
    exact ⟨R,(hs.second hp a a).second (spatial_smooth hp a a) a a⟩
  intro z hz
  have hx : mixed a a = 24 * ‖a‖^4 := by rw [mixed,real_inner_self_eq_norm_sq]; ring
  rw [← hx]
  exact scan_mixed K hv hz ha ha

private lemma detected_deriv {n : ℕ} (h : ContDiff ℝ ∞ F)
    (hs : ∀ t : ℝ, ∃ R, Silent F v (b+t • a) R)
    (hd : Detected n (fun t : ℝ => scan (grad a F) v (b+t • a))) :
    Detected (n+1) (fun t : ℝ => scan F v (b+t • a)) := by
  apply hd.step
  intro t
  obtain ⟨_,h₀⟩ := hs t
  exact scan_deriv h h₀

theorem null_stencils (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2)
    (ha : ⟪a,v⟫ = 0) (hn : a ≠ 0) :
    Detected 3 (fun t : ℝ => scan (pressureNull K) v (b+t • a)) ∧
    Detected 4 (fun t : ℝ => scan (grad a (densityNull K)) v (b+t • a)) ∧
    Detected 5 (fun t : ℝ => scan (densityNull K) v (b+t • a)) := by
  have hp := regular_null K
  have hd : ContDiff ℝ ∞ (densityNull K) := lap_smooth hp
  have hw : ContDiff ℝ ∞ (pressureNull K) := lap_smooth (wave_smooth hp)
  have hs (t : ℝ) : ∃ R, Silent (densityNull K) v (b+t • a) R ∧
      Silent (pressureNull K) v (b+t • a) R := by
    obtain ⟨R,hs⟩ := silent_null K hv (trans_impact ha hb t)
    exact ⟨R,silent_lap hs hp,silent_lap (silent_wave hs hp) (wave_smooth hp)⟩
  choose L hL hW using hs
  have hx : Detected 1 (fun t : ℝ => scan (spatial a a (pressureNull K)) v (b+t • a)) := by
    intro t _
    exact ⟨0,ne_of_gt (lt_of_lt_of_le (by positivity)
      (pulse_curv K hv (trans_impact ha hb (t 0)) ha))⟩
  have hy : Detected 1 (fun t : ℝ =>
      scan (spatial a a (spatial a a (densityNull K))) v (b+t • a)) := by
    intro t _
    exact ⟨0,ne_of_gt (lt_of_lt_of_le (by positivity)
      (pulse_fourth K hv (trans_impact ha hb (t 0)) ha))⟩
  have h₃ := detected_deriv hw (fun t => ⟨L t,hW t⟩)
    (detected_deriv (grad_smooth hw a) (fun t => ⟨L t,(hW t).grad hw a⟩) hx)
  have h₂ := detected_deriv (grad_smooth (spatial_smooth hd a a) a)
    (fun t => ⟨L t,((hL t).second hd a a).grad (spatial_smooth hd a a) a⟩) hy
  have h₄ := detected_deriv (grad_smooth hd a) (fun t => ⟨L t,(hL t).grad hd a⟩)
    (detected_deriv (spatial_smooth hd a a) (fun t => ⟨L t,(hL t).second hd a a⟩) h₂)
  exact ⟨h₃,h₄,detected_deriv hd (fun t => ⟨L t,hL t⟩) h₄⟩

private lemma unit_normal (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) : ‖speed U‖ = 1 := by
  rw [speed_eq,hn,div_self (abs_ne_zero.mpr hu)]

private lemma density_support (K : Mollifier) (hp : p ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) :
    ∃ R, Silent (densityNull K) (speed U) (base p (speed U)) R := by
  have hv := unit_normal hu hn
  obtain ⟨R,hs⟩ := silent_null K hv (impact_patch hp hv)
  exact ⟨R,silent_lap hs (regular_null K)⟩

private lemma light_moment (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (hx : η U X = 0) (j : ℕ) :
    measured j (augmented (companion K) c) p U U X - measured j (augmented (field K) c) p U U X =
      2/3 * moment j (d U (d X (densityNull K))) p U := by
  rw [null_perturbed K c hp hu hn U X j]
  have hc : Continuous (ray p U) := by unfold ray; fun_prop
  have hi := int_mul j (f:=fun t => companion K (ray p U t) U X)
    (((shell K).smooth U X).continuous.comp hc) (((shell K).light p hp U hu hn).1 U X).1
  obtain ⟨_,hs⟩ := density_support K hp hu hn
  have hf : ContDiff ℝ ∞ (densityNull K) := lap_smooth (regular_null K)
  have hj := int_mul j (f:=fun t => d U (d X (densityNull K)) (ray p U t))
    ((d_smooth (d_smooth hf X) U).continuous.comp hc)
    (ray_support hu (silent_d (silent_d hs X) U))
  have he : (fun q => field K q U X) =
      fun q => companion K q U X - 2/3 * d U (d X (densityNull K)) q := by
    funext q
    change companion K q U X - 2/3 * correction (lap (K.avg (weighted raw))) U X q = _
    rw [← correction_add_const (lap (K.avg (weighted raw)))
      (∑ i : Fin 3, 2 * weight (0,axes i)) U X,← shifted_lap K,correction,hx,zero_mul,sub_zero]
    rfl
  rw [measured,measured,he,moment_lin _ _ (F:=fun q => companion K q U X)
    (G:=d U (d X (densityNull K))) hi hj,sub_sub_cancel]

theorem first_null (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (hx : η U X = 0) :
    measured 1 (augmented (companion K) c) p U U X - measured 1 (augmented (field K) c) p U U X =
      -(2/3) * |U.1|⁻¹ *
        scan (grad (base X (speed U)) (densityNull K)) (speed U) (base p (speed U)) := by
  obtain ⟨_,hs⟩ := density_support K hp hu hn
  have hf : ContDiff ℝ ∞ (densityNull K) := lap_smooth (regular_null K)
  have h₀ := ray_support hu (silent_d hs X)
  have h₁ := ray_support hu (silent_d (silent_d hs X) U)
  rw [light_moment K c hp hu hn hx,moment_tangent 0 (d_smooth hf _) h₀ h₁]
  simp only [moment,pow_zero,one_mul,ray_integral _ hu,scan_d hf hs X]
  norm_num
  ring

theorem second_null (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) :
    measured 2 (augmented (companion K) c) p U U U - measured 2 (augmented (field K) c) p U U U =
      4/3 * |U.1|⁻¹ * scan (densityNull K) (speed U) (base p (speed U)) := by
  obtain ⟨_,hs⟩ := density_support K hp hu hn
  have he : η U U = 0 := by simp [η,hn,pow_two]
  have hf : ContDiff ℝ ∞ (densityNull K) := lap_smooth (regular_null K)
  have h₀ := ray_support hu hs
  have h₁ := ray_support hu (silent_d hs U)
  have h₂ := ray_support hu (silent_d (silent_d hs U) U)
  rw [light_moment K c hp hu hn he,moment_tangent 1 (d_smooth hf _) h₁ h₂,
    moment_tangent 0 hf h₀ h₁]
  simp only [moment,pow_zero,one_mul,ray_integral _ hu]
  norm_num
  ring

private lemma basis_orth (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (hx : η U X = 0) :
    ⟪base X (speed U),speed U⟫ = 0 := by
  have he : ⟪X.2,U.2⟫ = U.1*X.1 := by rw [real_inner_comm]; exact sub_eq_zero.mp hx
  rw [base,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_normal hu hn,
    speed,real_inner_smul_right,he,← mul_assoc,inv_mul_cancel₀ hu]
  ring

private lemma offset (p : Event) (v a : Space) (s : ℝ) :
    base (p+(0,s • a)) v = base p v+s • a := by
  change p.2+s • a-(p.1+0) • v = p.2-p.1 • v+s • a
  rw [add_zero]
  abel

def MatchMoment (j : ℕ) (S T : Field) (p U X : Event) :=
  measured j S p U U X = measured j T p U U X

def Sample (n : ℕ) (p : Event) (a : Space) (t : Fin n → ℝ) :=
  StrictMono t ∧ ∀ i, p+(0,t i • a) ∈ patch

theorem three_iff (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (X : Event)
    (ha : ⟪a,speed U⟫ = 0) (ha' : a ≠ 0) {t : Fin 3 → ℝ} (ht : Sample 3 p a t) :
    (∀ i, MatchMoment 0 (augmented (companion K) c) (augmented (field K) c)
      (p+(0,t i • a)) U X) ↔ η U X = 0 := by
  have hv := unit_normal hu hn
  obtain ⟨i,hi⟩ := (null_stencils K hv (impact_patch hp hv) ha ha').1 t ht.1
  have he (i : Fin 3) : measured 0 (augmented (companion K) c) (p+(0,t i • a)) U U X -
      measured 0 (augmented (field K) c) (p+(0,t i • a)) U U X =
      -(2/3)*|U.1|⁻¹*η U X * scan (pressureNull K) (speed U) (base p (speed U)+t i • a) := by
    have hh := flux_difference K c (ht.2 i) hu hn X
    rw [offset] at hh
    simpa only [measured,moment,pow_zero,one_mul] using! hh
  constructor
  · intro hm
    have hx := he i
    rw [show measured 0 _ _ _ _ _ = _ from hm i,sub_self] at hx
    by_contra hy
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (inv_ne_zero (abs_ne_zero.mpr hu))) hy) hi) hx.symm
  intro hx i
  rw [MatchMoment,← sub_eq_zero,he,hx,mul_zero,zero_mul]

theorem four_iff (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (hx : η U X = 0)
    {t : Fin 4 → ℝ} (ht : Sample 4 p (base X (speed U)) t) :
    (∀ i, MatchMoment 1 (augmented (companion K) c) (augmented (field K) c)
      (p+(0,t i • base X (speed U))) U X) ↔ base X (speed U) = 0 := by
  have hv := unit_normal hu hn
  constructor
  · intro hm
    by_contra hy
    obtain ⟨i,hi⟩ := (null_stencils K hv (impact_patch hp hv) (basis_orth hu hn hx) hy).2.1 t ht.1
    have he := first_null K c (ht.2 i) hu hn hx
    rw [show measured 1 _ _ _ _ _ = _ from hm i,sub_self,offset] at he
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (abs_ne_zero.mpr hu))) hi) he.symm
  intro hy i
  have hz : grad 0 (densityNull K) = fun _ => 0 := by
    funext q
    simp [grad,show ((0,0):Event) = 0 from rfl]
  rw [MatchMoment,← sub_eq_zero,first_null K c (ht.2 i) hu hn hx,hy,hz]
  simp [scan]

theorem five_detect (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|)
    (ha : ⟪a,speed U⟫ = 0) (ha' : a ≠ 0) {t : Fin 5 → ℝ} (ht : Sample 5 p a t) :
    ∃ i, ¬ MatchMoment 2 (augmented (companion K) c) (augmented (field K) c)
      (p+(0,t i • a)) U U := by
  have hv := unit_normal hu hn
  obtain ⟨i,hi⟩ := (null_stencils K hv (impact_patch hp hv) ha ha').2.2 t ht.1
  refine ⟨i,?_⟩
  rw [MatchMoment,← sub_eq_zero,second_null K c (ht.2 i) hu hn,offset]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (abs_ne_zero.mpr hu))) hi

/-- The order on the observation aperture, for both time orientations. -/
def NullOrder (S T : Field) :=
  ∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    (∀ a, ⟪a,speed U⟫ = 0 → a ≠ 0 →
      (∀ X : Event, ∀ t, Sample 3 p a t →
        ((∀ i, MatchMoment 0 S T (p+(0,t i • a)) U X) ↔ η U X = 0)) ∧
      (∀ t, Sample 5 p a t → ∃ i, ¬ MatchMoment 2 S T (p+(0,t i • a)) U U)) ∧
    (∀ X : Event, η U X = 0 → ∀ t, Sample 4 p (base X (speed U)) t →
      ((∀ i, MatchMoment 1 S T (p+(0,t i • base X (speed U))) U X) ↔ base X (speed U) = 0))

theorem null_order (K : Mollifier) (c : ℝ) :
    NullOrder (augmented (companion K) c) (augmented (field K) c) := by
  intro p hp U hu hn
  exact ⟨fun _ ha hz => ⟨fun X _ ht => three_iff K c hp hu hn X ha hz ht,
    fun _ ht => five_detect K c hp hu hn ha hz ht⟩,
    fun _ hx _ ht => four_iff K c hp hu hn hx ht⟩

private lemma aperture {P : Event → Prop} (n : ℕ) (a : Space) (hp : p ∈ patch)
    (h : ∀ᶠ q in 𝓝 p, P q) :
    ∃ t : Fin n → ℝ, Sample n p a t ∧ ∀ i, P (p + (0,t i • a)) := by
  have hh (i : Fin n) : ∀ᶠ r : ℝ in 𝓝 0,
      p+(0,(r*i.val) • a) ∈ patch ∧ P (p+(0,(r*i.val) • a)) := by
    have hc : Continuous (fun r : ℝ => p+((0,(r*i.val) • a):Event)) := by fun_prop
    have ht : Tendsto (fun r : ℝ => p+((0,(r*i.val) • a):Event)) (𝓝 0) (𝓝 p) := by
      simpa only [zero_mul,zero_smul,show ((0,0):Event) = 0 from rfl,add_zero] using hc.tendsto 0
    exact ht.eventually ((patch_open.eventually_mem hp).and h)
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hf⟩ := (he.and ((eventually_all.mpr hh).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨fun i => r*i.val,⟨?_,fun i => (hf i).1⟩,fun i => (hf i).2⟩
  intro i j hij
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hr

private lemma exists_cross (hv : ‖v‖ = 1) : ∃ a : Space, ⟪a,v⟫ = 0 ∧ a ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, screenProj (axes i) v ≠ 0 := by
    by_contra! h
    have hm := screenProj_mass hv
    simp only [h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Finset.sum_const_zero] at hm
    norm_num at hm
  exact ⟨_,screenProj_orth hv _,hi⟩

private lemma parallel_iff (hu : U.1 ≠ 0) :
    base X (speed U) = 0 ↔ ∃ z : ℝ, X = z • U := by
  constructor
  · intro hx
    refine ⟨X.1*U.1⁻¹,?_⟩
    apply Prod.ext
    · change X.1 = X.1*U.1⁻¹*U.1
      rw [mul_assoc,inv_mul_cancel₀ hu,mul_one]
    change X.2 = (X.1*U.1⁻¹) • U.2
    rw [mul_smul]
    exact sub_eq_zero.mp hx
  rintro ⟨z,rfl⟩
  change z • U.2 - (z*U.1) • (U.1⁻¹ • U.2) = 0
  rw [mul_smul,smul_inv_smul₀ hu,sub_self]

theorem NullOrder.local_threshold {S T : Field} (h : NullOrder S T) (hp : p ∈ patch)
    (hu : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (X : Event) :
    ((∀ᶠ q in 𝓝 p, MatchMoment 0 S T q U X) ↔ η U X = 0) ∧
    ((∀ᶠ q in 𝓝 p, MatchMoment 0 S T q U X ∧ MatchMoment 1 S T q U X) ↔
      ∃ z : ℝ, X = z • U) ∧
    ((∀ᶠ q in 𝓝 p, MatchMoment 0 S T q U X ∧ MatchMoment 1 S T q U X ∧
      MatchMoment 2 S T q U X) ↔ X = 0) := by
  obtain ⟨a,ha,hne⟩ := exists_cross (unit_normal hu hn)
  have hh (p : Event) (hp : p ∈ patch) : η U X = 0 → MatchMoment 0 S T p U X := by
    intro he
    have hb : ∀ᶠ r : ℝ in 𝓝 0, ∀ i : Fin 3, p+(0,(r*i.val) • a) ∈ patch := by
      apply eventually_all.mpr
      intro i
      have hc : Continuous (fun r : ℝ => p+((0,(r*i.val) • a):Event)) := by fun_prop
      apply hc.continuousAt.eventually
      apply patch_open.eventually_mem
      simpa only [zero_mul,zero_smul,show ((0,0):Event) = 0 from rfl,add_zero] using hp
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,hf⟩ := (hpos.and (hb.filter_mono nhdsWithin_le_nhds)).exists
    have ht : Sample 3 p a (fun i => r*i.val) :=
      ⟨fun _ _ hij => mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hr,hf⟩
    have hw := ((h p hp U hu hn).1 a ha hne).1 X _ ht
    simpa only [Fin.val_zero,Nat.cast_zero,mul_zero,zero_smul,show ((0,0):Event) = 0 from rfl,
      add_zero] using hw.mpr he 0
  have h₀ : (∀ᶠ q in 𝓝 p, MatchMoment 0 S T q U X) ↔ η U X = 0 := by
    constructor
    · intro he
      obtain ⟨_,ht,hm⟩ := aperture 3 a hp he
      exact (((h p hp U hu hn).1 a ha hne).1 X _ ht).mp hm
    intro he
    exact (patch_open.eventually_mem hp).mono fun q hq => hh q hq he
  have h₁ : (∀ᶠ q in 𝓝 p, MatchMoment 0 S T q U X ∧ MatchMoment 1 S T q U X) ↔
      ∃ z : ℝ, X = z • U := by
    rw [← parallel_iff hu]
    constructor
    · intro he
      have ho := h₀.mp (he.mono fun _ hr => hr.1)
      obtain ⟨_,ht,hm⟩ := aperture 4 (base X (speed U)) hp (he.mono fun _ hr => hr.2)
      exact ((h p hp U hu hn).2 X ho _ ht).mp hm
    intro he
    have ho : η U X = 0 := by
      obtain ⟨z,hz⟩ := (parallel_iff hu).mp he
      rw [hz,η]
      change ⟪U.2,z • U.2⟫ - U.1*(z*U.1) = 0
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hn,sq_abs]
      ring
    filter_upwards [patch_open.eventually_mem hp] with q hq
    refine ⟨hh q hq ho,?_⟩
    obtain ⟨t,ht,_⟩ := aperture 4 (base X (speed U)) hq (Eventually.of_forall fun _ => trivial)
    simpa only [he,smul_zero,show ((0,0):Event) = 0 from rfl,add_zero] using
      ((h q hq U hu hn).2 X ho t ht).mpr he 0
  refine ⟨h₀,h₁,⟨?_,?_⟩⟩
  · intro he
    obtain ⟨z,hz⟩ := h₁.mp (he.mono fun _ hr => ⟨hr.1,hr.2.1⟩)
    obtain ⟨t,ht,hm⟩ := aperture 5 a hp (he.mono fun _ hr => hr.2.2)
    obtain ⟨i,hi⟩ := ((h p hp U hu hn).1 a ha hne).2 t ht
    by_contra hx
    have he' : z ≠ 0 := by intro hh; exact hx (by rw [hz,hh,zero_smul])
    have hd := hm i
    rw [hz] at hd
    apply hi
    have hscale (A : Field) (q : Event) :
        measured 2 A q U U (z • U) = z * measured 2 A q U U U := by
      simp only [measured,moment,map_smul,smul_eq_mul,mul_left_comm _ z,integral_const_mul]
    rw [MatchMoment,hscale,hscale] at hd
    exact mul_left_cancel₀ he' hd
  rintro rfl
  exact Eventually.of_forall fun _ => by simp [MatchMoment,measured,moment]

#print axioms pulse_curv
#print axioms pulse_fourth
#print axioms null_stencils
#print axioms first_null
#print axioms second_null
#print axioms three_iff
#print axioms four_iff
#print axioms five_detect
#print axioms null_order
#print axioms NullOrder.local_threshold

end Gravity.Flash.Pulse.Twins
