import Mathlib.Analysis.Calculus.LHopital
import Gpt.GravityAuditPulseTwins

/-!
Sharp angular scope of the common data of the two representatives.
For each fixed null tangent, a mixed probe can agree throughout an
open set of vertices exactly when its other vector is orthogonal to
the tangent. Three equally spaced parallel lines suffice with quantitative
gap. The assertion holds before and after the common perturbation.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Twins
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {K : Mollifier} {P : Event → ℝ} {a b v : Space} {s r R : ℝ} {p U X : Event}

private lemma convex_tangent {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    3*c-2*x ≤ c^3 * (x⁻¹)^2 := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg (x-c)) (show 0 ≤ 2*x+c by positivity)]

private lemma convex_factor {β : ℝ} (h : |β| < 1)
    (hu : |β+s| < 1) (hl : |β-s| < 1) :
    2*((1-β^2)⁻¹)^2 + 4*s^2 ≤
      ((1-(β+s)^2)⁻¹)^2 + ((1-(β-s)^2)⁻¹)^2 := by
  have hc {x : ℝ} (he : |x| < 1) : 0 < 1-x^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have h₀ := hc h
  have h₁ := convex_tangent (hc hu) h₀
  have h₂ := convex_tangent (hc hl) h₀
  have h₃ : (1-β^2)^3 * ((1-β^2)⁻¹)^2 = 1-β^2 := by field_simp
  have h₄ : (1-β^2)^3 ≤ 1 := pow_le_one₀ h₀.le (by linarith [sq_nonneg β])
  apply le_of_mul_le_mul_left _ (pow_pos h₀ 3)
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right h₄ (sq_nonneg s)]

private lemma coef_int (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    Integrable (fun q => K.k q * factor v (impact v b q)) := by
  let c := |⟪b,v⟫|+1/2
  have hc : c^2 < 1 := by unfold c; nlinarith [abs_nonneg ⟪b,v⟫]
  have hi : Integrable (fun q => K.k q * factor v (impact v b q)) := by
    have hm : Measurable (fun q => K.k q * factor v (impact v b q)) := by
      have hk := K.smooth.continuous.measurable
      unfold factor impact
      fun_prop
    apply (K.integrable.norm.mul_const ((1-c^2)⁻¹^2)).mono' hm.aestronglyMeasurable
    filter_upwards with q
    by_cases h : K.k q = 0
    · simp [h]
    have hx : |⟪impact v b q,v⟫| ≤ c := inner_impact hv (K.domain q h) b
    have hl := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hl
    have ha : 0 < 1 - c^2 := by linarith
    have hr : 0 < 1-⟪impact v b q,v⟫^2 := by linarith
    rw [norm_mul,Real.norm_eq_abs (factor _ _),abs_of_nonneg (sq_nonneg _)]
    unfold factor
    have hbound : (1-⟪impact v b q,v⟫^2)⁻¹ ≤ (1-c^2)⁻¹ := by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le ha (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound 2) (norm_nonneg _)
  exact hi

private lemma shift_impact (hv : ‖v‖ = 1) (b : Space) (s : ℝ) (q : Event) :
    ⟪impact v (b+s • v) q,v⟫ = ⟪impact v b q,v⟫ + s := by
  simp only [impact,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  ring

theorem axial_convexity (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2)
    (hu : |⟪b+s • v,v⟫| < 1/2) (hl : |⟪b+(-s) • v,v⟫| < 1/2) :
    2*coefficient K v b + 4*s^2 ≤
      coefficient K v (b+s • v) + coefficient K v (b+(-s) • v) := by
  have hi := coef_int K hv hb
  have hu' := coef_int K hv hu
  have hl' := coef_int K hv hl
  have he : 4*s^2 = ∫ q, 4*s^2*K.k q := by
    rw [integral_const_mul,K.unit,mul_one]
  unfold coefficient
  rw [he,← integral_const_mul,← integral_add (hi.const_mul 2) (K.integrable.const_mul _),
    ← integral_add hu' hl']
  apply integral_mono ((hi.const_mul 2).add (K.integrable.const_mul _)) (hu'.add hl')
  intro q
  simp only [Pi.add_apply]
  by_cases hk : K.k q = 0
  · simp [hk]
  have hi' {z : Space} (hz : |⟪z,v⟫| < 1/2) : |⟪impact v z q,v⟫| < 1 :=
    (inner_impact hv (K.domain q hk) z).trans_lt (by linarith)
  have h₁ := hi' hu
  have h₂ := hi' hl
  rw [shift_impact hv] at h₁
  rw [shift_impact hv,← sub_eq_add_neg] at h₂
  have hx := mul_le_mul_of_nonneg_left (convex_factor (hi' hb) h₁ h₂) (K.nonneg q)
  simp only [factor,shift_impact hv,← sub_eq_add_neg]
  linarith only [hx]

theorem transverse_coef (K : Mollifier) (ha : ⟪a,v⟫ = 0)
    (b : Space) (s : ℝ) : coefficient K v (b+s • a) = coefficient K v b := by
  simp only [coefficient,factor,impact,inner_sub_left,inner_add_left,real_inner_smul_left,
    ha,mul_zero,add_zero]


theorem second_lower {f g : ℝ → ℝ} {d m : ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g d 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), t^2*m ≤ diff f t) : m ≤ d := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (diff f) (g t-g (-t)) t := by
    filter_upwards [h,hn.eventually h] with t ht ht'
    have h₀ : HasDerivAt (fun s => f (-s)) (-g (-t)) t := by
      simpa only [Function.comp_def,mul_neg,mul_one] using! ht'.comp t (hasDerivAt_id' t).neg
    simpa only [diff,sub_eq_add_neg,Pi.add_apply] using! (ht.add h₀).sub_const (f 0+f 0)
  have dn : HasDerivAt (fun t => g (-t)) (-d) 0 := by
    have h₀ : HasDerivAt g d (-(0:ℝ)) := by simpa
    simpa [Function.comp_def] using! h₀.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have hm : Tendsto (fun t => (g t-g (-t))/(2*t)) (𝓝[≠] 0) (𝓝 d) := by
    have hl := (hg.sub dn).tendsto_slope_zero.div_const 2
    have h₂ : (d - -d)/2 = d := by ring
    rw [h₂] at hl
    apply hl.congr'
    filter_upwards with t
    simp only [Pi.sub_apply,zero_add,neg_zero,sub_self,sub_zero,smul_eq_mul,div_eq_mul_inv,
      mul_inv_rev]
    ring
  have h₀ : Tendsto (diff f) (𝓝[≠] 0) (𝓝 0) := by
    have hc := hd.self_of_nhds.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    simpa only [diff,neg_zero,sub_self] using hc
  have h₂ : Tendsto (fun t : ℝ => t^2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hc.pow 2
  have hl := HasDerivAt.lhopital_zero_nhdsNE (hd.filter_mono nhdsWithin_le_nhds)
    (g':=fun t => 2*t) (Eventually.of_forall fun t => by simpa using! (hasDerivAt_id' t).pow 2)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero (by norm_num) (show t ≠ 0 from ht)) h₀ h₂ hm
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with t ht he'
  rw [le_div_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ht)),mul_comm]
  exact he'

private lemma quadratic_sum {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g c t) :
    f 1 + f (-1) - 2*f 0 = c := by
  have hc {h : ℝ → ℝ} (hd : ∀ t, HasDerivAt h 0 t) (t : ℝ) : h t = h 0 :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have he (t : ℝ) : g t - t*c = g 0 := by
    have h := hc (h:=fun s => g s - s*c) (fun s => by
      simpa only [one_mul,sub_self] using! (hg s).sub ((hasDerivAt_id' s).mul_const c)) t
    simpa using h
  have hd (t : ℝ) : HasDerivAt (fun s => f s - s*g 0 - s^2*(c/2)) 0 t := by
    have h := ((hf t).sub ((hasDerivAt_id' t).mul_const (g 0))).sub
      (((hasDerivAt_id' t).pow 2).mul_const (c/2))
    have h' : g t-1*g 0-(↑(2:ℕ)*t^(2-1)*1)*(c/2) = 0 := by
      norm_num
      linarith [he t]
    rw [h'] at h
    exact h
  linarith [hc hd 1,hc hd (-1)]
private def potential (K : Mollifier) := wave (K.avg (weighted shifted))

private lemma potential_regular (K : Mollifier) : ContDiff ℝ ∞ (potential K) :=
  wave_smooth (regular K shifted_input)

private lemma potential_silent (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    ∃ R, Silent (potential K) v b R := by
  obtain ⟨R,_,s⟩ := (stable (stable_null hv hb)).silent K
  exact ⟨R,silent_wave s (regular K shifted_input)⟩

private lemma axis_scan (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    scan (spatial v v (potential K)) v b = scan (lap (potential K)) v b - 64 * coefficient K v b := by
  obtain ⟨_,hs⟩ := potential_silent K hv hb
  have h := potential_regular K
  have hi := (hs.second h v v).integrable (spatial_smooth h _ _).continuous
  have hj := (silent_lap hs h).integrable (lap_smooth h).continuous
  have hx : scan (stress (potential K) v v) v b = -64 * coefficient K v b :=
    stress_scan K hv hb
  simp only [scan,stress,real_inner_self_eq_norm_sq,hv,one_pow,one_mul] at hx
  rw [integral_sub hi hj] at hx
  change scan (spatial v v (potential K)) v b - scan (lap (potential K)) v b = _ at hx
  linarith only [hx]

theorem along (b z : Space) :
    Tendsto (fun t : ℝ => b+t • z) (𝓝 0) (𝓝 b) := by
  have hc : Continuous (fun t : ℝ => b+t • z) := by fun_prop
  simpa only [zero_smul,add_zero] using hc.tendsto 0

/-- The factor left after removing the tangent and normalization. -/
def fluxGap (K : Mollifier) (v b : Space) :=
  scan (lap (wave (K.avg (weighted shifted)))) v b


theorem trans_impact (ha : ⟪a,v⟫ = 0) (hb : |⟪b,v⟫| < 1/2) (t : ℝ) :
    |⟪b+t • a,v⟫| < 1/2 := by
  simpa only [inner_add_left,real_inner_smul_left,ha,mul_zero,add_zero] using hb

private def chord (P : Event → ℝ) (v b a : Space) (t : ℝ) :=
  scan P v (b+a+t • v) + scan P v (b-a+t • v) - 2*scan P v (b+t • v)

private lemma chord_deriv (K : Mollifier) (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0)
    (ht : |⟪b+s • v,v⟫| < 1/2) (h : ContDiff ℝ ∞ P)
    (hs : ∀ z R, Silent (potential K) v z R → Silent P v z R) :
    HasDerivAt (chord P v b a) (chord (grad v P) v b a s) s := by
  have hh (z : Space) (hz : |⟪z+s • v,v⟫| < 1/2) :
      HasDerivAt (fun t : ℝ => scan P v (z+t • v)) (scan (grad v P) v (z+s • v)) s := by
    obtain ⟨R,hR⟩ := potential_silent K hv hz
    exact scan_deriv h (hs _ R hR)
  have h₁ := hh (b+a) (by
    rw [add_right_comm]
    simpa using trans_impact ha ht 1)
  have h₂ := hh (b-a) (by
    rw [sub_add_eq_add_sub]
    simpa [sub_eq_add_neg] using trans_impact ha ht (-1))
  exact (h₁.add h₂).sub ((hh b ht).const_mul 2)

private lemma chord_eq (K : Mollifier) (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0)
    (ht : |⟪b+s • v,v⟫| < 1/2) :
    chord (potential K) v b a s = 32 * ‖a‖^2 * coefficient K v (b+s • v) := by
  let z := b+s • v
  let c := 32 * ‖a‖^2 * coefficient K v z
  have hp := potential_regular K
  let f (t : ℝ) := scan (potential K) v (z+t • a)
  let g (t : ℝ) := scan (grad a (potential K)) v (z+t • a)
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    obtain ⟨_,hs⟩ := potential_silent K hv (trans_impact ha ht t)
    exact scan_deriv hp hs
  have hg (t : ℝ) : HasDerivAt g c t := by
    obtain ⟨_,hs⟩ := potential_silent K hv (trans_impact ha ht t)
    have he : scan (grad a (grad a (potential K))) v (z+t • a) = c := by
      change scan (spatial a a (wave (K.avg (weighted shifted)))) v (z+t • a) = _
      rw [screen_scan K hv (trans_impact ha ht t) ha,transverse_coef K ha]
    rw [← he]
    exact scan_deriv (grad_smooth hp a) (hs.grad hp a)
  unfold chord
  rw [add_right_comm b a,sub_add_eq_add_sub]
  simpa only [f,z,one_smul,neg_smul,zero_smul,add_zero,sub_eq_add_neg] using quadratic_sum hf hg

private lemma chord_at_zero (K : Mollifier) (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0)
    (hb : |⟪b,v⟫| < 1/2) :
    chord (grad v (grad v (potential K))) v b a 0 =
      fluxGap K v (b+a) + fluxGap K v (b-a) - 2*fluxGap K v b := by
  have hl : |⟪b-a,v⟫| < 1/2 := by simpa [sub_eq_add_neg] using trans_impact ha hb (-1)
  have hu : |⟪b+a,v⟫| < 1/2 := by simpa using trans_impact ha hb 1
  have he : coefficient K v (b+a) = coefficient K v b := by
    simpa using transverse_coef K ha b 1
  have he' : coefficient K v (b-a) = coefficient K v b := by
    simpa [sub_eq_add_neg] using transverse_coef K ha b (-1)
  change chord (spatial v v (potential K)) _ _ _ _ = _
  rw [chord,zero_smul,add_zero,add_zero,add_zero,axis_scan K hv hu,axis_scan K hv hl,
    axis_scan K hv hb,he,he']
  unfold fluxGap potential
  ring

/-- A uniform second difference on a transverse chord, with no restriction
on its length when the axial offset stays in the observable slab. -/
theorem fluxGap_chord (K : Mollifier) (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0)
    (hb : |⟪b,v⟫| < 1/2) :
    128 * ‖a‖^2 ≤ fluxGap K v (b+a) + fluxGap K v (b-a) - 2*fluxGap K v b := by
  have h₀ : |⟪b+(0:ℝ) • v,v⟫| < 1/2 := by simpa using hb
  have hh : ∀ᶠ t : ℝ in 𝓝 0, |⟪b+t • v,v⟫| < 1/2 :=
    (along b v).eventually ((isOpen_lt (show Continuous (fun z : Space => |⟪z,v⟫|) by
      fun_prop) continuous_const).eventually_mem hb)
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have hp := potential_regular K
  rw [← chord_at_zero K hv ha hb]
  apply second_lower (f:=chord (potential K) v b a) (g:=chord (grad v (potential K)) v b a)
  · exact hh.mono fun _ ht => chord_deriv K hv ha ht hp (fun _ _ h => h)
  · exact chord_deriv K hv ha h₀ (grad_smooth hp v) (fun _ _ h => h.grad hp v)
  filter_upwards [hh,hn.eventually hh] with t hu hl
  rw [diff,chord_eq K hv ha hu,chord_eq K hv ha hl,chord_eq K hv ha h₀,zero_smul,add_zero]
  linarith only [mul_le_mul_of_nonneg_left (axial_convexity K hv hb hu hl) (sq_nonneg ‖a‖)]

private lemma unit_gap (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2)
    (x : Event) :
    scan (fun p => companion K p (1,v) x) v b - scan (fun p => field K p (1,v) x) v b =
      -(2/3) * η (1,v) x * fluxGap K v b := by
  obtain ⟨_,_,s⟩ := (stable (stable_null hv hb)).silent K
  have hf := regular K shifted_input
  have hs := ((silent_wave s hf).stress (wave_smooth hf) v x.2).integrable
    (stress_smooth (wave_smooth hf) _ _).continuous
  have hc := (silent_correction (lap_smooth hf) (silent_lap s hf) (1,v) x).integrable
    (correction_smooth (lap_smooth hf) _ _).continuous
  let Q := lap (K.avg (weighted shifted))
  have hq : ContDiff ℝ ∞ Q := lap_smooth hf
  have h₀ := silent_lap s hf
  have hz : scan (correction Q (1,v) x) v b = -η (1,v) x * fluxGap K v b := by
    have hi := (silent_d (silent_d h₀ x) (1,v)).integrable
      (d_smooth (d_smooth hq x) _).continuous
    have hj := (silent_wave h₀ hq).integrable (wave_smooth hq).continuous
    simp only [scan,correction]
    rw [integral_sub hi (hj.const_mul _),integral_const_mul]
    change scan (d (1,v) (d x Q)) v b - η (1,v) x * scan (wave Q) v b = _
    rw [scan_along (d_smooth hq x) (silent_d h₀ _),zero_sub,neg_mul]
    exact congrArg (fun z : Event → ℝ => -(η (1,v) x * scan z v b)) (lap_wave hf).symm
  have eq : stress (wave (K.avg (weighted shifted))) v x.2 =
      stress (wave (K.avg (weighted raw))) v x.2 := by rw [shifted_wave,stress_add_const]
  change scan (stress (wave (K.avg (weighted raw))) v x.2) v b -
    scan (component (K.avg (weighted raw)) (1,v) x) v b = _
  rw [← eq,← shift_component K]
  simp only [scan,component]
  rw [integral_sub hs (hc.const_mul _),integral_const_mul]
  change _ - (_ - 2/3 * scan (correction Q (1,v) x) v b) = _
  rw [hz]
  ring

private lemma scale_scan (S : Field) (p : Event) (hU : U.1 ≠ 0) (X : Event) :
    scanAlong S p U U X = U.1 * (|U.1|⁻¹ *
      scan (fun q => S q (1,speed U) X) (speed U) (base p (speed U))) := by
  have he : U.1 • ((1,speed U):Event) = U := by
    apply Prod.ext
    · change U.1 * 1 = U.1
      rw [mul_one]
    exact smul_inv_smul₀ hU _
  have hz (q : Event) : S q U X = U.1 * S q (1,speed U) X := by
    calc
      _ = S q (U.1 • ((1,speed U):Event)) X := by rw [he]
      _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  unfold scanAlong
  simp_rw [hz]
  rw [integral_const_mul,ray_integral (fun q => S q (1,speed U) X) hU]

private lemma pulse_gap (K : Mollifier) (hp : p ∈ patch)
    (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (X : Event) :
    scanAlong (companion K) p U U X - scanAlong (field K) p U U X =
      -(2/3) * |U.1|⁻¹ * η U X * fluxGap K (speed U) (base p (speed U)) := by
  have ha := abs_pos.mpr hU
  have hv : ‖speed U‖ = 1 := by rw [speed_eq,hn,div_self ha.ne']
  have he : η U X = U.1 * η (1,speed U) X := by
    simp only [η,speed,real_inner_smul_left,one_mul]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hU,one_mul]
  rw [scale_scan _ p hU,scale_scan _ p hU,← mul_sub,← mul_sub,
    unit_gap K hv (impact_patch hp hv) X,he]
  ring

theorem flux_difference (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (X : Event) :
    scanAlong (augmented (companion K) c) p U U X - scanAlong (augmented (field K) c) p U U X =
      -(2/3) * |U.1|⁻¹ * η U X * fluxGap K (speed U) (base p (speed U)) := by
  have hs := (((shell K).light p hp U hU hn).1 U X).2
  have ht := (((model K).light p hp U hU hn).1 U X).2
  have hd := (Dust.light_int hp hU hn U X).const_mul c
  rw [← pulse_gap K hp hU hn X]
  simp only [scanAlong,augmented_apply]
  rw [integral_add hs hd,integral_add ht hd,add_sub_add_right_eq_sub]

/-- Compare only the mixed reading on three equally spaced parallel null lines. -/
def response (S : Field) (p U X : Event) (a : Space) :=
  scanAlong S (p+(0,a)) U U X + scanAlong S (p-(0,a)) U U X - 2*scanAlong S p U U X

theorem response_bound (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hu : p+(0,a) ∈ patch) (hl : p-(0,a) ∈ patch)
    (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (ha : ⟪a,speed U⟫ = 0) (X : Event) :
    256/3 * |U.1|⁻¹ * |η U X| * ‖a‖^2 ≤
      |response (augmented (companion K) c) p U X a -
       response (augmented (field K) c) p U X a| := by
  let v := speed U
  have hv : ‖v‖ = 1 := by unfold v; rw [speed_eq,hn,div_self (abs_ne_zero.mpr hU)]
  let b := base p v
  let k := -(2/3) * |U.1|⁻¹ * η U X
  have he : response (augmented (companion K) c) p U X a -
      response (augmented (field K) c) p U X a =
      k * (fluxGap K v (b+a) + fluxGap K v (b-a) - 2*fluxGap K v b) := by
    have hu' := flux_difference K c hu hU hn X
    have hl' := flux_difference K c hl hU hn X
    have hp' := flux_difference K c hp hU hn X
    have eb : base (p+(0,a)) (speed U) = b+a := by
      change p.2+a-(p.1+0) • v = p.2-p.1 • v+a
      rw [add_zero]
      abel
    have eb' : base (p-(0,a)) (speed U) = b-a := by
      change p.2-a-(p.1-0) • v = p.2-p.1 • v-a
      rw [sub_zero]
      abel
    rw [eb] at hu'
    rw [eb'] at hl'
    unfold response k
    unfold b at hu' hl' ⊢
    unfold v at *
    linarith only [hu',hl',hp']
  rw [he,abs_mul]
  have hd := fluxGap_chord K hv ha (impact_patch hp hv)
  have he' : 256/3 * |U.1|⁻¹ * |η U X| * ‖a‖^2 = |k| * (128*‖a‖^2) := by
    simp only [k,abs_mul,abs_inv,abs_abs,abs_neg,abs_of_pos (show (0:ℝ) < 2/3 by norm_num)]
    ring
  rw [he']
  exact mul_le_mul_of_nonneg_left (hd.trans (le_abs_self _)) (abs_nonneg _)

theorem response_iff (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hu : p+(0,a) ∈ patch) (hl : p-(0,a) ∈ patch)
    (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (ha : ⟪a,speed U⟫ = 0)
    (hne : a ≠ 0) (X : Event) :
    response (augmented (companion K) c) p U X a =
      response (augmented (field K) c) p U X a ↔ η U X = 0 := by
  constructor
  · intro h
    by_contra hx
    have hc := response_bound K c hp hu hl hU hn ha X
    rw [h,sub_self,abs_zero] at hc
    exact (not_le.mpr (by positivity)) hc
  intro hx
  have he (o : Event) (ho : o ∈ patch) :=
    ((same_flux K).add (shell K) (model K).shell c) o ho U hU hn X hx
  rw [response,response,he _ hu,he _ hl,he _ hp]

theorem local_flux_iff (K : Mollifier) (c : ℝ) (hp : p ∈ patch)
    (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (X : Event) :
    (∀ᶠ o in 𝓝 p, scanAlong (augmented (companion K) c) o U U X =
      scanAlong (augmented (field K) c) o U U X) ↔ η U X = 0 := by
  constructor
  · intro hx
    let v := speed U
    have hv : ‖v‖ = 1 := by unfold v; rw [speed_eq,hn,div_self (abs_ne_zero.mpr hU)]
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, screenProj (axes i) v ≠ 0 := by
      by_contra! h
      have hm := screenProj_mass hv
      simp only [h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        Finset.sum_const_zero] at hm
      norm_num at hm
    let a := screenProj (axes i) v
    have hc : Tendsto (fun t : ℝ => p+(0,t • a)) (𝓝 0) (𝓝 p) := by
      have hh : Continuous (fun t : ℝ => p+((0,t • a):Event)) := by fun_prop
      simpa only [zero_smul,show ((0,0):Event) = 0 from rfl,add_zero,sub_zero] using hh.tendsto 0
    have hd : Tendsto (fun t : ℝ => p-(0,t • a)) (𝓝 0) (𝓝 p) := by
      have hh : Continuous (fun t : ℝ => p-((0,t • a):Event)) := by fun_prop
      simpa only [zero_smul,show ((0,0):Event) = 0 from rfl,add_zero,sub_zero] using hh.tendsto 0
    have hz := (patch_open.eventually_mem hp).and hx
    have he := ((hc.eventually hz).and (hd.eventually hz)).filter_mono
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    obtain ⟨s,hs,⟨h₁,h₂⟩,h₃,h₄⟩ := ((eventually_mem_nhdsWithin).and he).exists
    have ha : ⟪s • a,speed U⟫ = 0 := by
      rw [real_inner_smul_left,screenProj_orth hv,mul_zero]
    apply (response_iff K c hp h₁ h₃ hU hn ha (smul_ne_zero (show s ≠ 0 from hs) hi) X).mp
    rw [response,response,h₂,h₄,hx.self_of_nhds]
  intro hx
  filter_upwards [patch_open.eventually_mem hp] with o ho
  exact ((same_flux K).add (shell K) (model K).shell c) o ho U hU hn X hx

theorem open_flux_iff (K : Mollifier) (c : ℝ)
    (hU : U.1 ≠ 0) (hn : ‖U.2‖ = |U.1|) (X : Event)
    {O : Set Event} (ho : IsOpen O) (he : O.Nonempty) (hs : O ⊆ patch) :
    (∀ o ∈ O, scanAlong (augmented (companion K) c) o U U X =
      scanAlong (augmented (field K) c) o U U X) ↔ η U X = 0 := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := he
    exact (local_flux_iff K c (hs hp) hU hn X).mp
      ((ho.eventually_mem hp).mono fun q hq => h q hq)
  exact fun hx o h₀ => ((same_flux K).add (shell K) (model K).shell c) o (hs h₀) U hU hn X hx

def SharpFlux (S T : Field) :=
  ∀ (U : Event), U.1 ≠ 0 → ‖U.2‖ = |U.1| → ∀ (X : Event),
    (∀ (p : Event) (a : Space), p ∈ patch → p+(0,a) ∈ patch → p-(0,a) ∈ patch →
       ⟪a,speed U⟫ = 0 → a ≠ 0 →
       256/3 * |U.1|⁻¹ * |η U X| * ‖a‖^2 ≤ |response S p U X a - response T p U X a| ∧
       (response S p U X a = response T p U X a ↔ η U X = 0)) ∧
    (∀ O : Set Event, IsOpen O → O.Nonempty → O ⊆ patch →
       ((∀ o ∈ O, scanAlong S o U U X = scanAlong T o U U X) ↔ η U X = 0))

/-- Exact inverse ambiguity with the full orthogonal test space and no
larger space of fixed probe vectors on any nonempty open patch. -/
theorem sharp_inverse_iff {A B C D : ℝ → ℝ}
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0))
    (hc : MonotoneOn C (Ici 0)) (hd : MonotoneOn D (Ici 0)) :
    ((∃ S T, Family S T A B C D ∧ SharpFlux S T ∧
        ∀ c : ℝ, SharpFlux (augmented S c) (augmented T c)) ↔
      AreaCosts A B ∧ CoversCosts C D) ∧
    (∀ ε > (0:ℝ), (∃ S T, PositivePair S T ε ∧ Fits S T A B C D ∧ SharpFlux S T) ↔
      AreaCosts A B ∧ CoversCosts C D) := by
  have he (h : AreaCosts A B ∧ CoversCosts C D) : ∃ S T, Family S T A B C D ∧
      SharpFlux S T ∧ ∀ c : ℝ, SharpFlux (augmented S c) (augmented T c) := by
    obtain ⟨K⟩ := mollifier_exists
    have hh (c : ℝ) : SharpFlux (augmented (companion K) c) (augmented (field K) c) :=
      fun _ hu hn X => ⟨fun _ _ hp h₁ h₂ ha hz => ⟨response_bound K c hp h₁ h₂ hu hn ha X,
        response_iff K c hp h₁ h₂ hu hn ha hz X⟩,
        fun _ ho hx hs => open_flux_iff K c hu hn X ho hx hs⟩
    exact ⟨_,_,realization K h.1 h.2,by simpa [augmented] using hh 0,hh⟩
  have hi := inverse_iff ha hb hc hd
  refine ⟨⟨?_,he⟩,?_⟩
  · rintro ⟨_,_,h,_,_⟩
    exact hi.1.mp ⟨_,_,h⟩
  intro ε hε
  constructor
  · rintro ⟨_,_,h,hf,_⟩
    exact (hi.2.2 ε hε).mp ⟨_,_,h,hf⟩
  intro h
  obtain ⟨_,_,hT,_,hh⟩ := he h
  obtain ⟨c,_,hx,hf⟩ := hT.positive ε hε
  exact ⟨_,_,hx,hf,hh c⟩

#print axioms sharp_inverse_iff
#print axioms axial_convexity
#print axioms fluxGap_chord
#print axioms response_bound
#print axioms response_iff
#print axioms flux_difference
#print axioms local_flux_iff
#print axioms open_flux_iff

end Gravity.Flash.Pulse.Twins
