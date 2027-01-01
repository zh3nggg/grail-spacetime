import Gpt.GravityAuditPulseResolution

/-!
Arbitrary-order time differentiation, with the null sign retained.
The null scan is a sum of two elementary poles; derivatives can be
integrated against the same compact kernel on any strict subslab.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Higher
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

private def pole (n : ℕ) (u : ℝ) :=
  (u⁻¹)^(n+1) + ((n:ℝ)+1)*(u⁻¹)^(n+2)

def axial (n : ℕ) (x : ℝ) :=
  (n.factorial:ℝ)/4 * (pole n (1-x) + (-1:ℝ)^n * pole n (1+x))

private theorem axial_zero {x : ℝ} (h : |x| < 1) :
    axial 0 x = ((1-x^2)⁻¹)^2 := by
  have hn : 0 < 1-x := by linarith [(abs_lt.mp h).2]
  have hp : 0 < 1+x := by linarith [(abs_lt.mp h).1]
  have he : 1-x^2 = (1-x)*(1+x) := by ring
  norm_num [axial,pole,he]
  field_simp
  ring

private theorem pole_deriv (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (pole n) (-((n:ℝ)+1)*pole (n+1) u) u := by
  have he := (hasDerivAt_id' u).inv hu.ne'
  have hh := (he.pow (n+1)).add ((he.pow (n+2)).const_mul ((n:ℝ)+1))
  convert hh using 1
  · rfl
  simp only [Pi.inv_apply,pole,Nat.cast_succ,Nat.add_sub_cancel,
    show n+2-1 = n+1 by omega,div_eq_mul_inv,← inv_pow]
  simp only [pow_succ]
  ring

theorem axial_deriv (n : ℕ) {x : ℝ} (h : |x| < 1) :
    HasDerivAt (axial n) (axial (n+1) x) x := by
  have hn : 0 < 1-x := by linarith [(abs_lt.mp h).2]
  have hp : 0 < 1+x := by linarith [(abs_lt.mp h).1]
  have h₀ := (pole_deriv n hn).comp x ((hasDerivAt_id' x).const_sub 1)
  have h₁ := (pole_deriv n hp).comp x ((hasDerivAt_id' x).const_add 1)
  have hh := (h₀.add (h₁.const_mul ((-1:ℝ)^n))).const_mul ((n.factorial:ℝ)/4)
  convert hh using 1
  · rfl
  simp only [axial,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  ring

private theorem pole_nonneg (n : ℕ) {u : ℝ} (hu : 0 < u) : 0 ≤ pole n u := by
  unfold pole
  positivity

private theorem pole_lower (n : ℕ) {u : ℝ} (hu : 0 < u) (hh : u ≤ 1) :
    (n:ℝ)+2 ≤ pole n u := by
  have hx : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hh
  have h₀ : 1 ≤ (u⁻¹)^(n+1) := one_le_pow₀ hx
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ (u⁻¹)^(n+2) from one_le_pow₀ hx) (show (0:ℝ) ≤ n+1 by positivity)
  unfold pole
  linarith

theorem axial_even (n : ℕ) (hn : Even n) (hl : 2 ≤ n) {x : ℝ} (hx : |x| < 1) :
    1 ≤ axial n x := by
  have hu : 0 < 1-x := by linarith [(abs_lt.mp hx).2]
  have hv : 0 < 1+x := by linarith [(abs_lt.mp hx).1]
  have h₀ := pole_nonneg n hu
  have h₁ := pole_nonneg n hv
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hl
  have hw : (4:ℝ) ≤ pole n (1-x) + pole n (1+x) := by
    rcases le_total 0 x with h|h
    · linarith [pole_lower n hu (by linarith)]
    linarith [pole_lower n hv (by linarith)]
  have he : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [axial,hn.neg_one_pow,one_mul]
  have hb := mul_le_mul he hw (by norm_num) (by positivity)
  linarith

private theorem pole_mono (n : ℕ) {u : ℝ} (hu : 0 < u) (hh : u ≤ 2) :
    pole n u ≤ 2 * pole (n+1) u := by
  have he : 1 ≤ 2*u⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ hu]; linarith
  have h₀ := mul_le_mul_of_nonneg_left he (show 0 ≤ (u⁻¹)^(n+1) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ ((n:ℝ)+1)*(u⁻¹)^(n+2) by positivity)
  simp only [pole,Nat.cast_succ,pow_succ] at *
  linarith [show 0 ≤ (u⁻¹)^n*u⁻¹*u⁻¹*u⁻¹ by positivity]

/-- Add an even derivative of strictly higher order to dominate either
sign in the leading derivative, retaining the leading timelike moment. -/
def reserve (n : ℕ) := if Even n then n+2 else n+1

lemma reserve_gt (n : ℕ) : n < reserve n := by unfold reserve; split <;> omega

lemma reserve_even (n : ℕ) : Even (reserve n) := by
  unfold reserve
  split
  · exact Even.add ‹Even n› (by decide)
  rwa [Nat.even_add_one]

theorem axial_sum (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    1 ≤ axial n x + 4*axial (reserve n) x := by
  have hu : 0 < 1-x := by linarith [(abs_lt.mp hx).2]
  have hv : 0 < 1+x := by linarith [(abs_lt.mp hx).1]
  have h₀ := pole_nonneg n hu
  have h₁ := pole_nonneg n hv
  have hm := reserve_even n
  have hh : 2 ≤ reserve n := by
    have := reserve_gt n
    rw [Nat.even_iff] at hm
    omega
  have he := axial_even _ hm hh hx
  by_cases hn : Even n
  · have hl : 0 ≤ axial n x := by
      rw [axial,hn.neg_one_pow,one_mul]
      positivity
    linarith
  have ho : Odd n := Nat.not_even_iff_odd.mp hn
  have hc : reserve n = n+1 := by simp [reserve,hn]
  rw [hc] at he ⊢
  have hz : -axial n x ≤ 2 * axial (n+1) x := by
    have hs : pole n (1+x)-pole n (1-x) ≤
        2*(pole (n+1) (1-x)+pole (n+1) (1+x)) := by
      linarith [pole_mono n hv (by linarith [(abs_lt.mp hx).2]),pole_nonneg (n+1) hu]
    have hr : (n.factorial:ℝ)/4 ≤ ((n+1).factorial:ℝ)/4 := by
      gcongr
      exact Nat.le_succ n
    have hw := mul_le_mul_of_nonneg_left hs (show 0 ≤ (n.factorial:ℝ)/4 by positivity)
    have hw' := mul_le_mul_of_nonneg_right hr
      (add_nonneg (pole_nonneg (n+1) hu) (pole_nonneg (n+1) hv))
    rw [axial,axial,ho.neg_one_pow,(show Even (n+1) from hc ▸ hm).neg_one_pow]
    linarith only [hw,hw']
  linarith

variable {b v : Space} {P Q : Event → ℝ} {R : ℝ}

def phase (v b : Space) (q : Event) := ⟪impact v b q,v⟫

lemma phase_add (hv : ‖v‖ = 1) (b : Space) (t : ℝ) (q : Event) :
    phase v (b+t • v) q = phase v b q+t := by
  simp only [phase,impact,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  ring

def average (K : Mollifier) (n : ℕ) (v b : Space) :=
  ∫ q, K.k q * axial n (phase v b q)

private lemma meas (K : Mollifier) (n : ℕ) (v b : Space) :
    Measurable (fun q => K.k q * axial n (phase v b q)) := by
  have hk := K.smooth.continuous.measurable
  unfold axial pole phase impact
  fun_prop

private lemma uniform (K : Mollifier) (n : ℕ) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    ∃ r M : ℝ, 0 < r ∧ ∀ q : Event, K.k q ≠ 0 → ∀ t : ℝ, |t| ≤ r →
      |phase v b q + t| < 1 ∧ ‖axial n (phase v b q+t)‖ ≤ M := by
  let c := |⟪b,v⟫|+1/2
  let r := (1-c)/2
  have hr : 0 < r := by unfold r c; linarith
  have hh : c+r < 1 := by unfold r c; linarith
  have hc : ContinuousOn (axial n) (Icc (-(c+r)) (c+r)) :=
    fun z hz => (axial_deriv n ((abs_le.mpr hz).trans_lt hh)).continuousAt.continuousWithinAt
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨r,M,hr,?_⟩
  intro q hq t ht
  have hx : |phase v b q + t| ≤ c+r :=
    (abs_add_le _ _).trans (add_le_add (inner_impact hv (K.domain q hq) b) ht)
  exact ⟨hx.trans_lt hh,hm _ (abs_le.mp hx)⟩

theorem avg_int (K : Mollifier) (n : ℕ) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    Integrable (fun q => K.k q * axial n (phase v b q)) := by
  obtain ⟨r,M,hr,hm⟩ := uniform K n hv hb
  apply (K.integrable.norm.mul_const M).mono' (meas K n v b).aestronglyMeasurable
  filter_upwards with q
  by_cases hk : K.k q = 0
  · simp [hk]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using
    (hm q hk 0 (by simpa using hr.le)).2) (norm_nonneg _)

theorem avg_deriv (K : Mollifier) (n : ℕ) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    HasDerivAt (fun t : ℝ => average K n v (b+t • v)) (average K (n+1) v b) 0 := by
  obtain ⟨r,M,hr,hm⟩ := uniform K (n+1) hv hb
  let F (i : ℕ) (t : ℝ) (q : Event) := K.k q * axial i (phase v (b+t • v) q)
  have he (i : ℕ) : F i 0 = (fun q => K.k q * axial i (phase v b q)) := by
    funext q; simp only [F,zero_smul,add_zero]
  have hi : Integrable (F n 0) := by rw [he]; exact avg_int K n hv hb
  have hh : ∀ᵐ q, ∀ t ∈ Icc (-r) r, ‖F (n+1) t q‖ ≤ ‖K.k q‖ * M := by
    filter_upwards with q
    intro t ht
    by_cases hq : K.k q = 0
    · simp [F,hq]
    unfold F
    rw [phase_add hv,norm_mul]
    exact mul_le_mul_of_nonneg_left (hm q hq t (abs_le.mpr ht)).2 (norm_nonneg _)
  have hd : ∀ᵐ q, ∀ t ∈ Icc (-r) r, HasDerivAt (fun s => F n s q) (F (n+1) t q) t := by
    filter_upwards with q
    intro t ht
    by_cases hq : K.k q = 0
    · simpa only [F,hq,zero_mul] using! hasDerivAt_const t (0:ℝ)
    have h₀ := axial_deriv n (hm q hq t (abs_le.mpr ht)).1
    have h₁ := (h₀.comp t ((hasDerivAt_id' t).const_add (phase v b q))).const_mul (K.k q)
    simpa only [F,phase_add hv,Function.comp_def,mul_one] using! h₁
  have hx := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F n) (F':=F (n+1))
    (Icc_mem_nhds (neg_neg_of_pos hr) hr)
    (Eventually.of_forall fun s => (meas K n v (b+s • v)).aestronglyMeasurable)
    hi (meas K (n+1) v (b+(0:ℝ) • v)).aestronglyMeasurable hh
    (K.integrable.norm.mul_const M) hd).2
  rw [he (n+1)] at hx
  exact hx

theorem avg_zero (K : Mollifier) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    average K 0 v b = coefficient K v b := by
  apply integral_congr_ae
  filter_upwards with q
  by_cases hk : K.k q = 0
  · simp [hk]
  have hx : |phase v b q| < 1 :=
    (inner_impact hv (K.domain q hk) b).trans_lt (by linarith)
  rw [axial_zero hx]
  rfl

theorem avg_sum (K : Mollifier) (n : ℕ) (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    1 ≤ average K n v b + 4*average K (reserve n) v b := by
  unfold average
  rw [← integral_const_mul,← integral_add (avg_int K n hv hb)
    ((avg_int K (reserve n) hv hb).const_mul 4)]
  apply le_trans K.unit.ge
  apply integral_mono K.integrable ((avg_int K n hv hb).add
    ((avg_int K (reserve n) hv hb).const_mul 4))
  intro q
  by_cases hk : K.k q = 0
  · simp [hk]
  have hx : |phase v b q| < 1 :=
    (inner_impact hv (K.domain q hk) b).trans_lt (by linarith)
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left (axial_sum n hx) (K.nonneg q)]

/-- Use minus the time derivative so the axial offset increases. -/
def rise (n : ℕ) (F : Event → ℝ) : Event → ℝ := (d (-clock))^[n] F

@[simp] theorem rise_zero (F : Event → ℝ) : rise 0 F = F := rfl

theorem rise_succ (n : ℕ) (F : Event → ℝ) :
    rise (n+1) F = d (-clock) (rise n F) :=
  Function.iterate_succ_apply' _ _ _

theorem rise_smooth (n : ℕ) (h : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (rise n P) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [rise_succ]; exact d_smooth ih _

theorem rise_packet (n : ℕ) (h : Packet P) : Packet (rise n P) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [rise_succ]; exact ih.jet _

theorem rise_silent (n : ℕ) (h : Silent P v b R) : Silent (rise n P) v b R := by
  induction n with
  | zero => exact h
  | succ n ih => rw [rise_succ]; exact silent_d ih _

theorem rise_d (n : ℕ) (h : ContDiff ℝ ∞ P) (u : Event) :
    rise n (d u P) = d u (rise n P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rise_succ,ih,rise_succ,d_comm (rise_smooth n h)]

theorem rise_lap (n : ℕ) (h : ContDiff ℝ ∞ P) :
    rise n (lap P) = lap (rise n P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rise_succ,ih,rise_succ,d_lap (rise_smooth n h)]

theorem rise_wave (n : ℕ) (h : ContDiff ℝ ∞ P) :
    rise n (wave P) = wave (rise n P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rise_succ,ih,rise_succ,d_wave (rise_smooth n h)]

theorem rise_lin (n : ℕ) (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q) (c : ℝ) :
    rise n (fun p => P p-c*Q p) = (fun p => rise n P p-c*rise n Q p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rise_succ,ih,d_lin (rise_smooth n hp) (rise_smooth n hq)]
    simp only [rise_succ]

theorem rise_step (h : ContDiff ℝ ∞ P) (hs : Silent P v b R) :
    HasDerivAt (fun t : ℝ => scan P v (b+t • v)) (scan (d (-clock) P) v b) 0 := by
  have he : base (-clock) v = v := by simp [base,clock]
  rw [scan_d h hs,he]
  have hx : Silent P v (b+(0:ℝ) • v) R := by simpa using hs
  simpa only [zero_smul,add_zero] using scan_deriv h hx

theorem rise_equal (n : ℕ) (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q)
    (hs : ∀ b, |⟪b,v⟫| < 1/2 → ∃ R, Silent P v b R)
    (ht : ∀ b, |⟪b,v⟫| < 1/2 → ∃ R, Silent Q v b R)
    (he : ∀ b, |⟪b,v⟫| < 1/2 → scan P v b = scan Q v b)
    (hb : |⟪b,v⟫| < 1/2) : scan (rise n P) v b = scan (rise n Q) v b := by
  induction n generalizing b with
  | zero => exact he _ hb
  | succ n ih =>
    obtain ⟨_,h₀⟩ := hs _ hb
    obtain ⟨_,h₁⟩ := ht _ hb
    have hh : ∀ᶠ t : ℝ in 𝓝 0, |⟪b+t • v,v⟫| < 1/2 :=
      (Twins.along b v).eventually ((isOpen_lt (show Continuous (fun z : Space => |⟪z,v⟫|) by
        fun_prop) continuous_const).eventually_mem hb)
    rw [rise_succ,rise_succ]
    exact (rise_step (rise_smooth n hp) (rise_silent n h₀)).unique
      ((rise_step (rise_smooth n hq) (rise_silent n h₁)).congr_of_eventuallyEq
        (hh.mono fun _ ht => ih ht))

theorem rise_scan (K : Mollifier) (n : ℕ) (hv : ‖v‖ = 1) (hp : ContDiff ℝ ∞ P)
    (hs : ∀ b, |⟪b,v⟫| < 1/2 → ∃ R, Silent P v b R)
    (he : ∀ b, |⟪b,v⟫| < 1/2 → scan P v b = -64*coefficient K v b)
    (hb : |⟪b,v⟫| < 1/2) : scan (rise n P) v b = -64*average K n v b := by
  induction n generalizing b with
  | zero => rw [rise_zero,avg_zero K hv hb,he b hb]
  | succ n ih =>
    obtain ⟨_,h₀⟩ := hs _ hb
    have hh : ∀ᶠ t : ℝ in 𝓝 0, |⟪b+t • v,v⟫| < 1/2 :=
      (Twins.along b v).eventually ((isOpen_lt (show Continuous (fun z : Space => |⟪z,v⟫|) by
        fun_prop) continuous_const).eventually_mem hb)
    rw [rise_succ]
    exact (rise_step (rise_smooth n hp) (rise_silent n h₀)).unique
      (((avg_deriv K n hv hb).const_mul (-64)).congr_of_eventuallyEq (hh.mono fun _ ht => ih ht))

/-- Combined potential giving the prescribed leading order and retaining
a strictly negative zeroth light scan. -/
def raiseBy (n : ℕ) (F : Event → ℝ) : Event → ℝ :=
  fun p => rise n F p - (-4) * rise (reserve n) F p

theorem raise_smooth (n : ℕ) (h : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (raiseBy n P) :=
  (rise_smooth n h).sub (contDiff_const.mul (rise_smooth _ h))

theorem raise_packet (n : ℕ) (h : Packet P) : Packet (raiseBy n P) :=
  (rise_packet n h).lin (rise_packet _ h) _

theorem raise_silent (n : ℕ) (h : Silent P v b R) : Silent (raiseBy n P) v b R :=
  silent_lin (rise_silent n h) (rise_silent _ h) _

theorem raise_d (n : ℕ) (h : ContDiff ℝ ∞ P) (u : Event) :
    d u (raiseBy n P) = raiseBy n (d u P) := by
  unfold raiseBy
  rw [d_lin (rise_smooth n h) (rise_smooth _ h),rise_d n h,rise_d _ h]

theorem raise_lap (n : ℕ) (h : ContDiff ℝ ∞ P) :
    lap (raiseBy n P) = raiseBy n (lap P) := by
  have he (a : Space) : spatial a a (raiseBy n P) = raiseBy n (spatial a a P) := by
    change d (0,a) (d (0,a) (raiseBy n P)) = raiseBy n (d (0,a) (d (0,a) P))
    rw [raise_d n h,raise_d n (d_smooth h _)]
  funext p
  rw [lap]
  simp only [he]
  simp only [raiseBy,rise_lap _ h,lap,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hx (i : Fin 3) (k : ℕ) : rise k (spatial (axes i) (axes i) P) =
      spatial (axes i) (axes i) (rise k P) := by
    let x : Event := (0,axes i)
    change rise k (d x (d x P)) = d x (d x (rise k P))
    rw [rise_d k (d_smooth h _),rise_d k h]
  simp only [hx]

theorem raise_lin (n : ℕ) (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q) (c : ℝ) :
    raiseBy n (fun p => P p-c*Q p) = (fun p => raiseBy n P p-c*raiseBy n Q p) := by
  funext p
  simp only [raiseBy,rise_lin n hp hq,rise_lin _ hp hq]
  ring

theorem raise_wave (n : ℕ) (h : ContDiff ℝ ∞ P) :
    wave (raiseBy n P) = raiseBy n (wave P) := by
  have he : wave P = (fun p => lap P p - 1 * d clock (d clock P) p) := by
    funext p; rw [one_mul]; rfl
  rw [he,raise_lin _ (lap_smooth h) (d_smooth (d_smooth h _) _)]
  funext p
  rw [wave,one_mul,raise_lap _ h,raise_d _ h,raise_d _ (d_smooth h _)]

theorem raise_stress (n : ℕ) (h : ContDiff ℝ ∞ P) (x y : Space) :
    stress (wave (raiseBy n P)) x y = raiseBy n (stress (wave P) x y) := by
  have hw := wave_smooth h
  rw [raise_wave n h]
  change (fun p => d (0,x) (d (0,y) (raiseBy n (wave P))) p -
    ⟪x,y⟫ * lap (raiseBy n (wave P)) p) = _
  rw [raise_d n hw,raise_d n (d_smooth hw _),raise_lap n hw,
    ← raise_lin n (d_smooth (d_smooth hw _) _) (lap_smooth hw)]
  rfl

theorem raise_component (n : ℕ) (h : ContDiff ℝ ∞ P) (x y : Event) :
    component (raiseBy n P) x y = raiseBy n (component P x y) := by
  have hl := lap_smooth h
  have he : correction (lap (raiseBy n P)) x y = raiseBy n (correction (lap P) x y) := by
    rw [raise_lap n h]
    unfold correction
    rw [raise_d n hl,raise_d n (d_smooth hl _),raise_wave n hl,
      ← raise_lin n (d_smooth (d_smooth hl _) _) (wave_smooth hl)]
  unfold component
  rw [raise_stress n h,he,
    ← raise_lin n (stress_smooth (wave_smooth h) _ _) (correction_smooth hl _ _)]

theorem raise_scan (n : ℕ) (h : ContDiff ℝ ∞ P) (hs : Silent P v b R) :
    scan (raiseBy n P) v b = scan (rise n P) v b + 4*scan (rise (reserve n) P) v b := by
  have hi (j : ℕ) := (rise_silent j hs).integrable (rise_smooth j h).continuous
  simp only [scan,raiseBy]
  rw [integral_sub (hi n) ((hi _).const_mul _),integral_const_mul]
  ring

open Twins

structure Base (P : Event → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  packet : Packet P
  flat : ∀ v : Space, ‖v‖ < 1 → Flat v 0 P
  low : ∀ p U : Event, ‖U.2‖ < |U.1| → ∀ j ≤ 3, moment j P p U = 0

theorem rise_flat (n : ℕ) (h : Flat v 0 P) : Flat v 0 (rise n P) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [rise_succ]; exact ih.jet _

theorem rise_low (n : ℕ) (h : Base P) (p : Event) {U : Event}
    (ht : ‖U.2‖ < |U.1|) (j : ℕ) (hj : j ≤ n+3) : moment j (rise n P) p U = 0 := by
  induction n generalizing U j with
  | zero => exact h.low p U ht j hj
  | succ n ih =>
    cases j with
    | zero =>
      have h₀ : 0 < |U.1| := (norm_nonneg _).trans_lt ht
      have hv : ‖speed U‖ < 1 := by rw [speed_eq,div_lt_one h₀]; exact ht
      simp only [moment,pow_zero,one_mul,ray_integral _ (abs_pos.mp h₀),
        (rise_flat _ (h.flat _ hv)).value,mul_zero]
    | succ j =>
      have he : (fun s : ℝ => moment j (rise n P) p (U+s • (-clock))) =ᶠ[𝓝 0]
          fun _ => (0:ℝ) := by
        have hc : Continuous (fun s : ℝ => U+s • (-clock)) := by fun_prop
        have hs : IsOpen {V : Event | ‖V.2‖ < |V.1|} :=
          isOpen_lt continuous_snd.norm continuous_fst.abs
        filter_upwards [((hs.preimage hc).eventually_mem (x:=0) (by simpa using ht))] with s h₀
        exact ih (U:=U+s • (-clock)) h₀ _ (by omega)
      rw [rise_succ]
      exact (moment_deriv j (rise_packet n h.packet) (rise_smooth n h.smooth) p ht (-clock)).unique
        ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem raise_moment (n : ℕ) (h : Base P) (p : Event) {U : Event}
    (ht : ‖U.2‖ < |U.1|) (j : ℕ) :
    moment j (raiseBy n P) p U =
    moment j (rise n P) p U - (-4) * moment j (rise (reserve n) P) p U := by
  exact moment_lin j (-4)
    (int_moment j (rise_packet n h.packet) (rise_smooth n h.smooth) p ht)
    (int_moment j (rise_packet (reserve n) h.packet) (rise_smooth _ h.smooth) p ht)

theorem raise_low (n : ℕ) (h : Base P) (p : Event) {U : Event}
    (ht : ‖U.2‖ < |U.1|) (j : ℕ) (hj : j < n+4) : moment j (raiseBy n P) p U = 0 := by
  have := reserve_gt n
  rw [raise_moment n h p ht, rise_low n h p ht _ (by omega),
    rise_low (reserve n) h p ht _ (by omega),mul_zero,sub_zero]

def multiplier : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k:ℝ)+5) * multiplier k

theorem multiplier_pos (n : ℕ) : 0 < multiplier n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [multiplier]; positivity

theorem rise_lead (n : ℕ) (h : Base P) (p : Event) :
    moment (n+4) (rise n P) p clock = multiplier n * moment 4 P p clock := by
  induction n with
  | zero => rw [multiplier,one_mul]; rfl
  | succ n ih =>
    have ht : ‖clock.2‖ < |clock.1| := by simp [clock]
    have hs := rise_packet n h.packet
    have hc := time_compact (F:=rise n P) p ht (fun _ => hs.off)
    have hd := time_compact (F:=d clock (rise n P)) p ht (fun _ => (hs.jet _).off)
    have hx : moment (n+4+1) (d (-clock) (rise n P)) p clock =
        -moment (n+4+1) (d clock (rise n P)) p clock := by
      simp only [moment,d,map_neg,mul_neg,integral_neg]
    rw [rise_succ, show n+1+4 = n+4+1 by omega,hx,
      moment_tangent (n+4) (rise_smooth n h.smooth) hc hd,ih,multiplier]
    push_cast
    ring

theorem raise_lead (n : ℕ) (h : Base P) (p : Event) :
    moment (n+4) (raiseBy n P) p clock = multiplier n * moment 4 P p clock := by
  have ht : ‖clock.2‖ < |clock.1| := by simp [clock]
  have := reserve_gt n
  rw [raise_moment n h p ht,rise_low (reserve n) h p ht _ (by omega),
    mul_zero,sub_zero,rise_lead n h p]

#print axioms axial_deriv
#print axioms axial_sum
#print axioms avg_deriv
#print axioms avg_sum
#print axioms rise_equal
#print axioms rise_scan
#print axioms raise_stress
#print axioms raise_component
#print axioms raise_low
#print axioms multiplier_pos
#print axioms raise_lead

end Gravity.Flash.Pulse.Higher
