import Gpt.GravityLaunchOptics

/-!
An exact third integration by parts. The scalar balance is
differentiated directly, so no Taylor approximation of the
oscillatory component is involved.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

variable {U V R S : ℝ → Tide}

/-- A smooth nonnegative envelope, with arbitrarily small zeros
and positive values to the right of the origin. -/
structure Alternates (F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  nonneg : ∀ t, 0 ≤ F t
  start : F 0 = 0 ∧ deriv F 0 = 0 ∧ deriv (deriv F) 0 = 0
  zeros : ∀ b > (0:ℝ), ∃ x ∈ Ioo 0 b, F x = 0
  positive : ∀ b > (0:ℝ), ∃ x ∈ Ioo 0 b, 0 < F x

def pulse (F : ℝ → ℝ) := deriv (deriv (deriv F))

theorem Alternates.regular (e : Alternates F) : ContDiff ℝ ∞ (pulse F) :=
  smooth_d (smooth_d (smooth_d e.smooth))

def balance (F : ℝ → ℝ) (q c : ℝ) (u : State) :=
  tensor u 0 1 / c + deriv (deriv F) u.1*w₀ u - deriv F u.1*w₁ u + F u.1*w₂ q u

theorem balance_rate (e : At q c (pulse F) X Y t)
    (hc : 0 < c) (hf : ContDiff ℝ ∞ F) :
    Rate X Y t (balance F q c) (fun u => F u.1*w₃ q c (pulse F) u) := by
  apply ((((e.dentry.hd.div_const c).add
    ((smooth_rate (smooth_d (smooth_d hf)) t).mul e.d₀.hd)).sub
    ((smooth_rate (smooth_d hf) t).mul e.d₁.hd)).add
    ((smooth_rate hf t).mul e.d₂.hd)).congr_deriv
  simp only [atTime,pulse]
  field_simp
  ring

theorem balance_left (hf : Alternates F) (e : Family (wave q c (pulse F)) G U V)
    (h : ℝ) :
    balance F q c (atTime (U h) (V h) 0) = -(h^2 * G h 0 1) / c := by
  obtain ⟨h₀,h₁,h₂⟩ := hf.start
  simp [balance,atTime,h₀,h₁,h₂,tensor,(e.start h).1,(e.start h).2,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem balance_right {u : State} (hu : u.2.1 = 0) (F : ℝ → ℝ) (q c : ℝ) :
    balance F q c u = F u.1*w₂ q u := by
  obtain ⟨h₀,h₁,_,_,_,he⟩ := terminal hu q c (pulse F)
  simp [balance,h₀,h₁,he]

theorem Alternates.strict {a b : ℝ → ℝ} (hf : Alternates F) (hh : 0 < h)
    (hd : ∀ t ∈ Icc 0 h, HasDerivAt a (F t*b t) t)
    (hb : ∀ t ∈ Ico 0 h, 0 < b t) : a 0 < a h := by
  have he : MonotoneOn a (Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    rw [interior_Icc] at ht
    exact mul_nonneg (hf.nonneg _) (hb t (Ioo_subset_Ico_self ht)).le
  obtain ⟨t,ht,ht'⟩ := hf.positive h hh
  by_contra! hle
  have hm : IsLocalMin a t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (he (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hh.le) ht.2.le).trans
      (hle.trans (he (left_mem_Icc.mpr hh.le) (Ioo_subset_Icc_self hs) hs.1.le))
  exact (mul_pos ht' (hb t (Ioo_subset_Ico_self ht))).ne'
    (hm.hasDerivAt_eq_zero (hd t (Ioo_subset_Icc_self ht)))

theorem Family.ordered (hf : Alternates F)
    (e : Family (wave q c (pulse F)) G U V)
    (e' : Family (wave r d (pulse F)) H R S)
    (hc : 0 < c) (hd : 0 < d) (ho : Before q c r d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 ≤ G h 0 1 → 0 < H h 0 1 := by
  filter_upwards [e.compare e' hf.regular hc.le ho,e.edge,e'.edge,
    e.bounded hf.regular,e'.bounded hf.regular,self_mem_nhdsWithin]
    with h hp ha hb he he' hh hg
  change 0<h at hh
  let x := atTime (U h) (V h)
  let y := atTime (R h) (S h)
  let l := w₂ q (x h)
  let m := w₂ r (y h)
  have hl : 0 < l := lt_trans zero_lt_one he.1
  have hm : 0 < m := lt_trans zero_lt_one he'.1
  have hu := hf.strict
    (a := fun t => l*balance F r d (y t) - m*balance F q c (x t))
    (b := fun t => l*w₃ r d (pulse F) (y t) - m*w₃ q c (pulse F) (x t)) hh
  have hv := hu (by
    intro t ht
    have hu : At q c (pulse F) (U h) (V h) t := ⟨(ha.2 t ht).1,(ha.2 t ht).2⟩
    have hs : At r d (pulse F) (R h) (S h) t := ⟨(hb.2 t ht).1,(hb.2 t ht).2⟩
    apply (((balance_rate hs hd hf.smooth).hd.const_mul l).sub
      ((balance_rate hu hc hf.smooth).hd.const_mul m)).congr_deriv
    simp only [x,y,atTime]
    ring) hp
  rw [balance_right (u := x h) ha.1,balance_right (u := y h) hb.1] at hv
  change l*balance F r d (atTime (R h) (S h) 0) -
    m*balance F q c (atTime (U h) (V h) 0) < l*(F h*m) - m*(F h*l) at hv
  rw [balance_left hf e' h,balance_left hf e h] at hv
  by_contra! hn
  have hr := mul_nonneg hl.le (div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg h) hn)) hd.le)
  have hs := mul_nonpos_of_nonneg_of_nonpos hm.le
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg h) hg)) hc.le)
  linarith

end Gravity.Plane.Grid.Amplitude
end

/-!
The measured signs reverse near the zeros and maxima of a
nonnegative envelope. Strict interlacing gives two opposite nonzero
signs somewhere in every sufficiently short window.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

variable {U V R S : ℝ → Tide}

/-- At a zero of F the normalized interior contribution is positive. -/
theorem Family.at_zero (hf : Alternates F) (e : Family (wave q c (pulse F)) G U V)
    (hq : 0 ≤ q) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), F h = 0 → 0 < G h 0 1 := by
  filter_upwards [e.positive hf.regular hq hc,e.edge,self_mem_nhdsWithin] with h hp he hh hz
  change 0<h at hh
  have hm := hf.strict (a := fun t => balance F q c (atTime (U h) (V h) t))
    (b := fun t => w₃ q c (pulse F) (atTime (U h) (V h) t)) hh
    (fun t ht => balance_rate (At.mk (he.2 t ht).1 (he.2 t ht).2) hc hf.smooth) hp
  rw [balance_right (u := atTime (U h) (V h) h) he.1,balance_left hf e h] at hm
  simp only [atTime,hz,zero_mul] at hm
  by_contra! hn
  exact (not_lt.mpr (div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg h) hn)) hc.le)) hm

/-- At a positive running maximum the terminal contribution dominates. -/
theorem Family.at_peak (hf : Alternates F) (e : Family (wave q c (pulse F)) G U V)
    (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < F h → IsMaxOn F (Icc 0 h) h → G h 0 1 < 0 := by
  filter_upwards [e.bounded hf.regular,e.edge,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with h hp he hh hl hz hm
  change 0<h at hh
  let x := atTime (U h) (V h)
  let a := fun t => balance F q c (x t)
  let b := fun t => F t*w₃ q c (pulse F) (x t)
  have hd : ∀ t ∈ Icc 0 h, HasDerivAt a (b t) t :=
    fun t ht => balance_rate (At.mk (he.2 t ht).1 (he.2 t ht).2) hc hf.smooth
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope a b hh
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hs : b t ≤ F h :=
    (mul_le_of_le_one_right (hf.nonneg t) (hp.2 t (Ioo_subset_Icc_self ht)).le).trans
      (hm (Ioo_subset_Icc_self ht))
  have hv : b t*h < F h :=
    (mul_le_mul_of_nonneg_right hs hh.le).trans_lt (mul_lt_of_lt_one_right hz hl)
  have hu : F h < F h*w₂ q (x h) := lt_mul_of_one_lt_right hz hp.1
  dsimp only [a,x] at ht'
  rw [balance_right (u := atTime (U h) (V h) h) he.1,balance_left hf e h,sub_zero,
    eq_div_iff hh.ne'] at ht'
  change b t*h = F h*w₂ q (x h) - -(h^2 * G h 0 1) / c at ht'
  by_contra! hle
  have hn := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg h) hle)) hc.le
  linarith

theorem Alternates.high_low (hf : Alternates F) {b : ℝ} (hb : 0 < b) :
    ∃ x ∈ Ioo 0 b, ∃ t ∈ Ioo 0 x, F x = 0 ∧ 0 < F t ∧ IsMaxOn F (Icc 0 t) t := by
  obtain ⟨x,hx,hx'⟩ := hf.zeros b hb
  obtain ⟨u,hu,hu'⟩ := hf.positive x hx.1
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn
    ⟨u,Ioo_subset_Icc_self hu⟩ hf.smooth.continuous.continuousOn
  have hp := hu'.trans_le (ht' (Ioo_subset_Icc_self hu))
  have hl : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hp.ne' hf.start.1)
  have hr : t < x := ht.2.lt_of_ne (by rintro rfl; exact hp.ne' hx')
  exact ⟨x,hx,t,⟨hl,hr⟩,hx',hp,fun z hz => ht' ⟨hz.1,hz.2.trans ht.2⟩⟩

theorem Family.strict_separation (hf : Alternates F)
    (e : Family (wave q c (pulse F)) G U V)
    (e' : Family (wave r d (pulse F)) H R S)
    (hg : SignalCurve (wave q c (pulse F)) 0 G)
    (hh : SignalCurve (wave r d (pulse F)) 0 H)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) (ho : Before q c r d) :
    ∃ᶠ t in 𝓝[>] (0:ℝ), G t 0 1 < 0 ∧ 0 < H t 0 1 := by
  intro he
  have ha := (e.ordered hf e' hc hd ho).and ((e.at_zero hf hq hc).and
    ((e'.at_zero hf hr hd).and ((e.at_peak hf hc).and ((e'.at_peak hf hd).and he))))
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
  obtain ⟨x,hx,t,ht,hx',ht₀,ht₁⟩ := hf.high_low hb
  have hi : Icc t x ⊆ Ioo 0 b := Icc_subset_Ioo ht.1 hx.2
  have hm : ContinuousOn (fun s => G s 0 1 + H s 0 1) (Icc t x) :=
    (((continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))).comp_continuousOn
      (hg.1.mono (hi.trans Ioo_subset_Ioi_self))).add
    (((continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))).comp_continuousOn
      (hh.1.mono (hi.trans Ioo_subset_Ioi_self)))
  have ht' := hb' (hi (left_mem_Icc.mpr ht.2.le))
  have hx'' := hb' hx
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht.2.le hm (show (0:ℝ) ∈ Icc _ _ from
    ⟨(add_neg (ht'.2.2.2.1 ht₀ ht₁) (ht'.2.2.2.2.1 ht₀ ht₁)).le,
      (add_pos (hx''.2.1 hx') (hx''.2.2.1 hx')).le⟩)
  have hv := hb' (hi hu)
  have h₀ : G u 0 1 < 0 := by
    by_contra! hu₀
    linarith [hv.1 hu₀]
  exact hv.2.2.2.2.2 ⟨h₀,by linarith⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
A single explicit smooth envelope suffices for the whole family.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

def carrier := wavelet 1 1 0

def envelope (t : ℝ) := carrier t ^ 2

theorem alternate_envelope : Alternates envelope := by
  have hc : ContDiff ℝ ∞ carrier := wavelet_smooth _ _ _
  have hz : carrier 0 = 0 := by simp [carrier,wavelet]
  have hw : deriv carrier 0 = 0 := by
    rw [carrier,(wavelet_deriv 1 1 0 0).deriv]
    simp [wavelet]
  have he : deriv envelope = fun t => 2 * carrier t * deriv carrier t := by
    funext t
    have hh := ((smooth_rate hc t).pow 2).deriv
    unfold envelope
    simpa [Pi.pow_def] using hh
  have hr (b : ℝ) (hb : 0 < b) : ∃ n : ℕ, 1/b < n*Real.pi := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((1/b)/Real.pi)
    exact ⟨n,(div_lt_iff₀ Real.pi_pos).mp hn⟩
  have hu {b z : ℝ} (hb : 0 < b) (h : 1/b < z) : z⁻¹ ∈ Ioo 0 b := by
    have h₁ : 0 < z := (by positivity : 0 < 1/b).trans h
    exact ⟨inv_pos.mpr h₁,(inv_lt_comm₀ h₁ hb).mpr (by rwa [one_div] at h)⟩
  refine ⟨hc.pow 2,fun t => sq_nonneg _,⟨by simp [envelope,hz],?_,?_⟩,?_,?_⟩
  · rw [he]; simp [hz]
  · rw [he,(((smooth_rate hc 0).const_mul 2).fun_mul (smooth_rate (smooth_d hc) 0)).deriv]
    simp [hz,hw]
  · intro b hb
    obtain ⟨n,hn⟩ := hr b hb
    exact ⟨_,hu hb hn,by simp [envelope,carrier,wavelet,Real.sin_nat_mul_pi]⟩
  intro b hb
  obtain ⟨n,hn⟩ := hr b hb
  have hh := hu hb (hn.trans (lt_add_of_pos_left _ (half_pos Real.pi_pos)))
  refine ⟨_,hh,?_⟩
  have hv := expNegInvGlue.pos_of_pos hh.1
  simp only [envelope,carrier,wavelet,inv_inv,mul_one,one_mul,Polynomial.eval_one,add_zero,
    Real.sin_add_nat_mul_pi,Real.sin_pi_div_two]
  exact sq_pos_of_ne_zero (mul_ne_zero hv.ne' (pow_ne_zero _ (by norm_num)))

theorem left_flat (hf : ∀ t ≤ (0:ℝ), f t = 0) : ∀ t ≤ 0, deriv f t = 0 := by
  intro t ht
  apply deriv_zero_of_frequently_const (c := 0)
  have he : ∀ᶠ s in 𝓝[<] t, f s = 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hf s ((show s<t from hs).le.trans ht)
  exact he.frequently.filter_mono (nhdsWithin_mono _ (show Iio t ⊆ {t}ᶜ from
    fun _ hs => ne_of_lt hs))

theorem envelope_jet : pulse envelope 0 = 0 := by
  have he (t : ℝ) (ht : t ≤ 0) : envelope t = 0 := by
    simp [envelope,carrier,wavelet,expNegInvGlue.zero_of_nonpos ht]
  exact left_flat (left_flat (left_flat he)) 0 le_rfl

theorem Alternates.pulse_nonzero (h : Alternates F) : ∃ t, pulse F t ≠ 0 := by
  by_contra! hh
  have hc := h.smooth
  have h₂ (t : ℝ) : deriv (deriv F) t = 0 :=
    (is_const_of_deriv_eq_zero ((smooth_d (smooth_d hc)).differentiable (by simp))
      hh t 0).trans h.start.2.2
  have h₁ (t : ℝ) : deriv F t = 0 :=
    (is_const_of_deriv_eq_zero ((smooth_d hc).differentiable (by simp)) h₂ t 0).trans h.start.2.1
  obtain ⟨t,_,ht⟩ := h.positive 1 zero_lt_one
  exact ht.ne' ((is_const_of_deriv_eq_zero (hc.differentiable (by simp)) h₁ t 0).trans h.start.1)

end Gravity.Plane.Grid.Amplitude
end

/-!
The single contrast on four fixed null firing events orders at once
the radiation parameter and the amplitude of the Weyl part.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

/-- One observed bit at each synchronized receiver phase. -/
def Seen (q c : ℝ) (F : ℝ → ℝ) (h : ℝ) :=
  contrast (wave q c (pulse F)) 0 h gate

/-- Inclusion modulo agreement on the germ at the right of zero. -/
def Included (q c r d : ℝ) (F : ℝ → ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), Seen q c F h → Seen r d F h

theorem strict_bits (hf : Alternates F) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hc : 0 < c) (hd : 0 < d) (ho : Before q c r d) :
    Included q c r d F ∧ ∃ᶠ h in 𝓝[>] (0:ℝ), ¬Seen q c F h ∧ Seen r d F h := by
  have ha := (wave_smooth q c hf.regular).continuous
  have hb := (wave_smooth r d hf.regular).continuous
  have hs := wave_symm q c (pulse F)
  have ht := wave_symm r d (pulse F)
  obtain ⟨G,hg⟩ := signal_curve ha hs 0
  obtain ⟨H,hh⟩ := signal_curve hb ht 0
  obtain ⟨U,V,he⟩ := family ha hs hg
  obtain ⟨R,S,he'⟩ := family hb ht hh
  constructor
  · unfold Included Seen
    filter_upwards [he.ordered hf he' hc hd ho,hg.2.2,hh.2.2] with t hp hu hv
    rw [gate_iff hu,gate_iff hv]
    exact fun hn => hp hn.le
  have hl := he.strict_separation hf he' hg hh hq hr hc hd ho
  refine (hl.and_eventually (hg.2.2.and hh.2.2)).mono (fun t hz => ?_)
  rw [Seen,Seen,gate_iff hz.2.1,gate_iff hz.2.2]
  exact ⟨not_lt.mpr hz.1.1.le,hz.1.2⟩

theorem inclusion_iff (hf : Alternates F) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hc : 0 < c) (hd : 0 < d) :
    Included q c r d F ↔ q < r ∨ (q = r ∧ c ≤ d) := by
  constructor
  · intro h
    by_contra hn
    have hu : Before r d q c := by unfold Before; grind
    exact (strict_bits hf hr hq hd hc hu).2 (h.mono fun _ hx he => he.1 (hx he.2))
  intro h
  by_cases hh : q = r ∧ c = d
  · obtain ⟨rfl,rfl⟩ := hh
    exact Eventually.of_forall fun _ h => h
  exact (strict_bits hf hq hr hc hd (by unfold Before; grind)).1

theorem bits_iff (hf : Alternates F) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hc : 0 < c) (hd : 0 < d) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), Seen q c F h ↔ Seen r d F h) ↔ q = r ∧ c = d := by
  constructor
  · intro hh
    have ha := (inclusion_iff hf hq hr hc hd).mp (hh.mono fun _ e => e.mp)
    have hb := (inclusion_iff hf hr hq hd hc).mp (hh.mono fun _ e => e.mpr)
    grind
  rintro ⟨rfl,rfl⟩
  exact Eventually.of_forall fun _ => Iff.rfl

theorem books_iff (hf : Alternates F) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hc : 0 < c) (hd : 0 < d) :
    (∀ᶠ h in 𝓝[>] (0:ℝ),
      BinaryBook (wave q c (pulse F)) (wave r d (pulse F)) (four gate) 0 h) ↔
      q = r ∧ c = d := by
  constructor
  · intro hh
    exact (bits_iff hf hq hr hc hd).mp (hh.mono fun _ he => ⟨he.contrast,he.symm.contrast⟩)
  rintro ⟨rfl,rfl⟩
  exact Eventually.of_forall fun _ => ⟨Equiv.refl _,fun _ _ _ _ => Iff.rfl⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
Eliminate global rescalings of the affine phase. Any surjective
smooth local isometry must preserve both parameters separately.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

open Invariant

theorem affine_contraction (hf : Continuous f) (ha : |a| < 1)
    (he : ∀ t, f (a*t+b) = f t) : ∀ t, f t = f 0 := by
  let z := b/(1-a)
  have hz : a*z+b = z := by
    have hh : 1-a ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_abs_self a) ha).ne'
    unfold z
    field_simp
    ring
  have hh (t : ℝ) (n : ℕ) : f (a^n*(t-z)+z) = f t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show a^(n+1)*(t-z)+z = a*(a^n*(t-z)+z)+b by rw [pow_succ]; linear_combination -hz,
        he,ih]
  have hv (t : ℝ) : f z = f t := by
    have hl := (((tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).mul_const (t-z)).add_const z)
    simp only [zero_mul,zero_add] at hl
    have ht := hf.continuousAt.tendsto.comp hl
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun n => (hh t n).symm))
  exact fun t => (hv t).symm.trans (hv 0)

theorem affine_self (hf : Continuous f) (hn : ∃ t, f t ≠ f 0) (ha : a ≠ 0)
    (he : ∀ t, f (a*t+b) = f t) : a^2 = 1 := by
  obtain ⟨t,ht⟩ := hn
  rcases lt_trichotomy |a| 1 with h|h|h
  · exact (ht (affine_contraction hf h he t)).elim
  · rw [← sq_abs,h,one_pow]
  have hw : |a⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h
  have hu (s : ℝ) : f (a⁻¹*s + -(a⁻¹*b)) = f s := by
    rw [← he (a⁻¹*s + -(a⁻¹*b)),show a*(a⁻¹*s + -(a⁻¹*b))+b = s by field_simp; ring]
  exact (ht (affine_contraction hf hw hu t)).elim

theorem rotate_invariants (hR : M * Mᵀ = 1) (N : Mat 2) (a : ℝ) :
    (rotate a M N).trace = (a^2)⁻¹*N.trace ∧
    (rotate a M N).det = ((a^2)⁻¹)^2*N.det := by
  change ((a^2)⁻¹ • (M * N * Mᵀ)).trace = _ ∧ ((a^2)⁻¹ • (M * N * Mᵀ)).det = _
  have hz : M.det * Mᵀ.det = 1 := by rw [← Matrix.det_mul,hR,det_one]
  constructor
  · rw [Matrix.trace_smul,Matrix.trace_mul_cycle,mul_eq_one_comm.mp hR,Matrix.one_mul,smul_eq_mul]
  rw [Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,Matrix.det_mul,mul_right_comm M.det,hz,one_mul]

theorem wave_nonzero (q : ℝ) (hc : 0 < c) (f : ℝ → ℝ) (t : ℝ) : wave q c f t ≠ 0 := by
  intro he
  have h₀ := congrArg (fun M : Mat 2 => M 0 0) he
  have h₁ := congrArg (fun M : Mat 2 => M 1 1) he
  simp [wave,plusWave,crossWave] at h₀ h₁
  linarith

theorem geometry_iff (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) (hn : ∃ t, f t ≠ 0)
    (hc : 0 < c) (hd : 0 < d) :
    MapsOnto (wave q c f) (wave r d f) ↔ q = r ∧ c = d := by
  refine ⟨?_,?_⟩
  · intro hm
    have hu : wave r d f ≠ 0 := fun he => wave_nonzero r hd f 0 (congrFun he 0)
    obtain ⟨a,b,M,ha,hM,he⟩ := hm.profile (wave_smooth _ _ hf) (wave_symm _ _ _)
      (wave_smooth _ _ hf) (wave_symm _ _ _) hu
    have hr : r = (a^2)⁻¹*q := by
      have hh := (rotate_invariants hM (wave q c f ((0-b)/a)) a).1
      rw [← he,wave_trace,wave_trace] at hh
      linarith
    have hv (t : ℝ) : d^2*(1+f (a*t+b)^2) = ((a^2)⁻¹*c)^2*(1+f t^2) := by
      have hx := (rotate_invariants hM (wave q c f (((a*t+b)-b)/a)) a).2
      rw [← he,wave_det,wave_det,add_sub_cancel_right,mul_div_cancel_left₀ _ ha,hr] at hx
      linear_combination -hx
    have hw : d = (a^2)⁻¹*c := by
      have h₁ := hv 0
      have h₂ := hv (-b/a)
      rw [hz] at h₁
      rw [mul_div_cancel₀ _ ha,neg_add_cancel,hz] at h₂
      have hp : 0 < (a^2)⁻¹*c := by positivity
      have h₃ : d^2 = ((a^2)⁻¹*c)^2 := by
        nlinarith only [h₁,h₂,mul_nonneg (sq_nonneg d) (sq_nonneg (f (a*0+b))),
          mul_nonneg (sq_nonneg ((a^2)⁻¹*c)) (sq_nonneg (f (-b/a)))]
      exact (sq_eq_sq₀ hd.le hp.le).mp h₃
    have hy (t : ℝ) : (f (a*t+b))^2 = (f t)^2 := by
      have h := hv t
      rw [← hw] at h
      exact add_left_cancel (mul_left_cancel₀ (pow_ne_zero 2 hd.ne') h)
    obtain ⟨u,hne⟩ := hn
    have h₀ := affine_self (f := fun s => (f s)^2) (hf.continuous.pow 2)
      ⟨u,by simp [hz,hne]⟩ ha hy
    rw [h₀,inv_one,one_mul] at hr hw
    exact ⟨hr.symm,hw.symm⟩
  rintro ⟨rfl,rfl⟩
  exact (Isometric.refl _).onto

end Gravity.Plane.Grid.Amplitude
end

/-!
Complete finite-table criterion. The width of the neighborhood
depends on the entire finite table and on the two profiles.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

variable {U W : Set Shot} {Q : ℝ → Prop}

theorem finite_conditional (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hu : U.Finite)
    (ht : ∀ L, Tests U L → ∀ᶠ b in 𝓝[>] a, Q b → (0 < L (G b) ↔ 0 < L (H b))) :
    ∀ᶠ b in 𝓝[>] a, Q b → BinaryBook D E U a b := by
  have hc (L : Mat 2 →ₗ[ℝ] ℝ) (c : ℝ) (hf : L 1 = 0 → c = 0 → Tests U L) :
      ∀ᶠ b in 𝓝[>] a, Q b → (0 < L (G b)+c ↔ 0 < L (H b)+c) := by
    by_cases hl : L 1 = 0
    · by_cases he : c = 0
      · simpa only [he,add_zero] using ht L (hf hl he)
      exact (same_sign_limit (centered_test hg hl c) (centered_test hh hl c) he).mono
        fun _ h _ => h
    filter_upwards [same_sign_limit (scaled_test hg L c) (scaled_test hh L c) hl,
      self_mem_nhdsWithin] with b hb he
    exact fun _ => by simpa only [mul_pos_iff_of_pos_left (sub_pos.mpr (show a < b from he))] using hb
  have hs : ∀ᶠ b in 𝓝[>] a, ∀ W ∈ 𝒫 U, W.encard ≤ 4 → Q b → answerMatch W (G b) (H b) := by
    refine hu.powerset.eventually_all.mpr fun W hw => ?_
    by_cases hn : W.encard ≤ 4
    · have hfin := hu.subset (show W ⊆ U from hw)
      by_cases hi : Function.Injective (affineTable W)
      · obtain ⟨φ,hφ⟩ := nullspace hn hi
        let L := φ.comp (offsetTable W)
        let c := -φ (heights W)
        have hL : L 1 = 0 → c = 0 → Tests U L := fun hl h =>
          ⟨W,hw,hn,φ,hφ,neg_eq_zero.mp h,hl,rfl⟩
        have hN : (-L) 1 = 0 → -c = 0 → Tests U (-L) := by
          intro hl h
          rw [← neg_one_smul ℝ L]
          exact (hL (neg_eq_zero.mp hl) (neg_eq_zero.mp h)).smul
            (show (-1:ℝ) ≠ 0 by norm_num)
        have hv (A : Mat 2) : φ (biasTable W A) = L A + c := by
          rw [biasTable,map_sub,sub_eq_add_neg]; rfl
        filter_upwards [hc L c hL,hc (-L) (-c) hN] with b hp hm _ hb
        have hp' : 0 < φ (biasTable W (G b)) ↔ 0 < φ (biasTable W (H b)) := by
          rw [hv,hv]; exact hp hb
        have hn' : 0 < -φ (biasTable W (G b)) ↔ 0 < -φ (biasTable W (H b)) := by
          rw [hv,hv]
          simpa only [LinearMap.neg_apply,neg_add] using hm hb
        exact (answerMatch_iff hfin).mpr ⟨coeff_suffices hφ (signs_scale hp' hn'),
          coeff_suffices hφ (signs_scale hp'.symm hn'.symm)⟩
      exact (collinear_short hg hh hfin hi).mono fun _ hb _ _ => hb
    exact Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [hg.2.2,hh.2.2,hs] with b hb hc' hi hq
  exact book_from_match hb hc' (answerMatch_helly hu (fun W hw hm => hi W hw hm hq))

/-- A finite event table observes the exceptional mode precisely
when one of its balanced tests annihilates plus but not cross. -/
def Sensitive (U : Set Shot) :=
  ∃ L, Tests U L ∧ L plusWave = 0 ∧ L crossWave ≠ 0

def SameSide (x y : ℝ) := ∃ d > (0:ℝ), y = d*x

theorem crossing_tests {L : Mat 2 →ₗ[ℝ] ℝ} (hl : L 1 = 0) (hp : L plusWave = 0)
    (hm : M.IsSymm) : L M = L crossWave * M 0 1 := by
  rw [← axis_apply hl hm]
  simp [axisOf,readAxis,hp]

theorem family_test (hg : SignalCurve (wave q c f) 0 G)
    (hh : SignalCurve (wave r d f) 0 H) (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0)
    (hc : 0 < c) (hd : 0 < d) {L : Mat 2 →ₗ[ℝ] ℝ} (hl : L 1 = 0)
    (hp : L plusWave ≠ 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < L (G h) ↔ 0 < L (H h) := by
  have hv (q c : ℝ) : L (wave q c f 0) = c*L plusWave := by simp [wave,hz,hl]
  have hs := L.continuous_of_finiteDimensional.comp (wave_smooth q c hf).continuous
  have ht := L.continuous_of_finiteDimensional.comp (wave_smooth r d hf).continuous
  rcases hp.lt_or_gt with h|h
  · have hn := sign_negative (wave_smooth q c hf).continuous (wave_symm q c f) hg hl
      ((hs.continuousAt.tendsto.eventually (gt_mem_nhds
        (show L (wave q c f 0) < 0 by rw [hv]; exact mul_neg_of_pos_of_neg hc h))).filter_mono
        nhdsWithin_le_nhds)
    have hm := sign_negative (wave_smooth r d hf).continuous (wave_symm r d f) hh hl
      ((ht.continuousAt.tendsto.eventually (gt_mem_nhds
        (show L (wave r d f 0) < 0 by rw [hv]; exact mul_neg_of_pos_of_neg hd h))).filter_mono
        nhdsWithin_le_nhds)
    exact (hn.and hm).mono fun _ hx => iff_of_true hx.1 hx.2
  have hn := sign_nonneg (wave_smooth q c hf).continuous (wave_symm q c f) hg hl
    (((hs.continuousAt.tendsto.eventually (lt_mem_nhds
      (show 0 < L (wave q c f 0) by rw [hv]; exact mul_pos hc h))).filter_mono
      nhdsWithin_le_nhds).mono fun _ hx => hx.le)
  have hm := sign_nonneg (wave_smooth r d hf).continuous (wave_symm r d f) hh hl
    (((ht.continuousAt.tendsto.eventually (lt_mem_nhds
      (show 0 < L (wave r d f 0) by rw [hv]; exact mul_pos hd h))).filter_mono
      nhdsWithin_le_nhds).mono fun _ hx => hx.le)
  exact (hn.and hm).mono fun _ hx => iff_of_false hx.1 hx.2

theorem table_reduction (hg : SignalCurve (wave q c f) 0 G)
    (hh : SignalCurve (wave r d f) 0 H) (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0)
    (hc : 0 < c) (hd : 0 < d) (hu : U.Finite) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      BinaryBook (wave q c f) (wave r d f) U 0 h ↔
        (Sensitive U → SameSide (G h 0 1) (H h 0 1)) := by
  let Q := fun h => Sensitive U → SameSide (G h 0 1) (H h 0 1)
  have hv : ∀ L, Tests U L → ∀ᶠ h in 𝓝[>] (0:ℝ), Q h → (0 < L (G h) ↔ 0 < L (H h)) := by
    intro L hL
    by_cases hp : L plusWave = 0
    · filter_upwards [hg.2.2,hh.2.2] with h h₁ h₂ h₃
      rw [crossing_tests hL.one hp h₁.1,crossing_tests hL.one hp h₂.1]
      by_cases hn : L crossWave = 0
      · simp [hn]
      obtain ⟨s,hs,he⟩ := h₃ ⟨L,hL,hp,hn⟩
      rw [he,mul_left_comm (L crossWave) s,mul_pos_iff_of_pos_left hs]
    exact (family_test hg hh hf hz hc hd hL.one hp).mono fun _ ha _ => ha
  filter_upwards [hg.2.2,hh.2.2,finite_conditional hg hh hu hv] with h h₁ h₂ h₃
  refine ⟨?_,h₃⟩
  rintro h₄ ⟨L,hL,hp,hn⟩
  have ha := h₄.test h₁ h₂ hL
  have hb := h₄.test h₁ h₂ (hL.smul (show (-1 : ℝ) ≠ 0 by norm_num))
  simp only [LinearMap.smul_apply,smul_eq_mul,neg_one_mul] at hb
  obtain ⟨s,hs,he⟩ := signs_scale ha hb
  rw [crossing_tests hL.one hp h₁.1,crossing_tests hL.one hp h₂.1,mul_left_comm s] at he
  exact ⟨s,hs,mul_left_cancel₀ hn he⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
Two fixed firing events suffice if the central receiver line is
marked in each receiver sheet. Receiver heights may be unlabelled.
Strict separation persists on an open interval, so dense sampling
in both phase and height suffices.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

/-- With the central receiver axis marked, only the *order*
of two firing thresholds needs to be tested. The sample set
can differ from one receiver phase to the next. -/
def axisBit (V : ℝ → Set ℝ) (D : Tide) (h : ℝ) : Prop :=
  ∃ v ∈ V h, hit D 0 h (0,v) (axial gate) ∧ ¬ hit D 0 h (0,v) gate

theorem axis_bit {V : ℝ → Set ℝ} (hv : ∀ h, Dense (V h))
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), axisBit V D h ↔ contrast D 0 h gate := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd hs 0
  obtain ⟨G,hg⟩ := signal_curve hd hs 0
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩,hg.2.2]
    with h hh hG
  have heq := hi.mono (Icc_subset_Ioo ht.1 hh.2)
  have h₀ (v : ℝ) (z : StationPoint) : hit D 0 h (0,v) z ↔ z ⬝ᵥ (G h *ᵥ z)/2 ≤ v := by
    change Reach (g D) (co 0 0 z) (co h v 0) ↔ _
    rw [reach_eq_on (p := co 0 0 z) (q := co h v 0) heq,latest_iff he hu ha hh.1,latest,
      ← flight_replace heq,hG.2.1,sub_nonneg]
  simp only [axisBit,h₀,not_le,contrast_iff hG]
  constructor
  · rintro ⟨v,_,h₁,h₂⟩
    linarith
  intro h₁
  obtain ⟨v,hv',ha',hb'⟩ := (hv h).exists_between
    (div_lt_div_of_pos_right h₁ (show 0<(2:ℝ) by norm_num))
  exact ⟨v,hv',ha'.le,hb'⟩

theorem dense_separation {T : Set ℝ} (ht : Dense T)
    (hg : ContinuousOn G (Ioi 0)) (hh : ContinuousOn H (Ioi 0))
    (hf : ∃ᶠ t in 𝓝[>] (0:ℝ), G t 0 1 < 0 ∧ 0 < H t 0 1) :
    ∃ᶠ t in 𝓝[>] (0:ℝ), t ∈ T ∧ G t 0 1 < 0 ∧ 0 < H t 0 1 := by
  intro hn
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  obtain ⟨t,⟨ha,hc⟩,ht'⟩ := (hf.and_eventually
    (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b,hb,Subset.rfl⟩)).exists
  have hi : Continuous (fun z : Mat 2 => z 0 1) :=
    (continuous_apply _).comp (continuous_apply _)
  have hl : ContinuousAt (fun s => G s 0 1) t :=
    (hi.continuousAt.comp
      (hg.continuousAt (Ioi_mem_nhds ht'.1)))
  have hr : ContinuousAt (fun s => H s 0 1) t :=
    (hi.continuousAt.comp
      (hh.continuousAt (Ioi_mem_nhds ht'.1)))
  have he : ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 b ∧ G s 0 1 < 0 ∧ 0 < H s 0 1 :=
    (show ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 b from Ioo_mem_nhds ht'.1 ht'.2).and
      ((hl.eventually (gt_mem_nhds ha)).and (hr.eventually (lt_mem_nhds hc)))
  obtain ⟨x,hx,hx',hs⟩ := (mem_closure_iff_frequently.mp (ht t)).and_eventually he |>.exists
  exact hb' hx' ⟨hx,hs⟩

theorem axis_inclusion {T : Set ℝ} {V W : ℝ → Set ℝ}
    (ht : Dense T) (hv : ∀ h, Dense (V h)) (hw : ∀ h, Dense (W h))
    (hf : Alternates F) (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ T →
      axisBit V (wave q c (pulse F)) h → axisBit W (wave r d (pulse F)) h)
      ↔ q < r ∨ (q = r ∧ c ≤ d) := by
  have ha := (wave_smooth q c hf.regular).continuous
  have hb := (wave_smooth r d hf.regular).continuous
  have hs := wave_symm q c (pulse F)
  have hu := wave_symm r d (pulse F)
  constructor
  · intro hm
    by_contra hn
    have ho : Before r d q c := by unfold Before; grind
    obtain ⟨G,hg⟩ := signal_curve ha hs 0
    obtain ⟨H,hh⟩ := signal_curve hb hu 0
    obtain ⟨U,Y,he⟩ := family ha hs hg
    obtain ⟨R,S,he'⟩ := family hb hu hh
    apply dense_separation ht hh.1 hg.1 (he'.strict_separation hf he hh hg hr hq hd hc ho)
    filter_upwards [axis_bit hv ha hs,axis_bit hw hb hu,hm,hg.2.2,hh.2.2]
      with s h₁ h₂ h₃ h₄ h₅ hx
    rw [gate_iff h₄] at h₁
    rw [gate_iff h₅] at h₂
    exact (h₂.mp (h₃ hx.1 (h₁.mpr hx.2.2))).not_ge hx.2.1.le
  intro hn
  filter_upwards [axis_bit hv ha hs,axis_bit hw hb hu,
    (inclusion_iff hf hq hr hc hd).mpr hn] with s h₁ h₂ h₃ _
  exact h₂.mpr ∘ h₃ ∘ h₁.mp

end Gravity.Plane.Grid.Amplitude
end

/-!
The distinction between two quantifiers is sharp. Every finite
table agrees on arbitrarily short windows at every launching phase.
Agreement on all sufficiently short windows has a different answer.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

variable {U : Set Shot}

theorem finite_overlap (hf : Alternates F) (hz : pulse F 0 = 0)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) (hu : U.Finite) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), F h = 0 →
      BinaryBook (wave q c (pulse F)) (wave r d (pulse F)) U 0 h := by
  have ha := (wave_smooth q c hf.regular).continuous
  have hb := (wave_smooth r d hf.regular).continuous
  have hs := wave_symm q c (pulse F)
  have ht := wave_symm r d (pulse F)
  obtain ⟨G,hg⟩ := signal_curve ha hs 0
  obtain ⟨H,hh⟩ := signal_curve hb ht 0
  obtain ⟨U',V,he⟩ := family ha hs hg
  obtain ⟨R,S,he'⟩ := family hb ht hh
  filter_upwards [table_reduction hg hh hf.regular hz hc hd hu,
    he.at_zero hf hq hc,he'.at_zero hf hr hd] with h h₁ h₂ h₃ ha'
  exact h₁.mpr fun _ => ⟨_,div_pos (h₃ ha') (h₂ ha'),(div_mul_cancel₀ _ (h₂ ha').ne').symm⟩

theorem finite_before (hf : Alternates F) (hz : pulse F 0 = 0)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d)
    (ho : Before q c r d) (hu : U.Finite) (he₀ : Sensitive U) :
    ¬∀ᶠ h in 𝓝[>] (0:ℝ), BinaryBook (wave q c (pulse F)) (wave r d (pulse F)) U 0 h := by
  have ha := (wave_smooth q c hf.regular).continuous
  have hb := (wave_smooth r d hf.regular).continuous
  have hs := wave_symm q c (pulse F)
  have ht := wave_symm r d (pulse F)
  obtain ⟨G,hg⟩ := signal_curve ha hs 0
  obtain ⟨H,hh⟩ := signal_curve hb ht 0
  obtain ⟨U',V,he⟩ := family ha hs hg
  obtain ⟨R,S,he'⟩ := family hb ht hh
  intro hv
  apply he.strict_separation hf he' hg hh hq hr hc hd ho
  filter_upwards [table_reduction hg hh hf.regular hz hc hd hu,hv] with h h₁ h₂ hx
  obtain ⟨k,hk,hk'⟩ := h₁.mp h₂ he₀
  have hx' := hx.2
  rw [hk'] at hx'
  exact hx'.not_ge (mul_neg_of_pos_of_neg hk hx.1).le

theorem table_iff (hf : Alternates F) (hz : pulse F 0 = 0)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) (hu : U.Finite) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), BinaryBook (wave q c (pulse F)) (wave r d (pulse F)) U 0 h)
    ↔ ¬Sensitive U ∨ (q = r ∧ c = d) := by
  constructor
  · intro hm
    by_cases he : Sensitive U
    · right
      have h₀ : ¬Before q c r d := fun ho => finite_before hf hz hq hr hc hd ho hu he hm
      have h₁ : ¬Before r d q c :=
        fun ho => finite_before hf hz hr hq hd hc ho hu he (hm.mono fun _ h => h.symm)
      unfold Before at *
      grind
    exact Or.inl he
  rintro (hn|⟨rfl,rfl⟩)
  · obtain ⟨G,hg⟩ := signal_curve (wave_smooth q c hf.regular).continuous
      (wave_symm q c (pulse F)) 0
    obtain ⟨H,hh⟩ := signal_curve (wave_smooth r d hf.regular).continuous
      (wave_symm r d (pulse F)) 0
    exact (table_reduction hg hh hf.regular hz hc hd hu).mono fun _ he =>
      he.mpr (fun h => (hn h).elim)
  exact Eventually.of_forall fun _ => ⟨Equiv.refl _,fun _ _ _ _ => Iff.rfl⟩

theorem analytic_envelope (ha : a ≠ 0) : AnalyticAt ℝ envelope a := by
  have hinv : AnalyticAt ℝ (fun t : ℝ => t⁻¹) a := analyticAt_id.inv ha
  have hw : AnalyticAt ℝ carrier a := by
    rcases ha.lt_or_gt with h|h
    · apply (analyticAt_const (v := (0:ℝ))).congr
      filter_upwards [gt_mem_nhds h] with t ht
      simp [carrier,wavelet,expNegInvGlue.zero_of_nonpos ht.le]
    apply (hinv.neg.rexp.mul (Real.analyticAt_sin.comp hinv)).congr
    filter_upwards [lt_mem_nhds h] with t ht
    simp [carrier,wavelet,expNegInvGlue,ht.not_ge,Function.comp_def]
  exact hw.pow 2

def exampleWave (q c : ℝ) := wave q c (pulse envelope)

theorem example_analytic (q c : ℝ) (ha : a ≠ 0) :
    AnalyticAt ℝ (fun t => freePart (exampleWave q c t)) a := by
  have hf : AnalyticAt ℝ (pulse envelope) a := (analytic_envelope ha).deriv.deriv.deriv
  have hd : AnalyticAt ℝ (exampleWave q c) a := by
    have hu := (analyticAt_const (v := plusWave)).add
      (hf.smul (analyticAt_const (v := crossWave)))
    exact (analyticAt_const (v := q • (1 : Mat 2))).add
      ((analyticAt_const (v := c)).smul hu)
  exact (freePart.toContinuousLinearMap.analyticAt _).comp hd

theorem example_oriented (q r : ℝ) (hc : 0 < c) (_hd : 0 < d) (t : ℝ) :
    freePart (exampleWave r d t) = (d/c) • freePart (exampleWave q c t) := by
  simp only [exampleWave,wave,map_add,map_smul,freePart_one,smul_zero,zero_add,smul_smul,
    div_mul_cancel₀ _ hc.ne']

theorem all_other (_hq : 0 ≤ q) (_hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) (ha : a ≠ 0) :
    EveryFinite (exampleWave q c) (exampleWave r d) a := by
  have ho : Oriented (exampleWave q c) (exampleWave r d) :=
    fun t => subset_closure (show SameRay _ _ from
      ⟨d/c,div_pos hd hc,example_oriented q r hc hd t⟩)
  exact ho.finite (wave_smooth q c alternate_envelope.regular).continuous (wave_symm _ _ _)
    (wave_smooth r d alternate_envelope.regular).continuous (wave_symm _ _ _)
    (oneSide_analytic (example_analytic q c ha)) (oneSide_analytic (example_analytic r d ha))

theorem all_frequent (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d)
    (a : ℝ) (hu : U.Finite) :
    ∃ᶠ b in 𝓝[>] a, BinaryBook (exampleWave q c) (exampleWave r d) U a b := by
  by_cases ha : a = 0
  · subst a
    have he := finite_overlap alternate_envelope envelope_jet hq hr hc hd hu
    intro hn
    obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and hn)
    obtain ⟨x,hx,hx'⟩ := alternate_envelope.zeros b hb
    exact (hb' hx).2 ((hb' hx).1 hx')
  exact (all_other hq hr hc hd ha U hu).frequently

theorem all_iff (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d)
    (a : ℝ) (hu : U.Finite) :
    (∀ᶠ b in 𝓝[>] a, BinaryBook (exampleWave q c) (exampleWave r d) U a b) ↔
      a ≠ 0 ∨ ¬Sensitive U ∨ (q = r ∧ c = d) := by
  by_cases ha : a = 0
  · subst a
    simpa [exampleWave] using table_iff alternate_envelope envelope_jet hq hr hc hd hu
  exact iff_of_true (all_other hq hr hc hd ha U hu) (Or.inl ha)

end Gravity.Plane.Grid.Amplitude
end

/-!
All profiles here have smooth, conserved pure radiation and are
geodesically complete. The vacuum subfamily has everywhere nonvanishing
Weyl curvature. No assumption of disconjugacy is used.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

open Invariant

theorem example_energy {κ : ℝ} (hk : 0 < κ) (hq : 0 ≤ q) (c : ℝ) :
    EnergySolution κ (exampleWave q c) (radiation (fun _ => 2*q/κ)) ∧
    Complete (g (exampleWave q c)) (inverse (exampleWave q c)) := by
  have he : RegularTide ∞ (exampleWave q c) :=
    ⟨wave_smooth _ _ alternate_envelope.regular,wave_symm _ _ _⟩
  obtain ⟨A,hA⟩ := he.energy (fun t => by rw [exampleWave,wave_trace]; positivity) hk
  obtain ⟨_,hc,_,_,ha,_⟩ := hA.geometry hk
  rw [ha] at hA
  exact ⟨by simpa only [exampleWave,wave_trace] using hA,hc⟩

theorem example_weyl (q c : ℝ) (p : Point 2) :
    weyl4 (g (exampleWave q c)) (inverse (exampleWave q c)) p (w 0) u (w 0) u = c := by
  have he : RegularTide 2 (exampleWave q c) :=
    ⟨(wave_smooth q c alternate_envelope.regular).of_le (by simp),wave_symm _ _ _⟩
  rw [weyl_profile he]
  change freePart (wave q c (pulse envelope) (p u)) 0 0 = c
  rw [freePart_apply,halfTrace_apply,wave_trace]
  simp [wave,plusWave,crossWave]

theorem example_vacuum (c : ℝ) : VacuumProfile (exampleWave 0 c) :=
  (vacuum_profile_iff _).mpr ⟨wave_smooth _ _ alternate_envelope.regular,wave_symm _ _ _,
    fun t => by rw [exampleWave,wave_trace,mul_zero]⟩

theorem vacuum_ratio (hc : 0 < c) (d t : ℝ) :
    exampleWave 0 d t = (d/c) • exampleWave 0 c t := by
  simp only [exampleWave,wave,zero_smul,zero_add,smul_smul,div_mul_cancel₀ _ hc.ne']

theorem vacuum_exact (hc : 0 < c) (hd : 0 < d) :
    VacuumProfile (exampleWave 0 c) ∧ VacuumProfile (exampleWave 0 d) ∧
    (∀ t, exampleWave 0 c t ≠ 0 ∧ exampleWave 0 d t = (d/c) • exampleWave 0 c t) ∧
    (MapsOnto (exampleWave 0 c) (exampleWave 0 d) ↔ c = d) ∧
    (Included 0 c 0 d envelope ↔ c ≤ d) ∧
    (∀ a (U : Set Shot), U.Finite →
      ∃ᶠ h in 𝓝[>] a, BinaryBook (exampleWave 0 c) (exampleWave 0 d) U a h) ∧
    ((∀ᶠ h in 𝓝[>] (0:ℝ), BinaryBook (exampleWave 0 c) (exampleWave 0 d) (four gate) 0 h)
      ↔ c = d) := by
  refine ⟨example_vacuum _,example_vacuum _,fun t =>
    ⟨wave_nonzero _ hc _ _,vacuum_ratio hc d t⟩,?_,?_,fun a _ hu =>
    all_frequent le_rfl le_rfl hc hd a hu,?_⟩
  · simpa [exampleWave] using
      geometry_iff (q := 0) (r := 0) alternate_envelope.regular envelope_jet
        alternate_envelope.pulse_nonzero hc hd
  · simpa using inclusion_iff alternate_envelope (q := 0) (r := 0) le_rfl le_rfl hc hd
  simpa [exampleWave] using books_iff alternate_envelope (q := 0) (r := 0) le_rfl le_rfl hc hd

end Gravity.Plane.Grid.Amplitude
end

/-!
An explicit lexicographic family with a sharp finite firing criterion.
The synchronized short-time bit is sufficient even with countably
many receiver events if the central line is marked.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

open Invariant

/-- Countable reference sample. Only the phase labels are compared.
An axial receiver response at each phase is reduced to one bit. -/
def rationalPhase := range (fun q : ℚ => (q:ℝ))
def rationalBit (D : Tide) (t : ℝ) := axisBit (fun _ => rationalPhase) D t

theorem rational_order (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ rationalPhase →
      rationalBit (exampleWave q c) h → rationalBit (exampleWave r d) h) ↔
      q < r ∨ (q = r ∧ c ≤ d) := by
  have ht : Dense rationalPhase := Rat.denseRange_cast
  exact axis_inclusion (V := fun _ => rationalPhase) (W := fun _ => rationalPhase)
    ht (fun _ => ht) (fun _ => ht) alternate_envelope hq hr hc hd

theorem rational_bits_iff (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ rationalPhase →
      (rationalBit (exampleWave q c) h ↔ rationalBit (exampleWave r d) h)) ↔ q = r ∧ c = d := by
  constructor
  · intro hm
    have hu := (rational_order hq hr hc hd).mp (hm.mono fun _ h h' => (h h').mp)
    have hv := (rational_order hr hq hd hc).mp (hm.mono fun _ h h' => (h h').mpr)
    grind
  rintro ⟨rfl,rfl⟩
  exact Eventually.of_forall fun _ _ => Iff.rfl

theorem table_count (n : ℕ) :
    (∃ U : Set Shot, U.encard ≤ n ∧ Sensitive U) ↔ 4 ≤ n := by
  have ha := (wave_smooth 0 1 alternate_envelope.regular).continuous
  have hb := (wave_smooth 0 2 alternate_envelope.regular).continuous
  have hc : (0:ℝ)<2 := by norm_num
  have he {U : Set Shot} (h : U.Finite) := table_iff alternate_envelope envelope_jet (q := 0) (r := 0) le_rfl le_rfl zero_lt_one hc h
  constructor
  · rintro ⟨U,hu,hv⟩
    by_contra! hn
    have ht : U.encard ≤ 3 := hu.trans (by exact_mod_cast (show n ≤ 3 by omega))
    have hf := finite_of_encard_le_coe hu
    have hs := three_stations ha (wave_symm _ _ _) hb (wave_symm _ _ _) 0 hf
      ((encard_image_le _ _).trans ht)
    exact (by norm_num : (1:ℝ) ≠ 2) (((he hf).mp hs).resolve_left (not_not.mpr hv)).2
  have hf : (four gate).Finite := by simp [four]
  intro hn
  refine ⟨four gate,?_,?_⟩
  · have hb' : (four gate).encard ≤ 4 := by
      unfold four
      apply le_trans (encard_insert_le _ _)
      apply le_trans (add_le_add_left (encard_insert_le _ _) 1)
      apply le_trans (add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1)
      norm_num
    exact hb'.trans (by exact_mod_cast hn)
  by_contra h
  have hh := (he hf).mpr (Or.inl h)
  exact (by norm_num : (1:ℝ) ≠ 2)
    ((books_iff alternate_envelope le_rfl le_rfl zero_lt_one hc).mp hh).2

/-- The synchronized one-bit observation, the smooth geometry,
and the two parameters identify precisely the same equivalence classes
on this explicit two-parameter family. These are germ statements.
There is no uniform lower bound on the separating window lengths. -/
theorem amplitude_order {κ : ℝ} (hk : 0 < κ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) :
    EnergySolution κ (exampleWave q c) (radiation (fun _ => 2*q/κ)) ∧
    Complete (g (exampleWave q c)) (inverse (exampleWave q c)) ∧
    (∀ p : Point 2, weyl4 (g (exampleWave q c)) (inverse (exampleWave q c))
      p (w 0) u (w 0) u = c) ∧
    (∀ t, freePart (exampleWave r d t) = (d/c) • freePart (exampleWave q c t)) ∧
    (MapsOnto (exampleWave q c) (exampleWave r d) ↔ q = r ∧ c = d) ∧
    (Included q c r d envelope ↔ q < r ∨ (q = r ∧ c ≤ d)) ∧
    (rationalPhase.Countable ∧
      ((∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ rationalPhase →
        rationalBit (exampleWave q c) h → rationalBit (exampleWave r d) h) ↔
        q < r ∨ (q = r ∧ c ≤ d))) ∧
    (∀ a (U : Set Shot), U.Finite →
      (∃ᶠ h in 𝓝[>] a, BinaryBook (exampleWave q c) (exampleWave r d) U a h) ∧
      ((∀ᶠ h in 𝓝[>] a, BinaryBook (exampleWave q c) (exampleWave r d) U a h)
        ↔ a ≠ 0 ∨ ¬Sensitive U ∨ (q = r ∧ c = d))) :=
  ⟨(example_energy hk hq c).1,(example_energy hk hq c).2,example_weyl q c,
    example_oriented q r hc hd,geometry_iff alternate_envelope.regular envelope_jet
      alternate_envelope.pulse_nonzero hc hd,
    inclusion_iff alternate_envelope hq hr hc hd,
    ⟨countable_range _,rational_order hq hr hc hd⟩,
    fun a _ hu => ⟨all_frequent hq hr hc hd a hu,all_iff hq hr hc hd a hu⟩⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
Only with the receiver axis explicitly marked. A single
firing event cannot discriminate any two continuous symmetric
profiles once the sampled receiver heights are forgotten.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f F : ℝ → ℝ}

/-- Compare two marked-axis catalogues, forgetting the height labels
among the receivers. The source heights and station labels stay fixed. -/
def axisIncluded (T W : Set ℝ) (D E : Tide) (U : Set Shot) (a b : ℝ) : Prop :=
  ∀ v ∈ T, ∃ w ∈ W, ∀ z r, (z,r) ∈ U →
    (Reach (g D) (co a r z) (co b v 0) ↔ Reach (g E) (co a r z) (co b w 0))

def pairShots : Set Shot := {(gate,0),(axial gate,0)}

theorem axisIncluded.bit {T W : Set ℝ} (h : axisIncluded T W D E pairShots 0 t) :
    axisBit (fun _ => T) D t → axisBit (fun _ => W) E t := by
  rintro ⟨v,hv,he,hn⟩
  obtain ⟨w,hw,h₀⟩ := h v hv
  exact ⟨w,hw,(h₀ _ _ (by simp [pairShots] : (axial gate,0) ∈ pairShots)).mp he,
    fun h => hn ((h₀ _ _ (by simp [pairShots] : (gate,0) ∈ pairShots)).mpr h)⟩

theorem single_axis (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (a : ℝ)
    {T : Set ℝ} (ht : Dense T) :
    ∀ᶠ h in 𝓝[>] a, ∀ z r, ∃ v ∈ T, ∃ w ∈ T,
      Reach (g D) (co a r z) (co h v 0) ∧ ¬Reach (g D) (co a r z) (co h w 0) := by
  obtain ⟨l,u,E,ha,he,hu,hn,hi⟩ := patch_model hd hs a
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u,ha.2,Subset.rfl⟩] with h hh z r
  let d := r + flight (Reach (g E)) a h z 0
  have heq := hi.mono (Icc_subset_Ioo ha.1 hh.2)
  have he' (w : ℝ) :
      Reach (g D) (co a r z) (co h w 0) ↔ d ≤ w := by
    rw [reach_eq_on (p := co a r z) (q := co h w 0) heq,latest_iff he hu hn hh.1,latest]
    exact le_sub_iff_add_le
  obtain ⟨v,hv,hv',_⟩ := ht.exists_between (show d < d+1 by linarith)
  obtain ⟨w,hw,_,hw'⟩ := ht.exists_between (show d-1 < d by linarith)
  exact ⟨v,hv,w,hw,(he' _).mpr hv'.le,fun h => hw'.not_ge ((he' _).mp h)⟩

theorem singleton_inclusion {T W : Set ℝ} (hw : Dense W)
    (he : Continuous E) (hs : ∀ t, (E t).IsSymm) (D : Tide) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, ∀ p : Shot, axisIncluded T W D E {p} a b := by
  filter_upwards [single_axis he hs a hw] with b hb p v _
  obtain ⟨w,hw',u,hu,h₀,h₁⟩ := hb p.1 p.2
  by_cases hv : Reach (g D) (co a p.2 p.1) (co b v 0)
  · refine ⟨w,hw',?_⟩
    intro z r hp
    change (z,r) = p at hp
    subst p
    exact iff_of_true hv h₀
  refine ⟨u,hu,?_⟩
  intro z r hp
  change (z,r) = p at hp
  subst p
  exact iff_of_false hv h₁

theorem axial_pair_iff (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < c) (hd : 0 < d) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ rationalPhase →
      axisIncluded rationalPhase rationalPhase (exampleWave q c) (exampleWave r d) pairShots 0 h ∧
      axisIncluded rationalPhase rationalPhase (exampleWave r d) (exampleWave q c) pairShots 0 h)
    ↔ q = r ∧ c = d := by
  constructor
  · intro hm
    exact (rational_bits_iff hq hr hc hd).mp
      (hm.mono (fun _ h he => ⟨(h he).1.bit,(h he).2.bit⟩))
  rintro ⟨rfl,rfl⟩
  have ha (t : ℝ) :
      axisIncluded rationalPhase rationalPhase (exampleWave q c) (exampleWave q c) pairShots 0 t :=
    fun v hv => ⟨v,hv,fun _ _ _ => Iff.rfl⟩
  exact Eventually.of_forall fun t _ => ⟨ha t,ha t⟩

end Gravity.Plane.Grid.Amplitude
end
