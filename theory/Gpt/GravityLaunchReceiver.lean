import Gpt.GravityLaunchAmplitude
import Mathlib.Analysis.PSeries

/-!
Quantitative scalar barriers for a moving terminal Jacobi problem. The leading cubic coefficient is computed before taking the oscillatory integral.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

def poly (q k h t : ℝ) := 4*q*(h-t) + (2/3:ℝ)*k*(h-t)^3
def poly₁ (q k h t : ℝ) := -4*q-2*k*(h-t)^2
def poly₂ (k h t : ℝ) := 4*k*(h-t)

theorem poly_rates (q k h t : ℝ) :
    HasDerivAt (poly q k h) (poly₁ q k h t) t ∧
    HasDerivAt (poly₁ q k h) (poly₂ k h t) t ∧
    HasDerivAt (poly₂ k h) (-4*k) t := by
  have ha := (hasDerivAt_id' t).const_sub h
  refine ⟨?_,?_,?_⟩
  · exact ((ha.const_mul (4*q)).add
      ((ha.pow 3).const_mul ((2/3:ℝ)*k))).congr_deriv (by norm_num [poly₁]; ring)
  · exact (((ha.pow 2).const_mul (2*k)).const_sub (-4*q)).congr_deriv (by norm_num [poly₂]; ring)
  exact (ha.const_mul (4*k)).congr_deriv (by ring)

theorem Family.barrier (e : Family (wave q c f) G U V) (hf : ContDiff ℝ ∞ f)
    (hz : f 0 = 0) (hk : 0 < s*(c^2-4*q^2-k)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Ico 0 h, 0 <
      s*(w₃ q c f (atTime (U h) (V h) t) -
        w₂ q (atTime (U h) (V h) h) * poly q k h t) := by
  obtain ⟨hc,_,_,hd⟩ := continuous_jet q c hf
  have h₀ : s * (w₆ q c f origin - w₂ q origin * (-4*k)) < 0 := by
    rw [(central q c f).2.2.2,(central q c f).1,hz]
    linarith
  have hp := (((hd.continuousAt.tendsto.comp e.small).sub
      ((hc.continuousAt.tendsto.comp e.diagonal).mul_const (-4*k))).const_mul s).eventually
        (gt_mem_nhds h₀)
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 h, s * (w₆ q c f (atTime (U h) (V h) t) -
      w₂ q (atTime (U h) (V h) h) * (-4*k)) < 0 := shrink hp
  filter_upwards [e.edge,he,self_mem_nhdsWithin] with h hh hu ht
  change 0 < h at ht
  let z := atTime (U h) (V h)
  let l := w₂ q (z h)
  have hx (t) (ht : t ∈ Icc 0 h) : At q c f (U h) (V h) t :=
    ⟨(hh.2 t ht).1,(hh.2 t ht).2⟩
  obtain ⟨_,_,h₃,h₄,h₅,_⟩ := terminal (u := z h) hh.1 q c f
  apply final_three (a := fun t => s*(w₃ q c f (z t) - l * poly q k h t))
    (b := fun t => s*(w₄ q c f (z t) - l * poly₁ q k h t))
    (c := fun t => s*(w₅ q c f (z t) - l * poly₂ k h t))
    (d := fun t => s*(w₆ q c f (z t) - l * (-4*k))) ht
  · exact fun t ht => (((hx t ht).d₃ hf).hd.sub
      ((poly_rates q k h t).1.const_mul l)).const_mul s
  · exact fun t ht => (((hx t ht).d₄ hf).hd.sub
      ((poly_rates q k h t).2.1.const_mul l)).const_mul s
  · exact fun t ht => (((hx t ht).d₅ hf).hd.sub
      ((poly_rates q k h t).2.2.const_mul l)).const_mul s
  · simp [poly,h₃]
  · rw [h₄,poly₁]; unfold l; ring
  · simp [poly₂,h₅]
  exact fun t ht => hu t (Ioo_subset_Icc_self ht)

end Gravity.Plane.Grid.Amplitude
end

/-!
First and third positive moments of the envelope give the exact resolving scale for arbitrary receiver schedules.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

def primitiveMoment (F : ℝ → ℝ) (m : ℕ) (h t : ℝ) :=
  ∫ u in (0:ℝ)..t, F u * (h-u)^m

def mass (F : ℝ → ℝ) (m : ℕ) (h : ℝ) := primitiveMoment F m h h

def levelRatio (F : ℝ → ℝ) (h : ℝ) := F h / (4 * mass F 1 h)
def widthRatio (F : ℝ → ℝ) (h : ℝ) := mass F 3 h / (6 * mass F 1 h)
def residual (F : ℝ → ℝ) (q k h : ℝ) := q - levelRatio F h + widthRatio F h * k

theorem primitive_rate (hf : Continuous F) (m : ℕ) (h t : ℝ) :
    HasDerivAt (primitiveMoment F m h) (F t * (h-t)^m) t := by
  have hc : Continuous (fun u => F u * (h-u)^m) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem mass_pos (hf : Alternates F) (m : ℕ) (hh : 0 < h) : 0 < mass F m h := by
  have hv := hf.strict (a := primitiveMoment F m h) (b := fun t => (h-t)^m) hh
    (fun t _ => primitive_rate hf.smooth.continuous m h t)
    (fun t ht => pow_pos (sub_pos.mpr ht.2) m)
  simpa [mass,primitiveMoment] using hv

theorem mass_cont (hf : Continuous F) (m : ℕ) : Continuous (mass F m) := by
  unfold mass primitiveMoment
  fun_prop

theorem level_cont (hf : Alternates F) : ContinuousOn (levelRatio F) (Ioi 0) :=
  hf.smooth.continuous.continuousOn.div
    (continuousOn_const.mul (mass_cont hf.smooth.continuous _).continuousOn)
    (fun t ht => mul_ne_zero (by norm_num) (mass_pos hf 1 ht).ne')

theorem width_cont (hf : Alternates F) : ContinuousOn (widthRatio F) (Ioi 0) :=
  (mass_cont hf.smooth.continuous 3).continuousOn.div
    (continuousOn_const.mul (mass_cont hf.smooth.continuous _).continuousOn)
    (fun t ht => mul_ne_zero (by norm_num) (mass_pos hf 1 ht).ne')

theorem width_pos (hf : Alternates F) (hh : 0 < h) : 0 < widthRatio F h :=
  div_pos (mass_pos hf 3 hh) (mul_pos (by norm_num) (mass_pos hf 1 hh))

theorem Family.integrated (hf : Alternates F) (hz : pulse F 0 = 0)
    (e : Family (wave q c (pulse F)) G U V) (hc : 0 < c)
    (hk : 0 < s*(c^2-4*q^2-k)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), s * (4 * mass F 1 h *
      w₂ q (atTime (U h) (V h) h) * residual F q k h) < s * (h^2 * G h 0 1 / c) := by
  filter_upwards [e.barrier hf.regular hz hk,e.edge,self_mem_nhdsWithin] with h hu he hh
  change 0<h at hh
  let z := atTime (U h) (V h)
  let l := w₂ q (z h)
  let a := fun t => s*(balance F q c (z t) - l*(4*q*primitiveMoment F 1 h t +
    (2/3:ℝ)*k*primitiveMoment F 3 h t))
  have hd : a 0 < a h := by
    refine hf.strict (b := fun t => s*(w₃ q c (pulse F) (z t) - l*poly q k h t))
      hh (fun t ht => ?_) hu
    have hc' : At q c (pulse F) (U h) (V h) t :=
      ⟨(he.2 t ht).1,(he.2 t ht).2⟩
    have hb := balance_rate hc' hc hf.smooth
    apply ((hb.hd.sub (((primitive_rate hf.smooth.continuous 1 h t).const_mul (4*q) |>.add
      ((primitive_rate hf.smooth.continuous 3 h t).const_mul ((2/3:ℝ)*k))).const_mul l)).const_mul
      s).congr_deriv
    simp only [atTime,poly,z]
    ring
  have h₀ : a 0 = s * (-(h^2 * G h 0 1)/c) := by
    simp [a,z,balance_left hf e,primitiveMoment]
  have h₁ : a h = -(s * (4 * mass F 1 h * l * residual F q k h)) := by
    unfold a
    rw [balance_right (u := z h) he.1]
    change s*(F h*l-l*(4*q*mass F 1 h + (2/3:ℝ)*k*mass F 3 h)) = _
    have hm := (mass_pos hf 1 hh).ne'
    unfold residual levelRatio widthRatio
    field_simp
    ring
  rw [h₀,h₁,neg_div,mul_neg,neg_lt_neg_iff] at hd
  exact hd

end Gravity.Plane.Grid.Amplitude
end

/-!
A model-independent comparison coordinate for a fixed first parameter. Each tested model has a vanishing scalar error, without a uniformity assumption in the parameters.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

def threshold (F : ℝ → ℝ) (q h : ℝ) :=
  (levelRatio F h - q)/widthRatio F h + 4*q^2

theorem residual_eq (hf : Alternates F) (hh : 0 < h) (q k : ℝ) :
    residual F q (k-4*q^2) h = widthRatio F h*(k-threshold F q h) := by
  unfold residual threshold
  have hw := (width_pos hf hh).ne'
  field_simp
  ring

theorem channel_sign (hf : Alternates F) (hz : pulse F 0 = 0)
    (hg : SignalCurve (wave q c (pulse F)) 0 G) (hc : 0 < c) (hk : 0 < s*(c^2-k)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 ≤ s*(k - threshold F q h) → 0 < s * G h 0 1 := by
  obtain ⟨U,V,e⟩ := family (wave_smooth q c hf.regular).continuous
    (wave_symm q c (pulse F)) hg
  have hv := e.integrated hf hz hc (show 0 < s*(c^2-4*q^2-(k-4*q^2)) by linarith)
  filter_upwards [hv,e.bounded hf.regular,self_mem_nhdsWithin] with h hh hu hp ht
  change 0<h at hp
  rw [residual_eq hf hp] at hh
  have hn := mul_nonneg (mul_nonneg (show 0 ≤ 4 * mass F 1 h by
    exact mul_nonneg (by norm_num) (mass_pos hf _ hp).le) ((zero_lt_one.trans hu.1).le))
      (mul_nonneg (width_pos hf hp).le ht)
  apply (mul_pos_iff_of_pos_left (show 0 < h^2/c by positivity)).mp
  rw [show h^2/c * (s * G h 0 1) = s * (h^2 * G h 0 1 / c) by ring]
  exact lt_of_le_of_lt (by convert hn using 1; ring) hh

theorem below (hf : Alternates F) (hz : pulse F 0 = 0) (hc : 0 < c)
    (h₁ : k < c^2) (q : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), threshold F q h ≤ k → Seen q c F h := by
  obtain ⟨G,hg⟩ := signal_curve (wave_smooth q c hf.regular).continuous
    (wave_symm q c (pulse F)) 0
  filter_upwards [channel_sign hf hz hg hc (show 0 < 1*(c^2-k) by linarith),hg.2.2]
    with h hu hv ht
  rw [Seen,gate_iff hv]
  simpa only [one_mul] using hu (by linarith)

theorem above (hf : Alternates F) (hz : pulse F 0 = 0) (hc : 0 < c)
    (h₁ : c^2 < k) (q : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), k ≤ threshold F q h → ¬ Seen q c F h := by
  obtain ⟨G,hg⟩ := signal_curve (wave_smooth q c hf.regular).continuous
    (wave_symm q c (pulse F)) 0
  filter_upwards [channel_sign hf hz hg hc (show 0 < -1*(c^2-k) by linarith),hg.2.2]
    with h hu hv ht
  rw [Seen,gate_iff hv]
  linarith [hu (by linarith)]

theorem width_small (hf : Alternates F) :
    Tendsto (widthRatio F) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun h => h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => t^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (width_pos hf hh).le
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  have hc := hf.smooth.continuous
  rw [widthRatio,div_le_iff₀ (mul_pos (by norm_num) (mass_pos hf 1 hh))]
  unfold mass primitiveMoment
  rw [← mul_assoc,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hh.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro t ht
  have hv : (h-t)^2 ≤ h^2*6 := by nlinarith [ht.1,ht.2,sub_nonneg.mpr ht.2]
  have hp := mul_le_mul_of_nonneg_right hv (mul_nonneg (hf.nonneg t) (sub_nonneg.mpr ht.2))
  linarith

end Gravity.Plane.Grid.Amplitude
end

/-!
An arbitrary filter of receiver phases is allowed. Separate countability, periodicity and budget assumptions are imposed only in later theorems.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

variable {l : Filter ℝ} {Z : Set Shot}

def samples (F : ℝ → ℝ) (q : ℝ) (l : Filter ℝ) :=
  ∀ a > (0:ℝ), ∀ b > a, ∃ᶠ h in l, threshold F q h ∈ Ioo a b

def universalSamples (F : ℝ → ℝ) (l : Filter ℝ) := ∀ q ≥ 0, samples F q l

def orders (F : ℝ → ℝ) (l : Filter ℝ) :=
  ∀ q ≥ (0:ℝ), ∀ c > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ d > (0:ℝ),
    (∀ᶠ h in l, Seen q c F h → Seen r d F h) ↔ q < r ∨ (q = r ∧ c ≤ d)

def separates (F : ℝ → ℝ) (l : Filter ℝ) :=
  ∀ q ≥ (0:ℝ), ∀ c > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ d > (0:ℝ),
    (∀ᶠ h in l, Seen q c F h ↔ Seen r d F h) → q = r ∧ c = d

def separatesTable (F : ℝ → ℝ) (l : Filter ℝ) (Z : Set Shot) :=
  ∀ q ≥ (0:ℝ), ∀ c > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ d > (0:ℝ),
    (∀ᶠ h in l, BinaryBook (wave q c (pulse F)) (wave r d (pulse F)) Z 0 h) →
    q = r ∧ c = d

theorem shift_threshold (hf : Alternates F) (hr : q < r) (a b : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), threshold F q h ≤ a → threshold F r h ≤ b := by
  have he := (width_small hf).mul_const (a-b+4*r^2-4*q^2)
  rw [zero_mul] at he
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hr)),self_mem_nhdsWithin]
    with h hu hh ht
  have hw := width_pos hf hh
  unfold threshold at ht ⊢
  rw [← le_sub_iff_add_le,div_le_iff₀ hw] at ht ⊢
  linarith

theorem samples.compare (h : samples F q l) (hf : Alternates F) (hz : pulse F 0 = 0)
    (hl : l ≤ 𝓝[>] (0:ℝ)) (hc : 0 < c) (hd : 0 < d) (ho : Before q c r d) :
    ∃ᶠ t in l, ¬ Seen q c F t ∧ Seen r d F t := by
  rcases ho with hr|⟨rfl,hcd⟩
  · have hh := h (c^2+1) (by positivity) (c^2+2) (by linarith)
    have hv := (above hf hz hc (show c^2<c^2+1 by linarith) q).and
      ((below hf hz hd (show 0<d^2 by positivity) r).and
        (shift_threshold hf hr (c^2+2) 0))
    exact (hh.and_eventually (hv.filter_mono hl)).mono fun _ ht =>
      ⟨ht.2.1 ht.1.1.le,ht.2.2.1 (ht.2.2.2 ht.1.2.le)⟩
  obtain ⟨a,ha,ha'⟩ := exists_between (show c^2<d^2 by nlinarith)
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have hv := (above hf hz hc ha q).and (below hf hz hd hb' q)
  exact ((h a ((sq_nonneg c).trans_lt ha) b hb).and_eventually (hv.filter_mono hl)).mono
    fun _ ht => ⟨ht.2.1 ht.1.1.le,ht.2.2 ht.1.2.le⟩

theorem universalSamples.orders (hs : universalSamples F l) (hf : Alternates F)
    (hz : pulse F 0 = 0) (hl : l ≤ 𝓝[>] (0:ℝ)) : orders F l := by
  intro q hq c hc r hr d hd
  constructor
  · intro h
    by_contra hn
    have hu : Before r d q c := by unfold Before; grind
    exact (hs r hr).compare hf hz hl hd hc hu (h.mono fun _ hx he => he.1 (hx he.2))
  exact fun h => ((inclusion_iff hf hq hr hc hd).mpr h).filter_mono hl

theorem orders.separates (h : orders F l) : separates F l := by
  intro q hq c hc r hr d hd hh
  have ha := (h q hq c hc r hr d hd).mp (hh.mono fun _ ht => ht.mp)
  have hb := (h r hr d hd q hq c hc).mp (hh.mono fun _ ht => ht.mpr)
  grind

end Gravity.Plane.Grid.Amplitude
end

/-!
Failure to sample a single open threshold interval hides an interval of amplitudes from every fixed finite interrogation table.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

variable {l : Filter ℝ} {Z : Set Shot}

theorem lost_interval (hf : Alternates F) (hz : pulse F 0 = 0)
    (hl : l ≤ 𝓝[>] (0:ℝ)) (hc : 0 < c) (hd : 0 < d) (hac : a < c^2) (had : a < d^2)
    (hbc : c^2 < b) (hbd : d^2 < b)
    (h : ∀ᶠ t in l, threshold F q t ∉ Ioo a b) :
    (∀ᶠ t in l, Seen q c F t ↔ Seen q d F t) ∧
    ∀ Z : Set Shot, Z.Finite → ∀ᶠ t in l,
      BinaryBook (wave q c (pulse F)) (wave q d (pulse F)) Z 0 t := by
  obtain ⟨G,hg⟩ := signal_curve (wave_smooth q c hf.regular).continuous
    (wave_symm q c (pulse F)) 0
  obtain ⟨H,hh⟩ := signal_curve (wave_smooth q d hf.regular).continuous
    (wave_symm q d (pulse F)) 0
  have he : ∀ᶠ t in l, SameSide (G t 0 1) (H t 0 1) := by
    filter_upwards [h,
      (channel_sign hf hz hg hc (show 0 < 1*(c^2-a) by linarith)).filter_mono hl,
      (channel_sign hf hz hh hd (show 0 < 1*(d^2-a) by linarith)).filter_mono hl,
      (channel_sign hf hz hg hc (show 0 < -1*(c^2-b) by linarith)).filter_mono hl,
      (channel_sign hf hz hh hd (show 0 < -1*(d^2-b) by linarith)).filter_mono hl]
      with t ht hu hv hx hy
    by_cases hn : threshold F q t ≤ a
    · have h₁ : 0 < G t 0 1 := by linarith [hu (by linarith)]
      have h₂ : 0 < H t 0 1 := by linarith [hv (by linarith)]
      exact ⟨_,div_pos h₂ h₁,(div_mul_cancel₀ _ h₁.ne').symm⟩
    have hm : b ≤ threshold F q t := le_of_not_gt fun h' => ht ⟨lt_of_not_ge hn,h'⟩
    have h₁ : G t 0 1 < 0 := by linarith [hx (by linarith)]
    have h₂ : H t 0 1 < 0 := by linarith [hy (by linarith)]
    exact ⟨_,div_pos_of_neg_of_neg h₂ h₁,(div_mul_cancel₀ _ h₁.ne).symm⟩
  constructor
  · filter_upwards [he,hg.2.2.filter_mono hl,hh.2.2.filter_mono hl] with t ht hu hv
    obtain ⟨k,hk,hk'⟩ := ht
    rw [Seen,Seen,gate_iff hu,gate_iff hv,hk',mul_pos_iff_of_pos_left hk]
  intro Z hZ
  filter_upwards [he,(table_reduction hg hh hf.regular hz hc hd hZ).filter_mono hl]
    with t ht hu
  exact hu.mpr fun _ => ht

theorem blind_amplitudes (hf : Alternates F) (hz : pulse F 0 = 0)
    (hl : l ≤ 𝓝[>] (0:ℝ)) (hn : ¬ samples F q l) :
    ∃ c > (0:ℝ), ∃ d > c,
      (∀ᶠ t in l, Seen q c F t ↔ Seen q d F t) ∧
      ∀ Z : Set Shot, Z.Finite → ∀ᶠ t in l,
        BinaryBook (wave q c (pulse F)) (wave q d (pulse F)) Z 0 t := by
  unfold samples at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,h⟩ := hn
  obtain ⟨x,hx,hx'⟩ := exists_between hb
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  refine ⟨Real.sqrt x,Real.sqrt_pos.mpr (ha.trans hx),Real.sqrt y,
    Real.sqrt_lt_sqrt (ha.trans hx).le hy,?_⟩
  apply lost_interval hf hz hl (Real.sqrt_pos.mpr (ha.trans hx))
    (Real.sqrt_pos.mpr ((ha.trans hx).trans hy)) _ _ _ _ h
  all_goals rw [Real.sq_sqrt (by linarith)]; linarith

theorem sample_classification (hf : Alternates F) (hz : pulse F 0 = 0)
    (hl : l ≤ 𝓝[>] (0:ℝ)) :
    (orders F l ↔ universalSamples F l) ∧
    (separates F l ↔ universalSamples F l) ∧
    (∀ Z : Set Shot, Z.Finite → (separatesTable F l Z ↔
      universalSamples F l ∧ Sensitive Z)) := by
  have hi : universalSamples F l → orders F l := fun h => h.orders hf hz hl
  have hj : separates F l → universalSamples F l := by
    intro h q hq
    by_contra hn
    obtain ⟨c,hc,d,hd,he,_⟩ := blind_amplitudes hf hz hl hn
    exact hd.ne (h _ hq _ hc _ hq _ (hc.trans hd) he).2
  refine ⟨⟨fun h => hj h.separates,hi⟩,⟨hj,fun h => (hi h).separates⟩,?_⟩
  intro Z hZ
  constructor
  · intro h
    constructor
    · intro q hq
      by_contra hn
      obtain ⟨c,hc,d,hd,_,he⟩ := blind_amplitudes hf hz hl hn
      exact hd.ne (h _ hq _ hc _ hq _ (hc.trans hd) (he Z hZ)).2
    by_contra hn
    have he := (table_iff hf hz le_rfl le_rfl one_pos (by norm_num : (0:ℝ) < 2)
      hZ).mpr (Or.inl hn)
    exact (by norm_num : (1:ℝ) ≠ 2) (h _ le_rfl _ one_pos _ le_rfl _ (by norm_num)
      (he.filter_mono hl)).2
  rintro ⟨h,h'⟩ q hq c hc r hr d hd he
  obtain ⟨G,hg⟩ := signal_curve (wave_smooth q c hf.regular).continuous
    (wave_symm q c (pulse F)) 0
  obtain ⟨H,hh⟩ := signal_curve (wave_smooth r d hf.regular).continuous
    (wave_symm r d (pulse F)) 0
  apply (hi h).separates _ hq _ hc _ hr _ hd
  filter_upwards [he,(table_reduction hg hh hf.regular hz hc hd hZ).filter_mono hl,
    hg.2.2.filter_mono hl,hh.2.2.filter_mono hl] with t ht hu hx hy
  obtain ⟨k,hk,hk'⟩ := (hu.mp ht) h'
  rw [Seen,Seen,gate_iff hx,gate_iff hy,hk',mul_pos_iff_of_pos_left hk]

end Gravity.Plane.Grid.Amplitude
end

/-!
An arbitrary list of finitely many queries in each period. The scan filter forgets any finite initial segment of the periods. Repetitions and empty periods are allowed.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

abbrev Checks (budget : ℕ → ℕ) := ∀ n : ℕ, Fin (budget n) → ℝ

def schedule {budget : ℕ → ℕ} (u : Checks budget) : Filter ℝ :=
  atTop.bind (fun n => 𝓟 (range (u n)))

def fits (I : ℕ → Set ℝ) {budget : ℕ → ℕ} (u : Checks budget) :=
  ∀ n i, u n i ∈ I n

def shrinks (I : ℕ → Set ℝ) :=
  ∀ s ∈ 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, I n ⊆ s

variable {budget : ℕ → ℕ} {u : Checks budget} {I : ℕ → Set ℝ} {w : ℕ → ℝ}

theorem eventually_schedule {P : ℝ → Prop} :
    (∀ᶠ h in schedule u, P h) ↔ ∀ᶠ n in atTop, ∀ i, P (u n i) := by
  simp [schedule,eventually_principal]

theorem frequently_schedule {P : ℝ → Prop} :
    (∃ᶠ h in schedule u, P h) ↔ ∀ N, ∃ n ≥ N, ∃ i, P (u n i) := by
  rw [← not_iff_not,not_frequently,eventually_schedule,eventually_atTop]
  push Not
  rfl

theorem fits.approach (hu : fits I u) (hh : shrinks I) : schedule u ≤ 𝓝[>] (0:ℝ) := by
  apply Filter.le_def.mpr
  intro s hs
  change ∀ᶠ h in schedule u, h ∈ s
  exact eventually_schedule.mpr ((hh s hs).mono fun n hn i => hn (hu n i))

def zone (F : ℝ → ℝ) (u : Checks budget) (w : ℕ → ℝ) (n : ℕ) :=
  ⋃ i, Icc (levelRatio F (u n i) - w n) (levelRatio F (u n i) + w n)

theorem zone_measure (F : ℝ → ℝ) (u : Checks budget) (w : ℕ → ℝ) (n : ℕ) :
    volume (zone F u w n) ≤ ENNReal.ofReal ((budget n:ℝ) * (2 * w n)) := by
  unfold zone
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  have he (x : ℝ) : x + w n - (x - w n) = 2 * w n := by ring
  simp only [Real.volume_Icc,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem zones_null (F : ℝ → ℝ) (u : Checks budget) (w : ℕ → ℝ)
    (hs : Summable (fun n => (budget n:ℝ) * w n)) :
    volume (limsup (zone F u w) atTop) = 0 := by
  apply measure_limsup_atTop_eq_zero
  have ht : Summable (fun n => (budget n:ℝ) * (2 * w n)) := by
    simpa only [mul_left_comm _ (2:ℝ)] using hs.mul_left 2
  exact ((tsum_le_tsum (f := fun n => volume (zone F u w n)) (g := fun n => ENNReal.ofReal ((budget n:ℝ)*(2*w n))) (zone_measure F u w)).trans_lt ht.tsum_ofReal_lt_top).ne

theorem miss_zones (F : ℝ → ℝ) (u : Checks budget)
    (hs : Summable (fun n => (budget n:ℝ) * w n)) :
    ∀ᵐ q : ℝ, ∀ k : ℕ, ∀ᶠ n in atTop, q ∉ zone F u (fun i => (k:ℝ)*w i) n := by
  apply ae_all_iff.mpr
  intro k
  rw [ae_iff]
  have hv := zones_null F u (w := fun n => k*w n)
    (by simpa only [mul_left_comm _ (k:ℝ)] using hs.mul_left (k:ℝ))
  apply measure_mono_null _ hv
  intro q hq
  rw [mem_limsup_iff_frequently_mem]
  exact hq

theorem thin_schedules (hf : Alternates F) (hu : fits I u)
    (hw : ∀ᶠ n in atTop, ∀ t ∈ I n, 0 < t ∧ widthRatio F t ≤ w n)
    (hs : Summable (fun n => (budget n:ℝ) * w n)) :
    ∀ᵐ q : ℝ, ∀ b : ℝ, ∀ᶠ h in schedule u, threshold F q h ∉ Ioo 0 b := by
  filter_upwards [miss_zones F u hs] with q hq b
  obtain ⟨k,hk⟩ := exists_nat_gt (|b|+4*q^2)
  rw [eventually_schedule]
  filter_upwards [hw,hq k] with n hn hv i hi
  obtain ⟨ht,hw⟩ := hn _ (hu n i)
  apply hv
  refine mem_iUnion.mpr ⟨i,?_⟩
  have hy := width_pos hf ht
  have h₁ := hi.1
  have h₂ := hi.2
  unfold threshold at h₁ h₂
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ hy] at h₁
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hy] at h₂
  have he := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) k)
  have he₁ := mul_le_mul_of_nonneg_right (show 4*q^2 ≤ k by linarith [abs_nonneg b]) hy.le
  have he₂ := mul_le_mul_of_nonneg_right (show b-4*q^2 ≤ k by
      linarith [le_abs_self b,sq_nonneg q]) hy.le
  exact ⟨by linarith,by linarith⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
A block of finitely many samples uses the entire weighted budget from left to right, allowing zero-query cycles.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

variable {budget : ℕ → ℕ} {u : Checks budget} {I : ℕ → Set ℝ} {w : ℕ → ℝ}
    {C : ℝ} {i j N B : ℕ}

theorem floor_slot (hq : 0 ≤ q) (hk : 0 < k) (hm : q < m*k) :
    ∃ i : Fin m, i.val * k ≤ q ∧ q < i.val*k + k := by
  have hn := div_nonneg hq hk.le
  let i : Fin m := ⟨⌊q/k⌋₊,(Nat.floor_lt hn).mpr ((div_lt_iff₀ hk).mpr hm)⟩
  refine ⟨i,(le_div_iff₀ hk).mp (Nat.floor_le hn),?_⟩
  simpa only [add_mul,one_mul] using (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one (q/k))

theorem sweep (hw : ∀ n, 0 < w n)
    (hu : ¬ Summable (fun n => (budget n:ℝ) * w n))
    (hC : 0 ≤ C) (hε : 0 < ε) (N : ℕ) :
    ∃ B > N, ∃ z : Checks budget, (∀ n i, z n i ∈ Icc 0 C) ∧
      ∀ q ∈ Icc 0 C, ∃ n ∈ Ico N B, ∃ i, z n i ≤ q ∧ q < z n i + ε*w n := by
  classical
  let s := fun n => ∑ i ∈ Finset.range n, (budget i:ℝ) * w i
  have hs : Tendsto s atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun i => mul_nonneg (Nat.cast_nonneg _) (hw i).le)).mp hu
  let p := fun n => (s n - s N)*ε
  have hp (n) : p (n+1) = p n + (budget n:ℝ)*(ε*w n) := by
    unfold p s
    rw [Finset.sum_range_succ]; ring
  have h₀ : p N = 0 := by simp [p]
  have hm : Monotone p := monotone_nat_of_le_succ (by
    intro n
    rw [hp]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_pos hε (hw _)).le))
  obtain ⟨B,hB⟩ := (hs.eventually (eventually_gt_atTop (C/ε+s N))).exists
  have hB' : C < p B := (div_lt_iff₀ hε).mp (show C/ε < s B - s N by linarith)
  let z : Checks budget := fun n i => max 0 (min C (p n + i.val*(ε*w n)))
  refine ⟨B,lt_of_not_ge (fun h => (hC.trans_lt hB').not_ge ((hm h).trans_eq h₀)),
    z,fun _ _ => ⟨le_max_left _ _,max_le hC (min_le_left _ _)⟩,?_⟩
  intro q hq
  have hit : ∃ n, q < p n := ⟨B,hq.2.trans_lt hB'⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hit ≠ 0 by
    intro hz
    have hh := Nat.find_spec hit
    rw [hz] at hh
    exact hq.1.not_gt (hh.trans_le ((hm (Nat.zero_le _)).trans_eq h₀)))
  have hb : n < B := by
    have ht := Nat.find_min' hit (show q < p B from hq.2.trans_lt hB')
    omega
  have hn' : q < p (n+1) := by rw [← Nat.succ_eq_add_one,← hn]; exact Nat.find_spec hit
  have hN : N ≤ n := by
    by_contra! h
    exact hq.1.not_gt (hn'.trans_le ((hm (Nat.succ_le_of_lt h)).trans_eq h₀))
  have hl : p n ≤ q := le_of_not_gt (Nat.find_min hit (by omega))
  rw [hp] at hn'
  obtain ⟨i,hi,ht⟩ := floor_slot (sub_nonneg.mpr hl) (mul_pos hε (hw n))
    (m := budget n) (by linarith)
  refine ⟨n,⟨hN,hb⟩,i,?_⟩
  have he : z n i = p n + i.val*(ε*w n) := by
    have h₁ : 0 ≤ p n := h₀.symm.trans_le (hm hN)
    have h₂ : 0 ≤ (i.val:ℝ)*(ε*w n) := mul_nonneg (by positivity) (mul_pos hε (hw n)).le
    exact (by unfold z; rw [min_eq_right (by linarith [hq.2]),max_eq_right (by linarith)])
  rw [he]
  constructor <;> linarith

/-- The order of the quantifiers permits moving, shrinking or
interrupted receiver windows. Each cycle admits an unrestricted
choice of phase within I n, repeated at most budget n times. -/
def accessible (F : ℝ → ℝ) (I : ℕ → Set ℝ) (w : ℕ → ℝ) :=
  ∀ C ≥ (0:ℝ), ∀ b > (0:ℝ), ∀ᶠ n in atTop, ∀ q ∈ Icc 0 C,
    ∃ h ∈ I n, threshold F q h = b ∧ w n ≤ widthRatio F h ∧ widthRatio F h ≤ 1

theorem perturb_threshold (hx : x ∈ Icc 0 C) (hq : q ∈ Icc 0 C) (hxq : x ≤ q)
    (ht : threshold F x h = (a+b)/2) (hw : 0 < widthRatio F h)
    (hu : widthRatio F h ≤ 1) (hε : 0 < ε) (hab : ε*(1+8*C) < (b-a)/2)
    (hn : q < x + ε*widthRatio F h) :
    threshold F q h ∈ Ioo a b := by
  have he : threshold F q h =
      (a+b)/2 - (q-x)/widthRatio F h + 4*(q-x)*(q+x) := by
    rw [← ht]
    unfold threshold
    ring
  have h₁ : (q-x)/widthRatio F h < ε := (div_lt_iff₀ hw).mpr (by linarith)
  have h₂ := div_nonneg (sub_nonneg.mpr hxq) hw.le
  have h₃ : q-x < ε := by linarith [mul_le_of_le_one_right hε.le hu]
  have h₄ := mul_nonneg (sub_nonneg.mpr hxq) (add_nonneg hq.1 hx.1)
  have h₅ := mul_le_mul h₃.le (show q+x ≤ 2*C by linarith [hq.2,hx.2])
    (add_nonneg hq.1 hx.1) hε.le
  rw [he]
  constructor <;> linarith

theorem single_block (hw : ∀ n, 0 < w n)
    (hu : ¬ Summable (fun n => (budget n:ℝ) * w n))
    (hi : ∀ n, (I n).Nonempty) (hf : accessible F I w)
    (hC : 0 ≤ C) (ha : 0 < a) (hb : a < b) (N : ℕ) :
    ∃ B > N, ∃ z : Checks budget, fits I z ∧ ∀ q ∈ Icc 0 C,
      ∃ n ∈ Ico N B, ∃ i, threshold F q (z n i) ∈ Ioo a b := by
  classical
  have ha' : 0 < (a+b)/2 := by linarith
  obtain ⟨N',hN⟩ := eventually_atTop.mp (hf _ hC _ ha')
  have hp : 0 < 1+8*C := by positivity
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (show 0<(b-a)/2 by linarith) hp)
  obtain ⟨B,hB,z,hz,hz'⟩ := sweep hw hu hC hε (max N N')
  have pick (n : ℕ) (i : Fin (budget n)) :
      ∃ t ∈ I n, N' ≤ n → threshold F (z n i) t = (a+b)/2 ∧
        w n ≤ widthRatio F t ∧ widthRatio F t ≤ 1 := by
    by_cases hn : N' ≤ n
    · obtain ⟨t,ht,ht'⟩ := hN n hn _ (hz n i)
      exact ⟨t,ht,fun _ => ht'⟩
    obtain ⟨t,ht⟩ := hi n
    exact ⟨t,ht,fun h => (hn h).elim⟩
  choose v hv ht using pick
  refine ⟨B,(le_max_left _ _).trans_lt hB,v,hv,?_⟩
  intro q hq
  obtain ⟨n,hn,i,hi,hi'⟩ := hz' q hq
  obtain ⟨ht',hl,hr⟩ := ht n i (le_of_max_le_right hn.1)
  refine ⟨n,⟨le_of_max_le_left hn.1,hn.2⟩,i,?_⟩
  exact perturb_threshold (hz n i) hq hi ht' ((hw n).trans_le hl) hr hε
    ((lt_div_iff₀ hp).mp hε') (by linarith [mul_le_mul_of_nonneg_left hl hε.le])

end Gravity.Plane.Grid.Amplitude
end

/-!
A countable diagonal construction. The schedule is selected before any parameter or answer is known.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

variable {budget : ℕ → ℕ} {u : Checks budget} {I : ℕ → Set ℝ} {w : ℕ → ℝ}
    {C : ℝ} {i j N B : ℕ}

theorem partition_nat (f : ℕ → ℕ) (hs : StrictMono f) :
    ∃ π : ℕ → ℕ, ∀ n k, n ∈ Ico (f k) (f (k+1)) → π n = k := by
  classical
  have hh (n : ℕ) : ∃ k, n < f (k+1) :=
    ⟨n,(Nat.lt_succ_self _).trans_le (hs.id_le _)⟩
  refine ⟨fun n => Nat.find (hh n),?_⟩
  intro n k hk
  apply le_antisymm (Nat.find_min' (hh n) hk.2)
  by_contra! hlt
  exact (Nat.find_spec (hh n)).not_ge ((hs.monotone (Nat.succ_le_of_lt hlt)).trans hk.1)

theorem sample_calendar (hw : ∀ n, 0 < w n)
    (hu : ¬ Summable (fun n => (budget n:ℝ) * w n))
    (hi : ∀ n, (I n).Nonempty) (hf : accessible F I w) :
    ∃ u : Checks budget, fits I u ∧ universalSamples F (schedule u) := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ × ℚ × ℚ × ℕ)
  let C := fun k => ((g k).1:ℝ)
  let a := fun k => ((g k).2.1:ℝ)
  let b := fun k => ((g k).2.2.1:ℝ)
  let D := fun k => (g k).2.2.2
  have step (k N : ℕ) : ∃ B > N, ∃ z : Checks budget, fits I z ∧
      (0 < a k → a k < b k → ∀ q ∈ Icc 0 (C k),
        ∃ n ∈ Ico N B, D k ≤ n ∧ ∃ i, threshold F q (z n i) ∈ Ioo (a k) (b k)) := by
    by_cases h : 0 < a k ∧ a k < b k
    · obtain ⟨B,hB,z,hz,hz'⟩ := single_block hw hu hi hf
        (show 0 ≤ C k from Nat.cast_nonneg _) h.1 h.2 (max N (D k))
      refine ⟨B,(le_max_left _ _).trans_lt hB,z,hz,fun _ _ q hq => ?_⟩
      obtain ⟨n,hn,hh⟩ := hz' q hq
      exact ⟨n,⟨le_of_max_le_left hn.1,hn.2⟩,le_of_max_le_right hn.1,hh⟩
    exact ⟨N+1,Nat.lt_succ_self _,fun n _ => (hi n).choose,fun n _ => (hi n).choose_spec,
      fun ha hb => (h ⟨ha,hb⟩).elim⟩
  choose B hB z hz hw' using step
  let f : ℕ → ℕ := fun n => Nat.rec 0 B n
  have he (n : ℕ) : f (n+1) = B n (f n) := rfl
  have hs : StrictMono f := strictMono_nat_of_lt_succ fun n => hB n (f n)
  obtain ⟨π,hπ⟩ := partition_nat f hs
  let v : Checks budget := fun n => z (π n) (f (π n)) n
  refine ⟨v,fun n i => hz _ _ n i,?_⟩
  intro q hq x hx y hy
  rw [frequently_schedule]
  intro N
  obtain ⟨n,hn⟩ := exists_nat_gt q
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hy
  obtain ⟨v',hv,hv'⟩ := exists_rat_btwn hu'
  obtain ⟨k,hk⟩ := hg (n,u,v',N)
  have hc : C k = n := by simp [C,hk]
  have ha : a k = u := by simp [a,hk]
  have hb : b k = v' := by simp [b,hk]
  have hd : D k = N := by simp [D,hk]
  obtain ⟨l,hl,hr,i,hi'⟩ := hw' k (f k) (by rw [ha]; exact hx.trans hu)
    (by rw [ha,hb]; exact hv) q (by rw [hc]; exact ⟨hq,hn.le⟩)
  rw [hd] at hr
  rw [ha,hb] at hi'
  refine ⟨l,hr,i,?_⟩
  have hh := hπ l k (show l ∈ Ico (f k) (f (k+1)) by rw [he]; exact hl)
  unfold v
  rw [hh]
  exact ⟨hu.trans hi'.1,hi'.2.trans hv'⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
The exact per-period resource is the relative width of the two positive moments. This criterion applies to prescribed non-adaptive phase lists and permits a different number of samples in each period.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

variable {budget : ℕ → ℕ} {u : Checks budget} {I : ℕ → Set ℝ} {w : ℕ → ℝ}
    {C : ℝ} {i j N B : ℕ}

structure Cycles (F : ℝ → ℝ) (I : ℕ → Set ℝ) (w : ℕ → ℝ) : Prop where
  regular : Alternates F
  flat : pulse F 0 = 0
  nonempty : ∀ n, (I n).Nonempty
  near : shrinks I
  positive : ∀ n, 0 < w n
  upper : ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ h ∈ I n, widthRatio F h ≤ C * w n
  lower : ∃ c > (0:ℝ), accessible F I (fun n => c * w n)


theorem Cycles.missed (hc : Cycles F I w) (hu : fits I u)
    (hs : Summable (fun n => (budget n:ℝ) * w n)) :
    ∀ᵐ q : ℝ, ∀ b : ℝ, ∀ᶠ h in schedule u, threshold F q h ∉ Ioo 0 b := by
  obtain ⟨K,_,hk⟩ := hc.upper
  have ht := hc.near (Ioi 0) self_mem_nhdsWithin
  have hm := ht.and hk
  apply thin_schedules hc.regular hu (w := fun n => K*w n)
    (hm.mono fun n hn t ht => ⟨hn.1 ht,hn.2 _ ht⟩)
  simpa only [mul_left_comm _ K] using hs.mul_left K

theorem Cycles.blind (hc : Cycles F I w) (hu : fits I u)
    (hs : Summable (fun n => (budget n:ℝ) * w n)) :
    ∀ᵐ q : ℝ, ∀ c > (0:ℝ), ∀ d > (0:ℝ),
      (∀ᶠ t in schedule u, Seen q c F t ↔ Seen q d F t) ∧
      ∀ Z : Set Shot, Z.Finite → ∀ᶠ t in schedule u,
        BinaryBook (wave q c (pulse F)) (wave q d (pulse F)) Z 0 t := by
  filter_upwards [hc.missed hu hs] with q hq c hc' d hd
  exact lost_interval hc.regular hc.flat (hu.approach hc.near) hc' hd (by positivity)
    (by positivity) (by linarith [sq_nonneg d]) (by linarith [sq_nonneg c])
    (hq (1+c^2+d^2))

theorem Cycles.failure (hc : Cycles F I w) (hu : fits I u)
    (hs : Summable (fun n => (budget n:ℝ) * w n)) :
    volume {q : ℝ | samples F q (schedule u)} = 0 := by
  have he : ∀ᵐ q : ℝ, ¬ samples F q (schedule u) := by
    filter_upwards [hc.missed hu hs] with q hq hu'
    exact hu' 1 zero_lt_one 2 (by norm_num)
      ((hq 2).mono fun _ ht h => ht ⟨zero_lt_one.trans h.1,h.2⟩)
  simpa using ae_iff.mp he

theorem Cycles.cost (hc : Cycles F I w) (hu : fits I u)
    (hs : universalSamples F (schedule u)) :
    ¬Summable (fun n => (budget n:ℝ) * w n) := by
  intro hn
  have hh := measure_mono_null (show Icc (0:ℝ) 1 ⊆
      {q : ℝ | samples F q (schedule u)} from fun x hx => hs x hx.1)
    (hc.failure hu hn)
  simp at hh

theorem Cycles.recovery (hc : Cycles F I w) (budget : ℕ → ℕ) :
    (∃ u : Checks budget, fits I u ∧ universalSamples F (schedule u)) ↔
      ¬Summable (fun n => (budget n:ℝ) * w n) := by
  constructor
  · exact fun ⟨_,hu,hs⟩ => hc.cost hu hs
  intro hn
  obtain ⟨K,hK,ha⟩ := hc.lower
  refine sample_calendar (w := fun n => K*w n) (fun n => mul_pos hK (hc.positive n))
    ?_ hc.nonempty ha
  intro hp
  apply hn
  convert hp.mul_left K⁻¹ using 1
  ext n
  field_simp

theorem Cycles.classification (hc : Cycles F I w) (budget : ℕ → ℕ) :
    ((∃ u : Checks budget, fits I u ∧ orders F (schedule u)) ↔
      ¬Summable (fun n => (budget n:ℝ) * w n)) ∧
    ((∃ u : Checks budget, fits I u ∧ separates F (schedule u)) ↔
      ¬Summable (fun n => (budget n:ℝ) * w n)) ∧
    (∀ Z : Set Shot, Z.Finite → ((∃ u : Checks budget, fits I u ∧
      separatesTable F (schedule u) Z) ↔
      ¬Summable (fun n => (budget n:ℝ) * w n) ∧ Sensitive Z)) := by
  have he {u : Checks budget} (h : fits I u) :=
    sample_classification hc.regular hc.flat (h.approach hc.near)
  rw [← hc.recovery budget]
  refine ⟨⟨fun ⟨z₀,h₀,s₀⟩ => ⟨z₀,h₀,(he h₀).1.mp s₀⟩,fun ⟨z₀,h₀,s₀⟩ => ⟨z₀,h₀,(he h₀).1.mpr s₀⟩⟩,
    ⟨fun ⟨z₀,h₀,s₀⟩ => ⟨z₀,h₀,(he h₀).2.1.mp s₀⟩,fun ⟨z₀,h₀,s₀⟩ => ⟨z₀,h₀,(he h₀).2.1.mpr s₀⟩⟩,?_⟩
  intro Z hZ
  constructor
  · rintro ⟨u,h,s⟩
    obtain ⟨ha,hb⟩ := ((he h).2.2 Z hZ).mp s
    exact ⟨⟨u,h,ha⟩,hb⟩
  rintro ⟨⟨u,h,s⟩,ht⟩
  exact ⟨u,h,((he h).2.2 Z hZ).mpr ⟨s,ht⟩⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
A phase with a rising normalized height in each block suffices, even without monotonicity.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

variable {I : ℕ → Set ℝ} {w : ℕ → ℝ} {C : ℝ}

def ramps (F : ℝ → ℝ) (I : ℕ → Set ℝ) :=
  ∀ K : ℝ, ∀ᶠ n in atTop, ∃ t h, t ≤ h ∧ Icc t h ⊆ I n ∧ F t = 0 ∧ K < levelRatio F h

theorem threshold_cont (hf : Alternates F) (q : ℝ) :
    ContinuousOn (threshold F q) (Ioi 0) :=
  (((level_cont hf).sub continuousOn_const).div (width_cont hf)
    (fun _ ht => (width_pos hf ht).ne')).add continuousOn_const

theorem accessible_of_ramps (hf : Alternates F) (hh : shrinks I) (hp : ramps F I)
    (hw : ∀ᶠ n in atTop, ∀ h ∈ I n, w n ≤ widthRatio F h) :
    accessible F I w := by
  intro C hC b hb
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ),
      0 < h ∧ widthRatio F h ≤ 1 ∧ (4*C+1)*widthRatio F h ≤ 1 := by
    have hu := (width_small hf).const_mul (4*C+1)
    rw [mul_zero] at hu
    filter_upwards [self_mem_nhdsWithin,(width_small hf).eventually (ge_mem_nhds zero_lt_one),
      hu.eventually (ge_mem_nhds zero_lt_one)] with h hh hl ht
    exact ⟨hh,hl,ht⟩
  filter_upwards [hh _ he,hp (C+b),hw] with n hn hr hs
  obtain ⟨t,h,hth,hi,hz,hl⟩ := hr
  have hg := hn (hi (left_mem_Icc.mpr hth))
  have hk := hn (hi (right_mem_Icc.mpr hth))
  intro q hq
  have hv : threshold F q t ≤ b := by
    have ht := width_pos hf hg.1
    have hu : 4*q*widthRatio F t ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [hq.2] : 4*q ≤ 4*C+1) ht.le).trans hg.2.2
    rw [threshold,levelRatio,hz,zero_div,zero_sub,← le_sub_iff_add_le,div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_left hu hq.1,mul_pos hb ht]
  have hv' : b ≤ threshold F q h := by
    rw [threshold]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (width_pos hf hk.1)]
    nlinarith [hq.2,hk.2.1]
  have hw' : Icc t h ⊆ Ioi 0 := fun _ h' => lt_of_lt_of_le hg.1 h'.1
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hth ((threshold_cont hf q).mono hw') ⟨hv,hv'⟩
  exact ⟨x,hi hx,he,hs _ (hi hx),(hn (hi hx)).2.1⟩

theorem Cycles.of_ramps (hf : Alternates F) (hz : pulse F 0 = 0)
    (hi : ∀ n, (I n).Nonempty) (hh : shrinks I) (hp : ramps F I)
    (hw : ∀ n, 0 < w n)
    (hu : ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ h ∈ I n, widthRatio F h ≤ C * w n)
    (hl : ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ h ∈ I n, c * w n ≤ widthRatio F h) :
    Cycles F I w := by
  obtain ⟨c,hc,hl⟩ := hl
  exact ⟨hf,hz,hi,hh,hw,hu,c,hc,accessible_of_ramps hf hh hp hl⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
A tangent exponential majorizes the envelope. Its integrated width is h².
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

def damping (h : ℝ) := Real.exp (-2/h)

theorem damping_pos (h : ℝ) : 0 < damping h := Real.exp_pos _

theorem envelope_formula (ht : 0 < t) :
    envelope t = damping t * Real.sin t⁻¹ ^ 2 := by
  simp only [envelope,carrier,wavelet,expNegInvGlue,ite_eq_right ht.not_ge,Polynomial.eval_one,
    one_mul,add_zero,damping]
  rw [mul_pow,pow_two (Real.exp _),← Real.exp_add,show -t⁻¹ + -t⁻¹ = -2/t by ring]

theorem envelope_upper (ht : 0 ≤ t) (hh : t ≤ h) (m : ℕ) :
    envelope t * (h-t)^m ≤
      (damping h * (h^2)^m * m.factorial) * Real.exp ((t-h)/h^2) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [alternate_envelope.start.1,zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (damping_pos _).le (by positivity))
      (by positivity)) (Real.exp_pos _).le
  have hp := ht.trans_le hh
  have hv : envelope t ≤ damping t := by
    rw [envelope_formula ht]
    exact mul_le_of_le_one_right (damping_pos _).le (Real.sin_sq_le_one _)
  have he : damping t * Real.exp ((h-t)/h^2) ≤ damping h * Real.exp ((t-h)/h^2) := by
    rw [damping,damping,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    field_simp
    nlinarith [sq_nonneg (h-t)]
  have hs : (h-t)^m ≤ Real.exp ((h-t)/h^2) * ((h^2)^m * m.factorial) := by
    have hu := Real.pow_div_factorial_le_exp _
      (show 0 ≤ (h-t)/h^2 from div_nonneg (sub_nonneg.mpr hh) (sq_nonneg _)) m
    rw [div_pow,div_div] at hu
    exact (div_le_iff₀ (by positivity)).mp hu
  calc
    _ ≤ damping t * (Real.exp ((h-t)/h^2) * ((h^2)^m * m.factorial)) :=
      mul_le_mul hv hs (pow_nonneg (sub_nonneg.mpr hh) _) (damping_pos _).le
    _ = damping t * Real.exp ((h-t)/h^2) * ((h^2)^m * m.factorial) := by ring
    _ ≤ damping h * Real.exp ((t-h)/h^2) * ((h^2)^m * m.factorial) := by gcongr
    _ = _ := by ring

theorem tangent_kernel_mass (hh : 0 < h) :
    (∫ t in (0:ℝ)..h, Real.exp ((t-h)/h^2)) ≤ h^2 := by
  have hr (t : ℝ) : HasDerivAt (fun x => h^2 * Real.exp ((x-h)/h^2))
      (Real.exp ((t-h)/h^2)) t := by
    convert (((((hasDerivAt_id' t).sub_const h).div_const (h^2)).exp).const_mul
      (h^2)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hr t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [sub_self,zero_div,Real.exp_zero,mul_one]
  exact sub_le_self _ (by positivity)

theorem mass_upper (hh : 0 < h) (m : ℕ) :
    mass envelope m h ≤ damping h * (h^2)^(m+1) * m.factorial := by
  have hc := alternate_envelope.smooth.continuous
  unfold mass primitiveMoment
  refine le_trans (intervalIntegral.integral_mono_on hh.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (u := fun t =>
      (damping h * (h^2)^m * m.factorial) * Real.exp ((t-h)/h^2)) (by fun_prop) _ _)
    (fun t ht => envelope_upper ht.1 ht.2 m)) ?_
  rw [intervalIntegral.integral_const_mul,pow_succ]
  refine le_trans (mul_le_mul_of_nonneg_left (tangent_kernel_mass hh)
    (mul_nonneg (mul_nonneg (damping_pos _).le (by positivity)) (by positivity))) ?_
  exact le_of_eq (by ring)

end Gravity.Plane.Grid.Amplitude
end

/-!
The reciprocal-angle periods are disjoint, with the early zero included.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

open Real

def marker (n : ℕ) := ((n:ℝ)+1)*π
def cell (n : ℕ) := Ico (marker n + π)⁻¹ (marker n)⁻¹

theorem marker_le (n : ℕ) : π ≤ marker n := by
  unfold marker
  exact le_mul_of_one_le_left pi_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem marker_pos (n : ℕ) : 0 < marker n := pi_pos.trans_le (marker_le _)

theorem marker_next (n : ℕ) : marker (n+1) = marker n + π := by
  simp only [marker,Nat.cast_add,Nat.cast_one]
  ring

theorem marker_cast (n : ℕ) : marker n = (↑(n+1:ℕ):ℝ)*π := by simp [marker]

theorem marker_diverge : Tendsto marker atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨l,hl⟩ := exists_nat_gt (b/π)
  filter_upwards [eventually_ge_atTop l] with n hn
  unfold marker
  rw [← div_le_iff₀ pi_pos]
  exact hl.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))

theorem cell_pos (hh : h ∈ cell n) : 0 < h :=
  (inv_pos.mpr (add_pos (marker_pos n) pi_pos)).trans_le hh.1

theorem cell_nonempty (n : ℕ) : (cell n).Nonempty :=
  ⟨_,le_rfl,inv_lt_inv₀ (add_pos (marker_pos n) pi_pos) (marker_pos n) |>.mpr
    (lt_add_of_pos_right _ pi_pos)⟩

theorem cell_disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
  have hs : StrictMono marker := strictMono_nat_of_lt_succ fun i => by
    rw [marker_next]
    exact lt_add_of_pos_right _ pi_pos
  suffices hh : ∀ i j, i < j → Disjoint (cell i) (cell j) by
    intro i j h
    rcases h.lt_or_gt with h|h
    · exact hh _ _ h
    exact (hh _ _ h).symm
  intro i j hij
  rw [disjoint_left]
  intro t ht hs'
  have hv := inv_anti₀ (marker_pos (i+1)) (hs.monotone (Nat.succ_le_of_lt hij))
  rw [marker_next] at hv
  exact hs'.2.not_ge (hv.trans ht.1)

theorem cell_near : shrinks cell := by
  intro S hs
  obtain ⟨b,hb,hS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  filter_upwards [(tendsto_inv_atTop_zero.comp marker_diverge).eventually (gt_mem_nhds hb)]
    with n hn t ht
  exact hS ⟨cell_pos ht,ht.2.trans hn⟩

theorem sine_sq_marker (n : ℕ) (u : ℝ) :
    sin (u + marker n)^2 = sin u ^ 2 := by
  rw [marker_cast, sin_add_nat_mul_pi,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem sine_sq_middle (hl : π/4 ≤ t) (hu : t ≤ 3*π/4) : (1:ℝ)/2 ≤ sin t^2 := by
  have hh {x : ℝ} (h₁ : π/4 ≤ x) (h₂ : x ≤ π/2) : (1:ℝ)/2 ≤ sin x^2 := by
    have hs := strictMonoOn_sin.monotoneOn
      (show π/4 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
      (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],h₂⟩) h₁
    rw [sin_pi_div_four] at hs
    have hd := pow_le_pow_left₀ (by positivity) hs 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at hd
    norm_num at hd ⊢
    exact hd
  rcases le_total t (π/2) with h|h
  · exact hh hl h
  rw [← sin_pi_sub]
  exact hh (by linarith) (by linarith)

def innerL (n : ℕ) := (marker n + 7*π/4)⁻¹
def innerR (n : ℕ) := (marker n + 5*π/4)⁻¹

theorem inner_pos (n : ℕ) : 0 < innerL n := by
  have := marker_pos n
  unfold innerL
  positivity

theorem inner_inv (ht : t ∈ Icc (innerL n) (innerR n)) :
    marker n + 5*π/4 ≤ t⁻¹ ∧ t⁻¹ ≤ marker n + 7*π/4 := by
  have hv := marker_pos n
  have hx := (inner_pos n).trans_le ht.1
  constructor
  · exact (le_inv_comm₀ (by positivity) hx).mpr ht.2
  exact (inv_le_comm₀ hx (by positivity)).mpr ht.1

theorem inner_sine (ht : t ∈ Icc (innerL n) (innerR n)) : (1:ℝ)/2 ≤ sin t⁻¹^2 := by
  obtain ⟨hl,hu⟩ := inner_inv ht
  have hs := sine_sq_marker (n+1) (t⁻¹-marker (n+1))
  rw [sub_add_cancel,marker_next] at hs
  rw [hs]
  exact sine_sq_middle (by linarith) (by linarith)

theorem inner_order (n : ℕ) : innerL n < innerR n := by
  have := marker_pos n
  unfold innerL innerR
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith [pi_pos])

theorem inner_sub (hh : h ∈ cell n) : innerR n < h := by
  have := marker_pos n
  refine lt_of_lt_of_le ?_ hh.1
  unfold innerR
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith [pi_pos])

end Gravity.Plane.Grid.Amplitude
end

/-!
A phase interval one cycle earlier has length comparable to h². It gives the matching lower estimates for every moment.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

open Real

theorem cell_inverse (hh : h ∈ cell n) :
    marker n ≤ h⁻¹ ∧ h⁻¹ ≤ marker n + π := by
  have hm := marker_pos n
  exact ⟨(le_inv_comm₀ hm (cell_pos hh)).mpr hh.2.le,
    (inv_le_comm₀ (cell_pos hh) (by positivity)).mpr hh.1⟩

theorem inner_size (hh : h ∈ cell n) (ht : t ∈ Icc (innerL n) (innerR n)) :
    h/3 ≤ t := by
  have hh' := cell_pos hh
  have ht' := (inner_pos n).trans_le ht.1
  have hs : t⁻¹ ≤ 3*h⁻¹ := by linarith [(cell_inverse hh).1,(inner_inv ht).2,marker_le n,pi_pos]
  field_simp at hs ⊢
  linarith

theorem inner_width (hh : h ∈ cell n) :
    (π/18) * h^2 ≤ innerR n - innerL n := by
  have hh' := cell_pos hh
  have hm := marker_pos n
  have hp := inner_pos n
  have hl := inner_size hh (left_mem_Icc.mpr (inner_order n).le)
  have hr := inner_size hh (right_mem_Icc.mpr (inner_order n).le)
  calc
    _ = h/3 * (h/3) * (π/2) := by ring
    _ ≤ innerL n * innerR n * (π/2) := by gcongr
    _ = _ := by
      unfold innerR innerL
      field_simp
      ring

theorem inner_gap (hh : h ∈ cell n) (ht : t ∈ Icc (innerL n) (innerR n)) :
    (π/12) * h^2 ≤ h - t := by
  have hh' := cell_pos hh
  have ht' := (inner_pos n).trans_le ht.1
  have hs : π/4 ≤ t⁻¹ - h⁻¹ := by linarith [(cell_inverse hh).2,(inner_inv ht).1]
  have hw := inner_size hh ht
  calc
    _ = h * (h/3) * (π/4) := by ring
    _ ≤ h * t * (t⁻¹-h⁻¹) := by gcongr
    _ = _ := by field_simp

theorem inner_damping (hh : h ∈ cell n) (ht : t ∈ Icc (innerL n) (innerR n)) :
    damping h * Real.exp (-4*π) ≤ damping t := by
  rw [damping,damping,← Real.exp_add,Real.exp_le_exp,div_eq_mul_inv,div_eq_mul_inv]
  linarith [(cell_inverse hh).1,(inner_inv ht).2,pi_pos]

theorem inner_weight (hh : h ∈ cell n) (ht : t ∈ Icc (innerL n) (innerR n)) (m : ℕ) :
    damping h * Real.exp (-4*π) * (1/2) * ((π/12) * h^2)^m ≤ envelope t * (h-t)^m := by
  rw [envelope_formula ((inner_pos n).trans_le ht.1)]
  have hs := inner_sine ht
  have hd := inner_damping hh ht
  have hg := inner_gap hh ht
  have hp := damping_pos h
  have hy := damping_pos t
  gcongr

def lowerMass (m : ℕ) := (π/18) * Real.exp (-4*π) * (1/2) * (π/12)^m

theorem lowerMass_pos (m : ℕ) : 0 < lowerMass m := by
  unfold lowerMass
  positivity

theorem mass_lower (hh : h ∈ cell n) (m : ℕ) :
    damping h * (h^2)^(m+1) * lowerMass m ≤ mass envelope m h := by
  have hh' := cell_pos hh
  have hd := damping_pos h
  have hc := alternate_envelope.smooth.continuous
  have hs : Continuous (fun t => envelope t * (h-t)^m) := by fun_prop
  unfold mass primitiveMoment
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (inner_pos n).le
    (inner_order n).le (inner_sub hh).le ?_ (hs.intervalIntegrable _ _))
  · refine le_trans ?_ (intervalIntegral.integral_mono_on (inner_order n).le
      (continuous_const.intervalIntegrable _ _) (hs.intervalIntegrable _ _) (fun t ht =>
        inner_weight hh ht m))
    rw [intervalIntegral.integral_const,smul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (inner_width hh) (by positivity))
    rw [lowerMass,pow_succ,mul_pow]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (alternate_envelope.nonneg t) (pow_nonneg (sub_nonneg.mpr ht.2) _)

end Gravity.Plane.Grid.Amplitude
end

/-!
The exact scale of the narrow amplitude-sensitive zones is (n+1)⁻⁴.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

open Real

def capacity (n : ℕ) := ((n:ℝ)+1)⁻¹ ^ 4

theorem capacity_pos (n : ℕ) : 0 < capacity n := by
  unfold capacity
  positivity

theorem cell_scale (hh : h ∈ cell n) :
    (2*π)⁻¹ * ((n:ℝ)+1)⁻¹ ≤ h ∧ h ≤ π⁻¹ * ((n:ℝ)+1)⁻¹ := by
  rw [← _root_.mul_inv_rev,← _root_.mul_inv_rev]
  refine ⟨le_trans ?_ hh.1,hh.2.le⟩
  have hm := marker_pos n
  apply inv_anti₀ (add_pos hm pi_pos)
  unfold marker
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pi_pos.le]

theorem width_bounds (hh : h ∈ cell n) :
    lowerMass 3/6 * h^4 ≤ widthRatio envelope h ∧
      widthRatio envelope h ≤ (lowerMass 1)⁻¹ * h^4 := by
  have hh' := cell_pos hh
  have hm := mul_pos (by norm_num : (0:ℝ)<6) (mass_pos alternate_envelope 1 hh')
  have hp := lowerMass_pos 1
  have hl := lowerMass_pos 3
  have h₁ := mass_upper hh' 1
  have h₃ := mass_upper hh' 3
  norm_num [Nat.factorial] at h₁ h₃
  rw [widthRatio,le_div_iff₀ hm,div_le_iff₀ hm]
  constructor
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      (by positivity)).trans (le_trans ?_ (mass_lower hh 3))
    exact le_of_eq (by ring)
  refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass_lower hh 1) (by norm_num)) (by positivity)))
  exact le_of_eq (by field_simp; ring)

theorem width_capacity (hh : h ∈ cell n) :
    lowerMass 3/6 * ((2*π)⁻¹)^4 * capacity n ≤ widthRatio envelope h ∧
      widthRatio envelope h ≤ (lowerMass 1)⁻¹ * (π⁻¹)^4 * capacity n := by
  obtain ⟨hl,hu⟩ := cell_scale hh
  have h₁ := lowerMass_pos 1
  have h₃ := lowerMass_pos 3
  have h₀ := cell_pos hh
  rw [capacity,mul_assoc,mul_assoc (lowerMass 1)⁻¹,← mul_pow,← mul_pow]
  exact ⟨le_trans (by gcongr) (width_bounds hh).1,(width_bounds hh).2.trans (by gcongr)⟩

theorem cell_crest (n : ℕ) :
    ∃ t h, t ≤ h ∧ Icc t h ⊆ cell n ∧ envelope t = 0 ∧ envelope h = damping h := by
  have hm := marker_pos n
  have hl : (marker n + π)⁻¹ ≤ (π/2 + marker n)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith [pi_pos])
  have hu : (π/2 + marker n)⁻¹ < (marker n)⁻¹ :=
    (inv_lt_inv₀ (by positivity) hm).mpr (by linarith [pi_pos])
  refine ⟨_,_,hl,(fun x hx => ⟨hx.1,hx.2.trans_lt hu⟩),?_,?_⟩
  · rw [envelope_formula (by positivity),inv_inv,← marker_next,marker_cast,sin_nat_mul_pi]
    ring
  rw [envelope_formula (by positivity),inv_inv,sine_sq_marker,sin_pi_div_two]
  ring

theorem cell_ramps : ramps envelope cell := by
  intro K
  let L := |K|+1
  have hp : 0 < L := by unfold L; positivity
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), L*4*(h^2)^2 < 1 := by
    have hc : Continuous (fun t => L*4*((t:ℝ)^2)^2) := by fun_prop
    have hu : L*4*((0:ℝ)^2)^2 < 1 := by norm_num
    exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds hu)
  filter_upwards [cell_near _ hh] with n hn
  obtain ⟨t,h,hth,hi,hz,he⟩ := cell_crest n
  refine ⟨t,h,hth,hi,hz,?_⟩
  have hmem := hi (right_mem_Icc.mpr hth)
  have hc := cell_pos hmem
  have hu : L*4*(h^2)^2 < 1 := hn hmem
  have hb := mass_upper hc 1
  norm_num at hb
  rw [levelRatio,he]
  refine lt_trans (show K < L by unfold L; linarith [le_abs_self K]) ?_
  rw [lt_div_iff₀ (mul_pos (by norm_num) (mass_pos alternate_envelope 1 hc))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by norm_num)) hp.le) ?_
  linarith [mul_lt_mul_of_pos_right hu (damping_pos h)]

theorem envelope_cycles : Cycles envelope cell capacity :=
  Cycles.of_ramps alternate_envelope envelope_jet cell_nonempty cell_near cell_ramps capacity_pos
    ⟨_,mul_pos (inv_pos.mpr (lowerMass_pos 1)) (pow_pos (inv_pos.mpr pi_pos) 4),
      Eventually.of_forall fun _ _ ht => (width_capacity ht).2⟩
    ⟨_,mul_pos (div_pos (lowerMass_pos 3) (by norm_num))
      (pow_pos (inv_pos.mpr (mul_pos (by norm_num) pi_pos)) 4),
      Eventually.of_forall fun _ _ ht => (width_capacity ht).1⟩

end Gravity.Plane.Grid.Amplitude
end

/-!
Sharp scheduled-phase budget and the cubic boundary.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

theorem envelope_criterion (budget : ℕ → ℕ) :
    ((∃ u : Checks budget, fits cell u ∧ orders envelope (schedule u)) ↔
      ¬Summable (fun n => (budget n:ℝ) / ((n:ℝ)+1)^4)) ∧
    ((∃ u : Checks budget, fits cell u ∧ separates envelope (schedule u)) ↔
      ¬Summable (fun n => (budget n:ℝ) / ((n:ℝ)+1)^4)) ∧
    (∀ Z : Set Shot, Z.Finite → ((∃ u : Checks budget, fits cell u ∧
      separatesTable envelope (schedule u) Z) ↔
      ¬Summable (fun n => (budget n:ℝ) / ((n:ℝ)+1)^4) ∧ Sensitive Z)) := by
  simpa only [capacity,inv_pow,div_eq_mul_inv] using envelope_cycles.classification budget

theorem cubic_shots :
    ∃ u : Checks (fun n => (n+1)^3), fits cell u ∧ orders envelope (schedule u) := by
  rw [(envelope_criterion _).1]
  intro hs
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff 1).mp
  refine hs.congr fun n => ?_
  push_cast
  field_simp

theorem subcubic_budget (budget : ℕ → ℕ) (p K : ℝ) (hp : p < 3)
    (hu : ∀ᶠ n in atTop, (budget n:ℝ) ≤ K * ((n:ℝ)+1)^p) :
    Summable (fun n => (budget n:ℝ) * capacity n) := by
  have hh := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (show p-4 < -1 by linarith))
  have hv : ∀ᶠ n in atTop, (budget n:ℝ) * capacity n ≤ K * (↑(n+1:ℕ):ℝ)^(p-4) := by
    filter_upwards [hu] with n hn
    refine (mul_le_mul_of_nonneg_right hn (capacity_pos n).le).trans (le_of_eq ?_)
    push_cast
    rw [Real.rpow_sub (by positivity),show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,capacity,inv_pow,div_eq_mul_inv,mul_assoc]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  apply (summable_nat_add_iff N).mp
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (capacity_pos _).le)
    (fun n => hN _ (Nat.le_add_left N n)) ((summable_nat_add_iff N).mpr (hh.mul_left K))

end Gravity.Plane.Grid.Amplitude
end
