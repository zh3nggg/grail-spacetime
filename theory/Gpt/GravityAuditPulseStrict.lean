import Gpt.GravityAuditPulseDust
import Gpt.GravityAuditPulseBoost

/-!
Sharp budgets for signed observer readings alone. In particular no condition
on timelike off-diagonal line integrals is used in the necessity direction.
The strict example has positive proper-time integrals on every timelike
line. Its limit as the velocity approaches light speed is positive after
division by the Lorentz factor, even though its actual null readings are
negative in every direction through an open set.
-/

noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone

variable {S : Field} {o U : Event} {A B : ℝ → ℝ} {n v : Vel} {N r : ℝ}
variable {O : Set Event}

def measured (S : Field) (o : Event) (v : Space) :=
  ∫ t : ℝ, S (Gravity.Flash.ray o (1,v) t) (1,v) (1,v)

/-- Only timelike tests of the contracted scalar have a sign condition. -/
structure Observed (S : Field) : Prop where
  smooth : ∀ x y, ContDiff ℝ ∞ (fun p => S p x y)
  symm : ∀ p x y, S p x y = S p y x
  conserved : ∀ w p, fderiv ℝ (fun q => S q (1,0) w) p (1,0) =
    ∑ i : Fin 3, fderiv ℝ (fun q => S q (0,axes i) w) p (0,axes i)
  traceless : ∀ p, Trace S p = 0
  shell_support : ∀ p ∉ shell, ∀ x y, S p x y = 0
  time : ∀ p U : Event, ‖U.2‖ < |U.1| →
    (∀ x y, HasCompactSupport (fun t => S (Gravity.Flash.ray p U t) x y) ∧
      Integrable (fun t => S (Gravity.Flash.ray p U t) x y)) ∧
    0 ≤ ∫ t, S (Gravity.Flash.ray p U t) U U
  light : ∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    (∀ x y, HasCompactSupport (fun t => S (Gravity.Flash.ray p U t) x y) ∧
      Integrable (fun t => S (Gravity.Flash.ray p U t) x y)) ∧
    (∫ t, S (Gravity.Flash.ray p U t) U U) ≤ -4 * |U.1|

def PositiveTime (S : Field) :=
  ∀ p U : Event, ‖U.2‖ < |U.1| → 0 < ∫ t : ℝ, S (Gravity.Flash.ray p U t) U U

def ResponseCap (S : Field) (o : Event) :=
  ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ᵐ v : Vel, 0 < gap v → gap v < d →
    measured S o (spatialVec v) ≤ M

def PositiveJump (S : Field) (o : Event) :=
  ∃ f : Space → ℝ, ContinuousOn f (closedBall 0 1) ∧
    (∀ v, ‖v‖ ≤ 1 → 0 < f v ∧ f v ≤ 1) ∧
    (∀ v, ‖v‖ < 1 → measured S o v = f v) ∧
    (∀ v, ‖v‖ = 1 → measured S o v ≤ -4)

def Strict (S : Field) :=
  Observed S ∧ PositiveTime S ∧ ∀ o ∈ patch, PositiveJump S o

theorem measured_coords (S : Field) (o : Event) (v : Vel) :
    response (coords S o) 0 v = measured S o (spatialVec v) := by
  unfold response measured
  simp_rw [read_line]

theorem ResponseCap.capped (hc : ResponseCap S o) (n : Vel) (r : ℝ) :
    Capped (coords S o) 0 n r := by
  obtain ⟨M,d,hM,hd,hc⟩ := hc
  refine ⟨M,d,hM,hd,?_⟩
  filter_upwards [hc] with v hv
  intro _ hv₀ hv₁
  rw [measured_coords]
  exact hv hv₀ hv₁

theorem PositiveJump.cap (hj : PositiveJump S o) : ResponseCap S o := by
  obtain ⟨f,_,hp,ht,_⟩ := hj
  refine ⟨1,1,one_pos,one_pos,?_⟩
  filter_upwards with v
  intro hv _
  have hx : ‖spatialVec v‖ < 1 := by
    rw [norm_spatial,Real.sqrt_lt (a2_pos v) zero_le_one]
    simpa using (sub_pos.mp hv : a2 v < 1)
  exact (ht _ hx).le.trans (hp _ hx.le).2

theorem PositiveJump.limit (hj : PositiveJump S o) {x : Space} (hx : ‖x‖ = 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ measured S o x ≤ -4 ∧
      Tendsto (measured S o) (𝓝[ball 0 1] x) (𝓝 c) := by
  obtain ⟨f,hh,hp,ht,hu⟩ := hj
  refine ⟨f x,(hp x hx.le).1,(hp x hx.le).2,hu x hx,?_⟩
  have he : x ∈ closedBall (0:Space) 1 := by simp [hx]
  refine ((hh x he).mono_left (nhdsWithin_mono _ ball_subset_closedBall)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (ht _ (by simpa [Metric.mem_ball] using hz)).symm

theorem Model.observed (h : Model S) : Observed S := by
  refine ⟨h.smooth,h.symm,h.conserved,h.traceless,h.shell_support,?_,?_⟩
  · intro p U ht
    exact ⟨fun x y => ⟨(h.time p U ht x y).1,(h.time p U ht x y).2.1⟩,(h.energy p) U ht⟩
  intro p hp U hu hv
  obtain ⟨hl,hh⟩ := h.light p hp U hu hv
  exact ⟨hl,hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

theorem Model.response_zero (h : Model S) (o : Event) {v : Space} (hv : ‖v‖ < 1) :
    measured S o v = 0 :=
  (h.time o (1,v) (hv.trans_eq abs_one.symm) (1,v) (1,v)).2.2

theorem Model.response_cap (h : Model S) (o : Event) : ResponseCap S o := by
  refine ⟨1,1,one_pos,one_pos,?_⟩
  filter_upwards with v
  intro hv _
  have hx : ‖spatialVec v‖ < 1 := by
    rw [norm_spatial,Real.sqrt_lt (a2_pos v) zero_le_one]
    simpa using (sub_pos.mp hv : a2 v < 1)
  exact (h.response_zero o hx).le.trans zero_le_one

theorem Observed.regular (h : Observed S) : Regular S :=
  ⟨fun x y => (h.smooth x y).of_le (by simp),h.symm,h.conserved⟩

theorem Observed.energy (h : Observed S) (o : Event) : Energy S o :=
  fun U hU => (h.time o U hU).2

theorem Observed.core (h : Observed S) (ho : o ∈ patch) : Core S o 2 := by
  intro p hp u w
  apply h.shell_support
  intro hx
  change |o.1| + ‖o.2‖ < 1/2 at ho
  change abs (‖o.2+p.2‖ - |o.1+p.1|) ≤ 3/2 at hx
  have ht := abs_sub (o.1+p.1) o.1
  rw [add_sub_cancel_left] at ht
  linarith [(abs_le.mp hx).1,norm_add_le o.2 p.2]

theorem Observed.ceiling (h : Observed S) (hb : LinearBound S) (ho : o ∈ patch) :
    Ceiling (coords S o) 0 := by
  obtain ⟨M,hm,hF⟩ := hb.frame ho
  apply ceiling_of_linear (h.regular.c1 o) (core_transfer (h.core ho)) hm
  intro t v i j
  let p := cart (Gravity.QEI.Flux.ray 0 (t,v))
  have he : p.1 = t := by
    change Gravity.QEI.Flux.ray 0 (t,v) 0 = t
    simp [Gravity.QEI.Flux.ray,Gravity.QEI.Cone.affine]
  change |S (o+p) (axis i) (axis j)| ≤ _
  have hx := hF p.1 p.2 i j
  rw [Prod.mk.eta,he] at hx
  exact hx

theorem Observed.budget (h : Observed S) (hl : LinearBound S) (ho : o ∈ patch)
    (hx : CoversCosts A B) : Budget S o A B := by
  obtain ⟨a,b,ha,hb,hc⟩ := hx
  obtain ⟨M,hm,hF⟩ := hl.frame ho
  obtain ⟨N,hn,hN,_⟩ := (h.ceiling hl ho).upper (h.regular.c1 o)
  let C := max (2*M/a) (N/b)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h₁ : 2*M ≤ C*a := (div_le_iff₀ ha).mp (le_max_left _ _)
  have h₂ : N ≤ C*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_ge_atTop (2:ℝ)] with u hU hu
  intro t ht
  have h₀ : 0 ≤ u := ht ▸ abs_nonneg t
  constructor
  · intro x i j
    calc
      _ ≤ M * (2+|t|) := hF _ _ _ _
      _ ≤ 2*M*u := by rw [ht]; nlinarith
      _ ≤ C*a*u := mul_le_mul_of_nonneg_right h₁ h₀
      _ ≤ C*A u := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU.1 hC.le
  calc
    _ ≤ N * |t|^3 := hN t
    _ ≤ C*b*u^3 := by rw [ht]; exact mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ C*B u := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU.2 hC.le

private def observerCutoff (S : Field) (k : ℕ) : Set (Event × ↥sky) :=
  {z | z.1 ∉ patch} ∪ ⋂ t : ℝ, ⋂ (_ : (k : ℝ) ≤ |t|), ⋂ i : Fin 4, ⋂ j : Fin 4, {z |
    S (Gravity.Flash.ray z.1 (1,spatialVec z.2.val) t) (axis i) (axis j) = 0}

private lemma observerCutoff_closed (h : Observed S) (k : ℕ) : IsClosed (observerCutoff S k) := by
  apply IsClosed.union (patch_open.preimage continuous_fst).isClosed_compl
  refine isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_iInter fun i => isClosed_iInter fun j => ?_
  apply isClosed_eq _ continuous_const
  apply (h.smooth (axis i) (axis j)).continuous.comp
  unfold Gravity.Flash.ray spatialVec
  fun_prop

private lemma observerCutoff_cover (h : Observed S) : ⋃ k, observerCutoff S k = univ := by
  apply eq_univ_of_forall
  rintro ⟨p,v⟩
  apply mem_iUnion.mpr
  by_cases hp : p ∈ patch
  · have hv : a2 v.val = 1 := v.property
    obtain ⟨hl,_⟩ := h.light p hp (1,spatialVec v.val) one_ne_zero (by
      change ‖spatialVec v.val‖ = |(1:ℝ)|
      rw [norm_spatial,hv,Real.sqrt_one,abs_one])
    let f := fun (i j : Fin 4) t =>
      S (Gravity.Flash.ray p (1,spatialVec v.val) t) (axis i) (axis j)
    have hc (i j) : IsCompact (tsupport (f i j)) := (hl (axis i) (axis j)).1
    choose C hb using fun i j => (hc i j).exists_bound_of_continuousOn
      (continuous_id.continuousOn : ContinuousOn (fun t => t) (tsupport (f i j)))
    let M := ∑ i, ∑ j, |C i j|
    obtain ⟨k,hk⟩ := exists_nat_gt M
    refine ⟨k,Or.inr ?_⟩
    simp only [mem_iInter,mem_ofPred_eq]
    intro t ht i j
    by_contra ht'
    have h₀ : t ∈ tsupport (f i j) := subset_closure (show t ∈ Function.support (f i j) from ht')
    have h₁ : |C i j| ≤ M := by
      refine (Finset.single_le_sum (f := fun a => |C i a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun a => ∑ j, |C a j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h₂ : ‖t‖ ≤ C i j := hb i j t h₀
    rw [Real.norm_eq_abs] at h₂
    exact hk.not_ge (ht.trans (h₂.trans ((le_abs_self _).trans h₁)))
  exact ⟨0,Or.inl hp⟩

theorem Observed.tube (h : Observed S) (hO : IsOpen O) (ho : O.Nonempty)
    (hu : O ⊆ patch) :
    ∃ Q : Set Event, IsOpen Q ∧ Q.Nonempty ∧ Q ⊆ O ∧
      ∃ (n : Vel) (ρ N : ℝ), a2 n = 1 ∧ 0 < ρ ∧ 1 ≤ N ∧
        ∀ p ∈ Q, UniformZero S p n ρ N := by
  let : CompactSpace sky := isCompact_iff_compactSpace.mp sky_compact
  have hd := dense_iUnion_interior_of_closed (observerCutoff_closed h) (observerCutoff_cover h)
  have hn : ![1,0,0] ∈ sky := by
    change a2 ![1,0,0] = 1
    norm_num [a2,Fin.sum_univ_succ]
  obtain ⟨p,hp⟩ := ho
  have ht : (O ×ˢ (univ : Set ↥sky)).Nonempty :=
    ⟨(p,⟨_,hn⟩),hp,mem_univ _⟩
  obtain ⟨⟨q,v⟩,hq,hv⟩ := hd.inter_open_nonempty (O ×ˢ (univ : Set ↥sky))
    (hO.prod isOpen_univ) ht
  obtain ⟨k,hk⟩ := mem_iUnion.mp hv
  have hop : IsOpen ((O ×ˢ (univ : Set ↥sky)) ∩ interior (observerCutoff S k)) :=
    (hO.prod isOpen_univ).inter isOpen_interior
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hop
    (q,v) ⟨hq,hk⟩
  let Q := Metric.ball q (r/2)
  have hi {p : Event} (hp : dist p q < r) {w : ↥sky} (hw : dist w v < r) :
      p ∈ O ∧ (p,w) ∈ observerCutoff S k := by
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
  intro o ho p hp w hw hw' t ht i j
  have hpq : dist p q < r := by
    have h₀ := Metric.mem_ball.mp ho
    linarith [dist_triangle p o q]
  obtain ⟨h₁,h₂⟩ := hi hpq (w:=⟨w,hw⟩) (hw'.trans (half_lt_self hr))
  have hs := h₂.resolve_left (fun hm => hm (hu h₁))
  simp only [mem_iInter,mem_ofPred_eq] at hs
  exact hs t ((le_max_left _ _).trans ht) i j

private lemma observer_ray (S : Field) (o : Event) (t : ℝ) (v : Vel) (i j : Fin 4) :
    F (coords S o) 0 i j (t,v) =
      S (Gravity.Flash.ray o (1,spatialVec v) t) (axis i) (axis j) := by
  have he : Gravity.QEI.Flux.ray (0:Pt) (t,v) = t • driver v := by
    funext i
    simp [Gravity.QEI.Flux.ray,affine]
  rw [F,coords,he,map_smul,cart_driver]
  rfl

theorem UniformZero.observed_hard (hz : UniformZero S o n r N) (hr : 0 < r) (hN : 1 ≤ N)
    (h : Observed S) (ho : o ∈ patch)
    (hv : a2 v = 1) (hd : dist v n < r) (t : ℝ) (ht : N ≤ t) :
    Gravity.QEI.Flux.hard (coords S o) 0 t v ≤ -4 := by
  have hp : 0 < t := zero_lt_one.trans_le (hN.trans ht)
  have he : ∀ s ∉ Ioc (-t) t, W (coords S o) 0 (s,v) = 0 := by
    intro s hs
    have hu : N ≤ |s| := ht.trans (le_of_not_gt fun hx =>
      hs ⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩)
    have hw (i j) : F (coords S o) 0 i j (s,v) = 0 := by
      rw [observer_ray]
      exact hz o (by simpa using hr) v hv hd s hu i j
    unfold F at hw
    simp [W,reading,hw]
  rw [Gravity.QEI.Flux.hard,Gravity.QEI.Flux.primitive,intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero he]
  simp_rw [read_line]
  have hh := (h.light o ho (1,spatialVec v) one_ne_zero (by
    change ‖spatialVec v‖ = |(1:ℝ)|
    rw [norm_spatial,hv,Real.sqrt_one,abs_one])).2
  simpa only [abs_one,mul_one] using hh

theorem Observed.band (h : Observed S) (ho : o ∈ patch)
    (hn : a2 n = 1) (hr : 0 < r) (hN : 1 ≤ N) (hz : UniformZero S o n r N)
    (hc : ResponseCap S o) : BandFloor (coords S o) 0 ∧ BandPeaks (coords S o) 0 := by
  have hp := core_transfer (h.core ho)
  have hf := capped_floor (h.regular.c1 o) (h.regular.cons o) (h.regular.symm o)
    (energy_transfer (h.energy o)) (trace_free h.traceless o) hp hn
    (by positivity) (show (0:ℝ) < 4 by norm_num) N (hz.clear hr hN)
    (fun _ hw hw' => hz.observed_hard hr hN h ho hw
      ((hw'.trans_le (min_le_left _ _)).trans (half_lt_self hr))) (hc.capped n _)
  exact ⟨hf,hf.peaks (h.regular.c1 o) hp⟩

def SampleCosts (S : Field) (A B : ℝ → ℝ) :=
  ∀ O : Set Event, IsOpen O → O.Nonempty → O ⊆ patch →
    ∃ o ∈ O, ResponseCap S o ∧ Budget S o A B

theorem Observed.necessary (h : Observed S) (hx : SampleCosts S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    CoversCosts A B := by
  obtain ⟨Q,hQ,hq,hs,n,r,N,hn,hr,hN,hz⟩ := h.tube patch_open ⟨_,patch_zero⟩ Subset.rfl
  obtain ⟨o,ho,hc,hb'⟩ := hx Q hQ hq hs
  exact hb'.of_band (h.band (hs ho) hn hr hN (hz o ho) hc).2 ha hb

/-! A one-parameter deformation of the cancelling pulse. -/

variable {c : ℝ}

def augmented (S : Field) (c : ℝ) : Field := S + c • Dust.field

lemma augmented_apply (S : Field) (c : ℝ) (p x y : Event) :
    augmented S c p x y = S p x y + c * Dust.field p x y := rfl

theorem Model.augmented_smooth (h : Model S) (c : ℝ) (x y : Event) :
    ContDiff ℝ ∞ (fun p => augmented S c p x y) :=
  (h.smooth x y).add (contDiff_const.mul (Dust.smooth x y))

lemma Model.augmented_derivative (h : Model S) (c : ℝ) (x y p u : Event) :
    fderiv ℝ (fun q => augmented S c q x y) p u =
      fderiv ℝ (fun q => S q x y) p u + c * fderiv ℝ (fun q => Dust.field q x y) p u := by
  have hd : DifferentiableAt ℝ (fun q => Dust.field q x y) p :=
    (Dust.smooth x y).differentiable (by simp) p
  change fderiv ℝ ((fun q => S q x y) + fun q => c * Dust.field q x y) p u = _
  rw [fderiv_add ((h.smooth x y).differentiable (by simp) p) (hd.const_mul c),
    fderiv_const_mul hd]
  rfl

theorem Model.augmented_cons (h : Model S) (c : ℝ) (w p : Event) :
    fderiv ℝ (fun q => augmented S c q (1,0) w) p (1,0) =
      ∑ i : Fin 3, fderiv ℝ (fun q => augmented S c q (0,axes i) w) p (0,axes i) := by
  simp_rw [h.augmented_derivative]
  rw [h.conserved,Finset.sum_add_distrib,← Finset.mul_sum]
  exact congrArg (fun z : ℝ => (∑ i : Fin 3,
    fderiv ℝ (fun q => S q (0,axes i) w) p (0,axes i)) + c*z) (Dust.conservation w p)

theorem Model.augmented_trace (h : Model S) (c : ℝ) (p : Event) :
    Trace (augmented S c) p = 0 := by
  have he : Trace (augmented S c) p = Trace S p + c * Trace Dust.field p := by
    simp only [Trace,augmented_apply,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [he,h.traceless,Dust.trace,mul_zero,add_zero]

lemma augmented_compact {p U x y : Event} (c : ℝ)
    (hs : HasCompactSupport (fun t => S (Gravity.Flash.ray p U t) x y) ∧
      Integrable (fun t => S (Gravity.Flash.ray p U t) x y))
    (hd : HasCompactSupport (fun t => Dust.field (Gravity.Flash.ray p U t) x y) ∧
      Integrable (fun t => Dust.field (Gravity.Flash.ray p U t) x y)) :
    HasCompactSupport (fun t => augmented S c (Gravity.Flash.ray p U t) x y) ∧
      Integrable (fun t => augmented S c (Gravity.Flash.ray p U t) x y) :=
  ⟨hs.1.add (hd.1.mul_left (f := fun _ => c)),hs.2.add (hd.2.const_mul c)⟩

lemma augmented_integral {p U : Event} (c : ℝ)
    (hs : Integrable (fun t => S (Gravity.Flash.ray p U t) U U))
    (hd : Integrable (fun t => Dust.field (Gravity.Flash.ray p U t) U U)) :
    (∫ t, augmented S c (Gravity.Flash.ray p U t) U U) =
      (∫ t, S (Gravity.Flash.ray p U t) U U) + c * ∫ t, Dust.field (Gravity.Flash.ray p U t) U U := by
  simp only [augmented_apply]
  rw [integral_add hs (hd.const_mul c),integral_const_mul]

theorem Model.augmented_time (h : Model S) (c : ℝ) (p U : Event) (ht : ‖U.2‖ < |U.1|) :
    (∫ t, augmented S c (Gravity.Flash.ray p U t) U U) =
      c * ∫ t, Dust.field (Gravity.Flash.ray p U t) U U := by
  obtain ⟨_,hi,hz⟩ := h.time p U ht U U
  rw [augmented_integral c hi (Dust.time_int p ht U U),hz,zero_add]

theorem Model.augmented_positive (h : Model S) (hc : 0 < c) : PositiveTime (augmented S c) := by
  intro p U ht
  rw [h.augmented_time c p U ht]
  exact mul_pos hc (Dust.strict p ht)

theorem Model.augmented_observed (h : Model S) (hc : 0 < c) (hb : c * Dust.allowance ≤ 1) :
    Observed (augmented S c) := by
  refine ⟨h.augmented_smooth c,?_,h.augmented_cons c,h.augmented_trace c,?_,?_,?_⟩
  · intro p x y
    rw [augmented_apply,augmented_apply,h.symm p x y,Dust.regular.symmetric p x y]
  · intro p hp x y
    rw [augmented_apply,h.shell_support p hp,Dust.support p hp,mul_zero,add_zero]
  · intro p U ht
    refine ⟨?_,(h.augmented_positive hc p U ht).le⟩
    intro x y
    obtain ⟨hs,hi,_⟩ := h.time p U ht x y
    exact augmented_compact c ⟨hs,hi⟩ ⟨Dust.time_compact p ht x y,Dust.time_int p ht x y⟩
  intro p hp U hu hv
  obtain ⟨hs,hi⟩ := h.light p hp U hu hv
  refine ⟨fun x y => augmented_compact c (hs x y)
    ⟨Dust.light_compact hp hu hv x y,Dust.light_int hp hu hv x y⟩,?_⟩
  rw [augmented_integral c (hs U U).2 (Dust.light_int hp hu hv U U)]
  have he := mul_le_mul_of_nonneg_left (Dust.light_bound hp hu hv) hc.le
  rw [mul_left_comm c] at he
  have hh := he.trans (mul_le_of_le_one_right (abs_nonneg _) hb)
  linarith only [hi,hh,abs_nonneg U.1]

theorem Model.augmented_jump (h : Model S) (hc : 0 < c) (hb : c * Dust.allowance ≤ 1)
    (ho : o ∈ patch) : PositiveJump (augmented S c) o := by
  refine ⟨fun v => c * Dust.mean o v,continuousOn_const.mul (Dust.mean_cont ho),?_,?_,?_⟩
  · intro v hv
    exact ⟨mul_pos hc (Dust.mean_pos ho hv),
      (mul_le_mul_of_nonneg_left (Dust.mean_bound ho hv) hc.le).trans hb⟩
  · intro v hv
    exact h.augmented_time c o (1,v) (hv.trans_eq abs_one.symm)
  intro v hv
  have hh := ((h.augmented_observed hc hb).light o ho (1,v) one_ne_zero (hv.trans abs_one.symm)).2
  simpa only [measured,abs_one,mul_one] using hh

theorem Model.augmented_strict (h : Model S) (hc : 0 < c) (hb : c * Dust.allowance ≤ 1) :
    Strict (augmented S c) :=
  ⟨h.augmented_observed hc hb,h.augmented_positive hc,fun _ ho => h.augmented_jump hc hb ho⟩

theorem LinearBound.augmented (hl : LinearBound S) (c : ℝ) :
    LinearBound (Gravity.Flash.Pulse.augmented S c) := by
  intro u w
  obtain ⟨C,hC,hb⟩ := hl u w
  let M := |c| * (Dust.total * ((|u.1|+‖u.2‖) * (|w.1|+‖w.2‖)))
  have ht := Dust.total_pos
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨C+M,by positivity,?_⟩
  intro p
  rw [augmented_apply,add_mul]
  apply (abs_add_le _ _).trans (add_le_add (hb p) _)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (Dust.bounded u w p) (abs_nonneg c)).trans
    (le_mul_of_one_le_right hm (le_add_of_nonneg_right (abs_nonneg _)))

/-! The two normalizations of a timelike reading. -/

theorem PositiveJump.proper_bounds (hj : PositiveJump S o) :
    ∃ m : ℝ, 0 < m ∧ ∀ v, a2 v < 1 →
      m * lorentz v ≤ proper (coords S o) 0 v ∧ proper (coords S o) 0 v ≤ lorentz v := by
  obtain ⟨f,hf,hp,ht,_⟩ := hj
  obtain ⟨w,hw,hm⟩ := (isCompact_closedBall (0:Space) 1).exists_isMinOn
    ⟨_,mem_closedBall_self zero_le_one⟩ hf
  have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  refine ⟨f w,(hp w hw').1,?_⟩
  intro v hv
  have he : ‖spatialVec v‖ < 1 := by
    rw [norm_spatial,Real.sqrt_lt (a2_pos v) zero_le_one]
    simpa using hv
  have hh : spatialVec v ∈ closedBall (0:Space) 1 := by
    simpa [Metric.mem_closedBall] using he.le
  have hu : 0 ≤ lorentz v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [proper_response _ _ hv,measured_coords,ht _ he,mul_comm (f w)]
  exact ⟨mul_le_mul_of_nonneg_left (hm hh) hu,mul_le_of_le_one_right hu (hp _ he.le).2⟩

theorem PositiveJump.proper_limit (hj : PositiveJump S o) (hn : a2 n = 1) :
    Tendsto (proper (coords S o) 0) (𝓝[{v | a2 v < 1}] n) atTop := by
  obtain ⟨m,hm,hb⟩ := hj.proper_bounds
  have h₀ : Tendsto (fun v => Real.sqrt (gap v)) (𝓝[{v | a2 v < 1}] n) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun v => Real.sqrt (gap v)) := by
        unfold gap a2
        fun_prop
      simpa only [ContinuousWithinAt,gap,hn,sub_self,Real.sqrt_zero] using
        hcont.continuousWithinAt (x:=n) (s:={v | a2 v < 1})
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact Real.sqrt_pos.mpr (sub_pos.mpr hv)
  have hl : Tendsto lorentz (𝓝[{v | a2 v < 1}] n) atTop := tendsto_inv_nhdsGT_zero.comp h₀
  refine tendsto_atTop_mono' _ ?_ (hl.const_mul_atTop hm)
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (hb v hv).1

lemma velocity_neBot (hn : a2 n = 1) : NeBot (𝓝[{v | a2 v < 1}] n) := by
  have ht : Tendsto (fun a : ℝ => a • n) (𝓝[<] 1) (𝓝[{v | a2 v < 1}] n) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun a : ℝ => a • n) := by fun_prop
      simpa only [one_smul] using (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio 1))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with a ha ha'
    rw [a2_smul,hn,mul_one]
    change a < 1 at ha
    change 0 < a at ha'
    nlinarith
  exact ht.neBot

theorem PositiveJump.boundary (hj : PositiveJump S o) (hn : a2 n = 1) :
    NeBot (𝓝[{v | a2 v < 1}] n) ∧ response (coords S o) 0 n ≤ -4 ∧
    (∃ c ∈ Ioc (0:ℝ) 1, Tendsto (response (coords S o) 0)
      (𝓝[{v | a2 v < 1}] n) (𝓝 c)) ∧
    Tendsto (proper (coords S o) 0) (𝓝[{v | a2 v < 1}] n) atTop := by
  have hv : ‖spatialVec n‖ = 1 := by rw [norm_spatial,hn,Real.sqrt_one]
  obtain ⟨c,hc,hc',hz,ht⟩ := hj.limit hv
  refine ⟨velocity_neBot hn,by rw [measured_coords]; exact hz,
    ⟨c,⟨hc,hc'⟩,?_⟩,hj.proper_limit hn⟩
  have hs : Tendsto spatialVec (𝓝[{v | a2 v < 1}] n) (𝓝[ball 0 1] (spatialVec n)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous spatialVec := by unfold spatialVec; fun_prop
      exact hc.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin] with v hv'
    rw [Metric.mem_ball,dist_zero_right,norm_spatial,Real.sqrt_lt (a2_pos v) zero_le_one]
    simpa using (show a2 v < 1 from hv')
  exact (ht.comp hs).congr' (Eventually.of_forall fun v => (measured_coords S o v).symm)

theorem Strict.sample (h : Strict S) (hx : OftenBudget S A B) : SampleCosts S A B := by
  intro O hO ho hs
  obtain ⟨p,hp,hb⟩ := hx O hO ho hs
  exact ⟨p,hp,(h.2.2 p (hs hp)).cap,hb⟩

theorem Strict.necessary (h : Strict S) (hx : OftenBudget S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    CoversCosts A B := h.1.necessary (h.sample hx) ha hb

theorem Model.perturb (h : Model S) (hl : LinearBound S) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < ε ∧ Strict (augmented S c) ∧ LinearBound (augmented S c) ∧
      ∀ p ∈ patch, ∀ v : Space, ‖v‖ < 1 → 0 < measured (augmented S c) p v ∧
        measured (augmented S c) p v < ε := by
  have hd := Dust.allowance_pos
  let c := min (ε/2) (min (ε/2 / Dust.allowance) (1/Dust.allowance))
  have hc : 0 < c := by unfold c; positivity
  have hb : c * Dust.allowance ≤ 1 := (le_div_iff₀ hd).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hh : c * Dust.allowance ≤ ε/2 := (le_div_iff₀ hd).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨c,hc,(min_le_left _ _).trans_lt (half_lt_self he),h.augmented_strict hc hb,
    hl.augmented c,?_⟩
  intro p hp v hv
  have hx : measured (augmented S c) p v = c * Dust.mean p v :=
    h.augmented_time c p (1,v) (hv.trans_eq abs_one.symm)
  rw [hx]
  exact ⟨mul_pos hc (Dust.mean_pos hp hv.le),
    (mul_le_mul_of_nonneg_left (Dust.mean_bound hp hv.le) hc.le).trans_lt
      (hh.trans_lt (half_lt_self he))⟩

/-!
Any nonzero linear functional on spacetime has nonzero pairing
with a null vector in every open solid angle. This permits testing the
integrated tensor with vectors independent of the line tangent.
-/

namespace Dust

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

lemma causal_weight (n : Sky) {x : Event} (hx : ‖x.2‖ ≤ x.1) : 0 ≤ weight n.val x :=
  sub_nonneg.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (by rw [unit,mul_one]; exact hx)))

theorem full_test (p U x y : Event) (ht : ‖U.2‖ < |U.1|) (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : x = y ∨ (‖x.2‖ ≤ x.1 ∧ ‖y.2‖ ≤ y.1)) :
    0 < ∫ t : ℝ, Dust.field (Gravity.Flash.ray p U t) x y := by
  have hn (q : Event) (n : Sky) : 0 ≤ packet x y q n.val := by
    rcases hc with rfl|⟨hx',hy'⟩
    · rw [packet,mul_left_comm]
      exact mul_nonneg bump.nonneg (mul_self_nonneg _)
    exact mul_nonneg (causal_weight n hx') (mul_nonneg bump.nonneg (causal_weight n hy'))
  have hit : ∃ (t : ℝ) (n : Sky), bump (offset (Gravity.Flash.ray p U t) n.val) ≠ 0 := by
    by_contra! hz
    have he := strict p ht
    simp [field_eq,value,packet,hz] at he
  obtain ⟨t,n,he⟩ := hit
  obtain ⟨m,hm⟩ := nonzero_packet hx hy _ n he
  refine integral_pos_of_integrable_nonneg_ne_zero (along_cont p U x y) (time_int p ht x y)
    (fun s => ?_) (x:=t) (ne_of_gt ?_)
  · change 0 ≤ Dust.field _ _ _
    rw [field_eq,value]
    exact integral_nonneg (hn _)
  rw [field_eq,value]
  exact integral_pos_of_integrable_nonneg_ne_zero (packet_cont _ _ _) (packet_int _ _ _) (hn _) hm

end Dust

def FullTests (S : Field) :=
  ∀ p U x y : Event, ‖U.2‖ < |U.1| → x ≠ 0 → y ≠ 0 →
    (x = y ∨ (‖x.2‖ ≤ x.1 ∧ ‖y.2‖ ≤ y.1)) →
      0 < ∫ t : ℝ, S (Gravity.Flash.ray p U t) x y

theorem Model.augmented_tests (h : Model S) (hc : 0 < c) : FullTests (augmented S c) := by
  intro p U x y ht hx hy hw
  obtain ⟨_,hi,hz⟩ := h.time p U ht x y
  simp only [augmented_apply]
  rw [integral_add hi ((Dust.time_int p ht x y).const_mul c),hz,zero_add,integral_const_mul]
  exact mul_pos hc (Dust.full_test p U x y ht hx hy hw)

def Both (S : Field) (A B : ℝ → ℝ) :=
  Model S ∧ LinearBound S ∧ (∀ p ∈ patch, Budget S p A B) ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < ε ∧
      Strict (augmented S c) ∧ FullTests (augmented S c) ∧ LinearBound (augmented S c) ∧
      (∀ p ∈ patch, Budget (augmented S c) p A B) ∧
      (∀ p ∈ patch, ∀ v : Space, ‖v‖ < 1 →
        0 < measured (augmented S c) p v ∧ measured (augmented S c) p v < ε)

theorem both_of_costs (hc : CoversCosts A B) : ∃ S : Field, Both S A B := by
  obtain ⟨K⟩ := mollifier_exists
  have h := model K
  have hl := linear K
  refine ⟨_,h,hl,fun _ hp => h.budget hl hp hc,?_⟩
  intro ε he
  obtain ⟨c,hc₀,hc₁,hs,hb,hm⟩ := h.perturb hl he
  exact ⟨c,hc₀,hc₁,hs,h.augmented_tests hc₀,hb,fun _ hp => hs.1.budget hb hp hc,hm⟩

private lemma often_of_all (hx : ∀ p ∈ patch, Budget S p A B) : OftenBudget S A B := by
  intro O _ ho hs
  obtain ⟨p,hp⟩ := ho
  exact ⟨p,hp,hx p (hs hp)⟩

theorem observer_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    ((∃ S, Observed S ∧ SampleCosts S A B) ↔ CoversCosts A B) ∧
    ((∃ S, Strict S ∧ OftenBudget S A B) ↔ CoversCosts A B) ∧
    ((∃ S, Strict S ∧ ∀ o ∈ patch, Budget S o A B) ↔ CoversCosts A B) ∧
    ((∃ S, Both S A B) ↔ CoversCosts A B) := by
  have he (hc : CoversCosts A B) : ∃ S, Strict S ∧ ∀ o ∈ patch, Budget S o A B := by
    obtain ⟨S,h⟩ := both_of_costs hc
    obtain ⟨_,_,_,hs,_,_,hg,_⟩ := h.2.2.2 1 one_pos
    exact ⟨_,hs,hg⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,he⟩,⟨?_,both_of_costs⟩⟩
  · rintro ⟨_,h,hx⟩
    exact h.necessary hx ha hb
  · intro hc
    obtain ⟨_,h,hx⟩ := he hc
    exact ⟨_,h.1,h.sample (often_of_all hx)⟩
  · rintro ⟨_,h,hx⟩
    exact h.necessary hx ha hb
  · intro hc
    obtain ⟨_,h,hx⟩ := he hc
    exact ⟨_,h,often_of_all hx⟩
  · rintro ⟨_,h,hx⟩
    exact h.necessary (often_of_all hx) ha hb
  rintro ⟨_,h⟩
  obtain ⟨_,_,_,hs,_,_,hg,_⟩ := h.2.2.2 1 one_pos
  exact hs.necessary (often_of_all hg) ha hb

theorem signed_example : IsOpen patch ∧ (0 : Event) ∈ patch ∧
    ∃ S : Field, Both S (fun u => u) (fun u => u^3) :=
  ⟨patch_open,patch_zero,both_of_costs ⟨1,1,one_pos,one_pos,
    Eventually.of_forall (fun u => by simp)⟩⟩

#print axioms measured_coords
#print axioms PositiveJump.limit
#print axioms PositiveJump.proper_bounds
#print axioms PositiveJump.proper_limit
#print axioms PositiveJump.boundary
#print axioms Model.response_zero
#print axioms Observed.band
#print axioms Observed.necessary
#print axioms Model.augmented_time
#print axioms Model.augmented_strict
#print axioms Dust.full_test
#print axioms Model.augmented_tests
#print axioms Model.perturb
#print axioms both_of_costs
#print axioms Strict.necessary
#print axioms observer_iff
#print axioms signed_example

end Gravity.Flash.Pulse
