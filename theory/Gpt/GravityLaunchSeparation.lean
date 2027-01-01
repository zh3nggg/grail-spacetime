import Gpt.GravityLaunchInvariant
import Gpt.GravityLaunchReadout

/-!
Sharp inverse criteria even when recovery means only the existence
of a global isometry. On the obstruction side it is enough to ask
for a surjective C³ map whose pullback is the original metric.
-/
noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Readout Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ r : Allowance}
    {β : FieldVec 2 → ℝ}

def VacuumMaps (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E → Same m β w δ D E S T → MapsOnto D E

def SourceMaps (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance) (κ : ℝ)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Same m β w δ D E S T → MapsOnto D E

theorem VacuumMaps.timed (h : VacuumMaps m β w δ S T)
    (hw : Valid w) (hδ : Valid δ) (hr : Reposition S β w δ r)
    (hd : VacuumProfile D) (he : VacuumProfile E)
    (hi : Paired m r D E S T) : MapsOnto D E :=
  h _ _ hd he (hr.same hw hδ hd.1.continuous hd.2.1 he.1.continuous he.2.1 hi)

theorem SourceMaps.vacuum (h : SourceMaps m β w δ κ S T) (hk : 0 < κ) :
    VacuumMaps m β w δ S T :=
  fun _ _ hd he hh => h _ _ _ _ (hd.energy hk) (he.energy hk) hh

theorem SourceMaps.timed (h : SourceMaps m β w δ κ S T)
    (hw : Valid w) (hδ : Valid δ) (hr : Reposition S β w δ r)
    {A B : MetricField 2} (hd : EnergySolution κ D A) (he : EnergySolution κ E B)
    (hi : Paired m r D E S T) : MapsOnto D E :=
  h _ _ _ _ hd he (hr.same hw hδ hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hi)

theorem VacuumMaps.harmonic (h : VacuumMaps m β w δ S T)
    (hw : Valid w) (hδ : Valid δ) (hb : Weights S β) : HarmonicSites S := by
  by_contra hn
  obtain ⟨D,E,hd,he,_,hh,hne⟩ := vacuum_ambiguity hn
  have hm := h.timed hw hδ (Or.inl ⟨rfl,hb⟩) hd he (fun a _ => fit_sync (hh a) hw m)
  obtain ⟨U,L,hi⟩ := hm.linear hd.1 hd.2.1 he.1 he.2.1
  exact hne U L hi

theorem SourceMaps.flat (h : SourceMaps m β w δ κ S T) (hk : 0 < κ)
    (hw : Valid w) (hδ : Valid δ) (hb : Weights S β)
    (hm : M.IsSymm) (hp : 0 ≤ M.trace)
    (hc : ∀ a, ∀ᶠ b in 𝓝[>] a, Catalogue (fun _ => M) 0 S a b b) : M = 0 := by
  have hd : RegularTide ∞ (fun _ => M) := ⟨contDiff_const,fun _ => hm⟩
  have he : RegularTide ∞ 0 := ⟨contDiff_const,fun _ => Matrix.isSymm_zero⟩
  obtain ⟨A,hA⟩ := hd.energy (fun _ => hp) hk
  obtain ⟨B,hB⟩ := he.energy (fun _ => by simp) hk
  have hi := h.timed hw hδ (Or.inl ⟨rfl,hb⟩) hB hA
    (fun a _ => fit_sync ((hc a).mono fun _ hh => hh.symm) hw m)
  obtain ⟨U,L,hh⟩ := hi.linear he.1 he.2 hd.1 hd.2
  simpa using hh 0

theorem SourceMaps.resolving (h : SourceMaps m β w δ κ S T) (hk : 0 < κ)
    (hw : Valid w) (hδ : Valid δ) (hb : Weights S β) : Seventh.Resolving S := by
  have hf := (h.vacuum hk).harmonic hw hδ hb
  refine ⟨hf,?_,?_⟩
  · intro hn
    exact one_ne_zero (h.flat hk hw hδ hb Matrix.isSymm_one (by norm_num [trace_fin_two])
      (radial_catalogues ((cocircular_iff S).mp hn)))
  intro M hm hv hd
  by_cases hn : M.trace = 0
  · exact hf _ hm hn hv
  have hb' : (M.trace • M).IsSymm := by
    change (M.trace • M)ᵀ = _
    rw [transpose_smul,hm.eq]
  have hc : (M.trace • M).trace = M.trace^2 := by rw [trace_smul,smul_eq_mul,pow_two]
  have hx : (M.trace • M).det = 0 := by simp [hd]
  have hz := h.flat hk hw hδ hb hb' (hc.symm ▸ sq_nonneg M.trace)
    (singular_catalogues hb' (by rw [hc]; exact pow_ne_zero _ hn) hx
      ((invisible S).smul_mem _ hv))
  exact (smul_eq_zero.mp hz).resolve_left hn

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Readout Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ r : Allowance}
    {β : FieldVec 2 → ℝ}

theorem SourceMaps.cubic (h : SourceMaps m β w δ κ S T) (hk : 0 < κ)
    (hw : Valid w) (hδ : Valid δ) (hp' : Reposition S β w δ r) (hr : Valid r) :
    Gauge.Fine m r 3 T := by
  by_contra hn
  obtain ⟨ε,hp,hb⟩ := failing hn
  obtain ⟨f,x,hf,hx,hg,ht⟩ := pulse (P := fun t => |t / 3| < ε) hb
    ((continuous_id.div_const (3:ℝ)).abs.continuousAt.eventually
      (gt_mem_nhds (by simpa using hp)))
  let E (t : ℝ) := f t • (1 : Mat 2)
  have he : RegularTide ∞ E := by
    refine ⟨hf.smul contDiff_const,fun t => ?_⟩
    simp [E,Matrix.IsSymm]
  have hd : RegularTide ∞ 0 := ⟨contDiff_const,fun _ => Matrix.isSymm_zero⟩
  have hi (t : ℝ) : 0 ≤ (E t).trace := by
    simp [E,trace_smul,trace_one,(hg t).1]
  obtain ⟨A,hA⟩ := hd.energy (fun _ => by simp) hk
  obtain ⟨B,hB⟩ := he.energy hi hk
  obtain ⟨L,hL⟩ := radial_univ
  have hu' : Paired m r 0 E S T := by
    intro a ha
    rcases ht a ha with hh|hbad
    · exact fit_equal (D := 0) (E := E)
        (hh.mono fun t ht' => by simp [E,ht']) hr m S
    have hv (t : ℝ) : freePart (E t) = 0 := by simp [E]
    have hu (t : ℝ) : freePart ((0:Tide) t) = 0 := by simp
    apply fit_rough hbad
    · exact scalar_rate hd he hu hv hL (by simpa [E,hL.1,neg_div] using (hg a).2) S
    exact scalar_rate he hd hv hu hL (by simpa [E,hL.1] using (hg a).2) S
  obtain ⟨U,L,hh⟩ := (h.timed hw hδ hp' hA hB hu').linear hd.1 hd.2 he.1 he.2
  exact smul_ne_zero hx.ne' (one_ne_zero : (1:Mat 2) ≠ 0) (by simpa [E] using hh x)

theorem SourceMaps.seventh (h : SourceMaps m β w δ κ S T) (hk : 0 < κ)
    (hw : Valid w) (hδ : Valid δ) (hrp : Reposition S β w δ r) (hr : Valid r)
    (hs' : Seventh.Resolving S) (hn : ¬ QuadraticSites S) : Gauge.Fine m r 7 T := by
  by_contra ht
  obtain ⟨ε,hp,hb⟩ := failing ht
  obtain ⟨M,L,hs,hi,hx,htr,hl⟩ := invisible_axis hs' hn
  have hc : Continuous (skew M) := by
    rw [show skew M = fun t => -(4/945:ℝ)*t^3*M.trace*M.det from funext (skew_value M)]
    fun_prop
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), |skew M t| < ε :=
    hc.abs.continuousAt.eventually (gt_mem_nhds (by simpa [skew_value] using hp))
  have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), |t*M.trace| < 1 :=
    (continuous_id.mul (continuous_const (y := M.trace))).abs.continuousAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨f,x,hf,hp',hg,hxt⟩ := pulse hb (h₁.and h₂)
  have he₁ (t : ℝ) : 0 ≤ (perturb M f t).trace := by
    rw [perturb,offset_trace]
    linarith [(abs_lt.mp (hg t).2.2).1]
  have he₂ (t : ℝ) : 0 ≤ (perturb M (-f) t).trace := by
    rw [perturb,offset_trace,Pi.neg_apply]
    linarith [(abs_lt.mp (hg t).2.2).2]
  obtain ⟨A,hA⟩ := (perturb_reg hs hf).energy he₁ hk
  obtain ⟨B,hB⟩ := (perturb_reg (f := -f) hs hf.neg).energy he₂ hk
  have hv : Paired m r (perturb M f) (perturb M (-f)) S T := by
    intro a ha
    rcases hxt a ha with hh|hbad
    · exact fit_equal (D := perturb M f) (E := perturb M (-f))
        (hh.mono fun t ht' => by simp [perturb,ht']) hr m S
    apply fit_rough hbad
    · exact perturb_rate hs hi hx hl hf a (hg a).2.1
    have hu : |skew M ((-f) a)| < ε := by
      rw [Pi.neg_apply,show skew M (-f a) = -(skew M (f a)) by
        rw [skew_value,skew_value]; ring,abs_neg]
      exact (hg a).2.1
    simpa only [neg_neg] using perturb_rate (f := -f) hs hi hx hl hf.neg a hu
  exact localized_distinct hs hx htr hf (fun t => (hg t).1) (fun t => (hg t).2.2)
    ⟨x,hp'⟩ (h.timed hw hδ hrp hA hB hv)

theorem source_maps_iff (hk : 0 < κ) (hw : Valid w) (hδ : Valid δ)
    (hb : Weights S β) (m : Mode) (T : Set ℝ) :
    SourceMaps m β w δ κ S T ↔ EnergyCriterion m (effective w δ) S T := by
  constructor
  · intro h
    have hh := h.resolving hk hw hδ hb
    obtain ⟨r,hr,hp,hi⟩ := reduced (m := m) (T := T) hw δ hb hh.2.1
    by_cases hq : QuadraticSites S
    · exact Or.inl ⟨hq,hi 3 (h.cubic hk hw hδ hp hr)⟩
    exact Or.inr ⟨hh,hi 7 (h.seventh hk hw hδ hp hr hh hq)⟩
  intro hi D E A B hd he h
  have hh := ((energy_classification hk hw hδ hb m T).1.mpr hi D E A B hd he h).1
  rw [hh]
  exact (Isometric.refl E).onto

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Readout Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ r : Allowance}
    {β : FieldVec 2 → ℝ}

theorem compact_pulse {P : ℝ → Prop} (h : ¬ Dense {a ∈ T | Rate m w n ε a})
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ (f : ℝ → ℝ) (x : ℝ), ContDiff ℝ ∞ f ∧ 0 < f x ∧ f (x+2) = 0 ∧
      (∀ a, 0 ≤ f a ∧ P (f a)) ∧
      ∀ a ∈ T, (∀ᶠ t in 𝓝 a, f t = 0) ∨ ¬ Rate m w n ε a := by
  obtain ⟨c,hc,hu⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨f,x,hf,hx,hg,ht⟩ := pulse (P := fun t => t < c) h (gt_mem_nhds hc)
  let g : ContDiffBump x := ⟨1,2,by norm_num,by norm_num⟩
  have hx' : g x = 1 := g.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_self]; exact g.rIn_pos.le)
  have hy : g (x+2) = 0 := by
    apply g.zero_of_le_dist
    change (2:ℝ) ≤ dist (x+2) x
    rw [Real.dist_eq]
    norm_num
  refine ⟨fun t => f t * g t,x,hf.mul g.contDiff,by simpa [hx'] using hx,
    by simp [hy],?_,?_⟩
  · intro a
    have hh := mul_nonneg (hg a).1 (show 0 ≤ g a from g.nonneg)
    refine ⟨hh,hu (Metric.mem_ball.mpr ?_)⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hh]
    exact (mul_le_of_le_one_right (hg a).1 g.le_one).trans_lt (hg a).2
  intro a ha
  exact (ht a ha).imp_left fun hu' => hu'.mono fun _ hz => by simp [hz]

theorem no_constant_map {f : ℝ → ℝ} {x y : ℝ} (hn : M ≠ 0)
    (hd : VacuumProfile (fun _ => (1:ℝ) • M))
    (he : VacuumProfile (fun t => (1+f t) • M)) (hx : 0 < f x) (hy : f y = 0) :
    ¬ MapsOnto (fun _ => (1:ℝ) • M) (fun t => (1+f t) • M) := by
  intro h
  obtain ⟨U,L,hh⟩ := h.linear hd.1 hd.2.1 he.1 he.2.1
  have hi := (hh y).trans (hh x).symm
  change (1+f y) • M = (1+f x) • M at hi
  rw [hy,add_zero,add_smul] at hi
  exact smul_ne_zero hx.ne' hn (left_eq_add.mp hi)

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Readout Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ r : Allowance}
    {β : FieldVec 2 → ℝ}

theorem VacuumMaps.linear_precision (h : VacuumMaps m β w δ S T)
    (hw : Valid w) (hδ : Valid δ) (hb : Weights S β)
    {r : Allowance} (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    (hx : r = 0 ∨ (r = w ∧ Cocircular S ∧ ∃ L, Shadow S M L)) :
    Gauge.Fine m (r+δ) 1 T := by
  by_contra ht
  obtain ⟨ε,hp,hv⟩ := failing ht
  obtain ⟨K,hK,hi⟩ := hb
  have hb : Weights S β := ⟨K,hK,hi⟩
  have hu : ContinuousAt (fun t : ℝ => |1/(1+t)-1|) 0 := by
    fun_prop (disch := norm_num)
  have he : Continuous (fun t : ℝ => |(1+t)/1-1|) := by fun_prop
  have hc : Continuous (fun t : ℝ => amplitude ((-(1/3):ℝ) • (-t • M))*K) := by
    exact (amplitude_continuous.comp
      ((continuous_const (y := (-(1/3):ℝ))).smul (continuous_id'.neg.smul continuous_const))).mul
        continuous_const
  have hh := (hu.eventually (gt_mem_nhds (by simpa using hp : |1/(1+(0:ℝ))-1| < ε/2))).and
    ((he.continuousAt.eventually (gt_mem_nhds (by simpa using hp : |(1+(0:ℝ))/1-1| < ε/2))).and
      (hc.continuousAt.eventually (gt_mem_nhds
        (by simpa [amplitude] using hp))))
  obtain ⟨f,x,hf,hx',hy',hg,hh'⟩ := compact_pulse hv hh
  let j (t : ℝ) := 1 + f t
  let i (_ : ℝ) := (1:ℝ)
  have hj : ContDiff ℝ ∞ j := contDiff_const.add hf
  have hi' : ContDiff ℝ ∞ i := contDiff_const
  have hm (a : ℝ) : 0 < j a := add_pos_of_pos_of_nonneg one_pos (hg a).1
  have hd := vacuum_polarized hs hz hi'
  have hy := vacuum_polarized hs hz hj
  have hv := h.harmonic hw hδ hb
  have hs' : Same m β w δ (fun t => i t • M) (fun t => j t • M) S T := by
    intro a ha
    rcases hh' a ha with h₀|h₁
    · obtain ⟨G,hG⟩ := rich hd.1.continuous hd.2.1 a
      obtain ⟨H,hH⟩ := rich hy.1.continuous hy.2.1 a
      refine Reposition.fits (r := w) (Or.inl ⟨rfl,hb⟩) hw hδ hG hH (fit_equal ?_ hw m S)
      filter_upwards [h₀] with t ht'
      simp [i,j,ht']
    obtain ⟨G,hG⟩ := signal_curve hd.1.continuous hd.2.1 a
    obtain ⟨H,hH⟩ := signal_curve hy.1.continuous hy.2.1 a
    have hu := (hg a).2
    refine rough h₁ hb hw hδ hp (synchronous hG hH hK hi ?_) ?_
    · rw [← sub_smul,show i a-j a = -f a by simp [i,j]]
      exact hu.2.2
    rcases hx with h₀|⟨h₀,hc,L,hL⟩
    · exact Or.inl h₀
    exact Or.inr ⟨h₀,circular_model hv hc hL hi' hj one_pos (hm a) hu.1,
      circular_model hv hc hL hj hi' (hm a) one_pos hu.2.1⟩
  exact no_constant_map (f := f) hn hd hy hx' hy' (h _ _ hd hy hs')

theorem VacuumMaps.obstruction (h : VacuumMaps m β w δ S T)
    (hw : Valid w) (hδ : Valid δ) {v₁ : Allowance} (hu₁ : Valid v₁) (hrp : Reposition S β w δ v₁)
    (hM : Shadow S M L)
    (n : ℕ) (coef : ℝ → ℝ → ℝ)
    (hs : ∀ ε > 0, ∀ᶠ t in 𝓝 (0:ℝ), |coef 1 (1+t)| < ε ∧ |coef (1+t) 1| < ε)
    (hd : ∀ (f r : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ r → ∀ a, 0 < f a → 0 < r a →
      ∀ F, Matched (fun t => f t • M) (fun t => r t • M) S a F →
        Tendsto (lag n a) F (𝓝 (coef (f a) (r a)))) :
    Gauge.Fine m v₁ n T := by
  by_contra ht
  obtain ⟨ε,hp,hb⟩ := failing ht
  obtain ⟨f,x,hf,hx,hy,hg,hxt⟩ := compact_pulse hb (hs ε hp)
  let r (t : ℝ) := 1 + f t
  let u : ℝ → ℝ := fun _ => 1
  have hu : ContDiff ℝ ∞ u := contDiff_const
  have hr : ContDiff ℝ ∞ r := contDiff_const.add hf
  have hm (a : ℝ) : 0 < r a := add_pos_of_pos_of_nonneg one_pos (hg a).1
  have hi : Paired m v₁ (fun t => u t • M) (fun t => r t • M) S T := by
    intro a ha
    rcases hxt a ha with hh|hv
    · apply fit_equal _ hu₁ m S
      filter_upwards [hh] with t ht'
      simp [u,r,ht']
    apply fit_rough hv
    · exact whole_from_drift (n := n) (hM.covers hu.continuous hr.continuous one_pos (hm a))
        (hd u r hu hr a one_pos (hm a)) (hg a).2.1
    exact whole_from_drift (n := n) (hM.covers hr.continuous hu.continuous (hm a) one_pos)
      (hd r u hr hu a (hm a) one_pos) (hg a).2.2
  have hd' := vacuum_polarized hM.1 hM.2.1 hu
  have he' := vacuum_polarized hM.1 hM.2.1 hr
  exact no_constant_map (f := f) hM.2.2.1 hd' he' hx hy (h.timed hw hδ hrp hd' he' hi)

theorem VacuumMaps.noncircular (h : VacuumMaps m β w δ S T)
    (hw : Valid w) (hδ : Valid δ) {v₁ : Allowance} (hr : Valid v₁) (hrp : Reposition S β w δ v₁)
    (hn : ¬ QuadraticSites S) (hc : ¬ Cocircular S) : Gauge.Fine m v₁ 3 T := by
  obtain ⟨M,L,hM⟩ := quadratic_shadow hn
  obtain ⟨U,hU⟩ := radial_exists (fun hv => hc ((cocircular_iff _).mpr hv))
  apply h.obstruction hw hδ hr hrp hM 3 (fun x y => ((x-y)*U M)/3)
  · intro ε hp
    have hu : Continuous (fun t : ℝ => |((1-(1+t))*U M)/3|) := by fun_prop
    have hv : Continuous (fun t : ℝ => |(((1+t)-1)*U M)/3|) := by fun_prop
    exact (hu.continuousAt.eventually (gt_mem_nhds (by simpa using hp))).and
      (hv.continuousAt.eventually (gt_mem_nhds (by simpa using hp)))
  intro f r hf hr a _ _ F hF
  obtain ⟨G,hG⟩ := signal_curve (hf.continuous.smul continuous_const) (polarized_symm hM.1 f) a
  obtain ⟨H,hH⟩ := signal_curve (hr.continuous.smul continuous_const) (polarized_symm hM.1 r) a
  have hh := hF.drift hG hH hU
  simp only [← sub_smul,map_smul,smul_eq_mul] at hh
  exact hh


theorem vacuum_maps_iff (hw : Valid w) (hδ : Valid δ) (hb : Weights S β)
    (m : Mode) (T : Set ℝ) :
    VacuumMaps m β w δ S T ↔ Readout.VacuumCriterion m w δ S T := by
  constructor
  case mpr =>
    intro hi D E hd he h
    rw [vacuum_sufficient hw hδ hi D E hd he h]
    exact (Isometric.refl E).onto
  intro h
  have hh := h.harmonic hw hδ hb
  by_cases hq : QuadraticSites S
  · have hs : (!![1,0;0,-1] : Mat 2).IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hz : (!![1,0;0,-1] : Mat 2).trace = 0 := by simp [trace_fin_two]
    have hn : (!![1,0;0,-1] : Mat 2) ≠ 0 := by
      intro hx
      have hv := congrArg (fun M : Mat 2 => M 0 0) hx
      simp at hv
    have hf := h.linear_precision (r := 0) hw hδ hb hs hz hn (Or.inl rfl)
    rw [zero_add] at hf
    exact Or.inl ⟨hq,hf⟩
  by_cases hc : Cocircular S
  · obtain ⟨M,L,hM⟩ := quadratic_shadow hq
    exact Or.inr (Or.inr ⟨hc,hh.minimum,h.linear_precision hw hδ hb hM.1 hM.2.1
      hM.2.2.1 (Or.inr ⟨rfl,hc,L,hM⟩)⟩)
  obtain ⟨r,hr,hp,hi⟩ := reduced (m := m) (T := T) hw δ hb hc
  exact Or.inr (Or.inl ⟨hh,hi 3 (h.noncircular hw hδ hr hp hq hc)⟩)

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Readout Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ r : Allowance}
    {β : FieldVec 2 → ℝ}

theorem same_self (hw : Valid w) (hδ : Valid δ) (hb : Weights S β)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (m : Mode) (T : Set ℝ) :
    Same m β w δ D D S T :=
  Reposition.same (r := w) (Or.inl ⟨rfl,hb⟩) hw hδ hd hs hd hs
    (fun _ _ => fit_equal (Eventually.of_forall fun _ => rfl) hw m S)

def VacuumGeometry (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E → Same m β w δ D E S T → Isometric D E

def SourceGeometry (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance) (κ : ℝ)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Same m β w δ D E S T → Isometric D E

/-- One-sided surjective metric recovery, isometry-class recovery and
pointwise recovery in the original coordinates all have the same tests.
This does not require the isometries to respect any observed station. -/
theorem geometry_classification (m : Mode) (hw : Valid w) (hδ : Valid δ)
    (hk : 0 < κ) (hb : Weights S β) (T : Set ℝ) :
    (VacuumGeometry m β w δ S T ↔ Readout.VacuumCriterion m w δ S T) ∧
    (SourceGeometry m β w δ κ S T ↔ EnergyCriterion m (effective w δ) S T) ∧
    (VacuumMaps m β w δ S T ↔ DeterminesVacuum m β w δ S T) ∧
    (SourceMaps m β w δ κ S T ↔ DeterminesSource m β w δ κ S T) ∧
    (SourceMaps m β w δ κ S T ↔ Readout.Determines m β w δ S T) := by
  obtain ⟨h₁,h₂,h₃⟩ := readout_classification m hw hδ hk hb T
  have h₄ := vacuum_maps_iff hw hδ hb m T
  have h₅ := source_maps_iff hk hw hδ hb m T
  refine ⟨⟨fun h => h₄.mp (fun _ _ hd he hh => (h _ _ hd he hh).onto),?_⟩,
    ⟨fun h => h₅.mp (fun _ _ _ _ hd he hh => (h _ _ _ _ hd he hh).onto),?_⟩,
    h₄.trans h₁.symm,h₅.trans h₂.symm,h₅.trans h₃.symm⟩
  · intro h D E hd he hh
    rw [h₁.mpr h D E hd he hh]
    exact .refl E
  intro h D E A B hd he hh
  rw [(h₂.mpr h D E A B hd he hh).1]
  exact .refl E

theorem finite_geometry (m : Mode) (hw : Valid w) (hδ : Valid δ)
    (hk : 0 < κ) (hf : S.Finite) (T : Set ℝ) :
    (VacuumGeometry m (fun _ => 1) w δ S T ↔ Readout.VacuumCriterion m w δ S T) ∧
    (SourceGeometry m (fun _ => 1) w δ κ S T ↔ EnergyCriterion m (effective w δ) S T) := by
  have h := geometry_classification m hw hδ hk (finite_weights hf) T
  exact ⟨h.1,h.2.1⟩

theorem vacuum_obstruction (hw : Valid w) (hδ : Valid δ) (hb : Weights S β)
    (hn : ¬ Readout.VacuumCriterion m w δ S T) :
    ∃ D E : Tide, VacuumProfile D ∧ VacuumProfile E ∧
      Same m β w δ D E S T ∧ ¬ MapsOnto D E := by
  have h := mt (vacuum_maps_iff hw hδ hb m T).mp hn
  unfold VacuumMaps at h
  push Not at h
  exact h

theorem source_obstruction (hw : Valid w) (hδ : Valid δ) (hk : 0 < κ) (hb : Weights S β)
    (hn : ¬ EnergyCriterion m (effective w δ) S T) :
    ∃ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A ∧ EnergySolution κ E B ∧
      Same m β w δ D E S T ∧ ¬ MapsOnto D E := by
  have h := mt (source_maps_iff hk hw hδ hb m T).mp hn
  unfold SourceMaps at h
  push Not at h
  exact h

theorem separate_imperfections (hk : 0 < κ) (ht : Dense T) :
    oblique.encard = 5 ∧
    DeterminesSource .full (fun _ => 1) swing 0 κ oblique T ∧
    DeterminesSource .full (fun _ => 1) 0 slip κ oblique T ∧
    DeterminesSource .full (fun _ => 1) swing slip κ Set.univ T ∧
    ∀ S : Set (FieldVec 2), S.Finite →
      ∃ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A ∧ EnergySolution κ E B ∧
        Same .full (fun _ => 1) swing slip D E S T ∧ ¬ MapsOnto D E := by
  have h := separated_errors hk ht
  refine ⟨oblique_count,h.1,h.2.1,unbounded_joint hk ht,?_⟩
  intro S hs
  exact source_obstruction swing_valid slip_valid hk (finite_weights hs)
    (mt (finite_readout .full swing_valid slip_valid hk hs T).2.1.mpr (h.2.2 S hs))

end Gravity.Plane.Invariant
end

/-!
Physical interpretation of a noisy record. Only sufficiently small
positive reception windows are covered by the real threshold formula.
-/
noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Readout Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ r : Allowance}
    {β : FieldVec 2 → ℝ}

def Table (D : Tide) (a b : ℝ) (p : Receiver 2) (f : FieldVec 2 → ℝ) : Prop :=
  ∀ z r, Reach (g D) (co a r z) (co b p.2 p.1) ↔ r ≤ f z

def Report (β : FieldVec 2 → ℝ) (d : ℝ) (D : Tide) (S : Set (FieldVec 2))
    (a b : ℝ) (p : Receiver 2) (y : FieldVec 2 → ℝ) : Prop :=
  ∃ f, Table D a b p f ∧ ∀ z ∈ S, |y z - f z| ≤ d * β z / 2

theorem table_exists (hg : Signal D a b A) (p : Receiver 2) : ∃ f, Table D a b p f := by
  obtain ⟨P,hP⟩ := hg.2.2
  exact ⟨fun z => (P p).2 + z ⬝ᵥ (P p).1 - (z ⬝ᵥ (A *ᵥ z)) / 2,hP p⟩

theorem aligned_iff_gap {p q : Receiver 2} {f g : FieldVec 2 → ℝ}
    (hf : Table D a b p f) (hg : Table E a c q g) :
    Readout.Aligned β d D E S a b c p q ↔ ∀ z ∈ S, |f z-g z| ≤ d*β z := by
  unfold Readout.Aligned
  simp_rw [hf _ _,hg _ _]
  constructor
  · intro h z hz
    exact abs_le.mpr ⟨by linarith [((h z hz (g z)).2 le_rfl)],
      by linarith [((h z hz (f z)).1 le_rfl)]⟩
  intro h z hz r
  obtain ⟨hx,hy⟩ := abs_le.mp (h z hz)
  constructor <;> intro <;> linarith

theorem aligned_iff_report (hg : Signal D a b A) (hh : Signal E a c B)
    (p q : Receiver 2) :
    Readout.Aligned β d D E S a b c p q ↔
      ∃ y, Report β d D S a b p y ∧ Report β d E S a c q y := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := table_exists hg p
    obtain ⟨g,hg⟩ := table_exists hh q
    have hu := (aligned_iff_gap hf hg).mp h
    refine ⟨fun z => (f z+g z)/2,⟨f,hf,?_⟩,g,hg,?_⟩ <;> intro z hz <;>
      obtain ⟨hx,hy⟩ := abs_le.mp (hu z hz) <;> apply abs_le.mpr <;> constructor <;> linarith
  rintro ⟨y,⟨f,hf,hf'⟩,g,hg,hg'⟩
  apply (aligned_iff_gap hf hg).mpr
  intro z hz
  obtain ⟨hx,hy⟩ := abs_le.mp (hf' z hz)
  obtain ⟨hu,hv⟩ := abs_le.mp (hg' z hz)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem measurement (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (a : ℝ) :
    ∀ᶠ bc in (𝓝[>] a ×ˢ 𝓝[>] a), ∀ (β : FieldVec 2 → ℝ) (d : ℝ)
      (S : Set (FieldVec 2)),
      (∀ p q, Readout.Aligned β d D E S a bc.1 bc.2 p q ↔
        ∃ y, Report β d D S a bc.1 p y ∧ Report β d E S a bc.2 q y) ∧
      (Shared β d D E S a bc.1 bc.2 ↔ Directory β d D E S a bc.1 bc.2) := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  filter_upwards [tendsto_fst.eventually hG.2.2,tendsto_snd.eventually hH.2.2] with bc hg hh
  intro β d S
  exact ⟨aligned_iff_report hg hh,
    ⟨fun h => (h.residual hg hh).directory hg hh,Directory.shared⟩⟩

end Gravity.Plane.Invariant
end

/-!
For real power laws the two quantifier orders agree. Critical
exponents are strict even for arbitrarily small positive constants.
-/
noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Readout Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ r : Allowance}
    {β : FieldVec 2 → ℝ}
variable {p q C B₀ : ℝ}

def power (C p : ℝ) : Allowance := fun _ h => if 0 < h then C*h^p else 0

theorem power_valid (hc : 0 < C) (p : ℝ) : Valid (power C p) := by
  intro a t hp
  rw [power,ite_eq_left hp]
  exact mul_nonneg hc.le (Real.rpow_nonneg hp.le p)

theorem power_upper (hp : (n:ℝ) < p) (hε : 0 < ε) (a C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), power C p a h < ε*h^n := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := (hh.rpow_const_nhds_zero (sub_pos.mpr hp)).const_mul C
  filter_upwards [self_mem_nhdsWithin,hu.eventually (gt_mem_nhds (by simpa using hε :
    C * 0 < ε))] with h ht hv
  change 0 < h at ht
  change C * h^(p-n) < ε at hv
  rw [power,ite_eq_left ht]
  rw [Real.rpow_sub ht,Real.rpow_natCast,← mul_div_assoc] at hv
  exact (div_lt_iff₀ (pow_pos ht _)).mp hv

theorem exponent_lt (hc : 0 < C) (hf : Gauge.Fine m r n T)
    (hu : ∀ a h, 0 < h → power C p a h ≤ r a h) : (n:ℝ) < p := by
  by_contra! hp
  obtain ⟨a,_,hv⟩ := (hf C hc).nonempty
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), ¬ r a h < C*h^n := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with h ht he
    change 0 < h at ht
    apply not_lt.mpr
    refine le_trans ?_ (hu a h ht)
    rw [power,ite_eq_left ht,← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht he.le hp) hc.le
  cases m with
  | weak => exact (show ∀ᶠ h in 𝓝[>] (0:ℝ), r a h < C*h^n from hv).frequently hh
  | full => exact hv hh

theorem power_iff (m : Mode) (T : Set ℝ) (hc : 0 < C) (p : ℝ) (n : ℕ) :
    Gauge.Fine m (power C p) n T ↔ Dense T ∧ (n:ℝ) < p := by
  refine ⟨fun h => ⟨h.dense,exponent_lt hc h (fun _ _ _ => le_rfl)⟩,?_⟩
  rintro ⟨ht,hp⟩ ε hε
  apply ht.mono
  intro a ha
  refine ⟨ha,?_⟩
  cases m with
  | weak => exact power_upper hp hε a C
  | full => exact (power_upper hp hε a C).frequently

theorem two_powers (m : Mode) (T : Set ℝ) (hc : 0 < C) (hb : 0 < B₀) (p q : ℝ) (n : ℕ) :
    Gauge.Fine m (power C p + power B₀ q) n T ↔ Dense T ∧ (n:ℝ) < p ∧ (n:ℝ) < q := by
  refine ⟨fun h => ⟨h.dense,exponent_lt hc h (fun a t ht =>
    le_add_of_nonneg_right (power_valid hb q a t ht)),
    exponent_lt hb h (fun a t ht => le_add_of_nonneg_left (power_valid hc p a t ht))⟩,?_⟩
  rintro ⟨ht,hp,hq⟩ ε hε
  apply ht.mono
  intro a ha
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), (power C p + power B₀ q) a t < ε * t^n := by
    filter_upwards [power_upper hp (half_pos hε) a C,power_upper hq (half_pos hε) a B₀]
      with t hx hy
    simp only [Pi.add_apply]
    linarith
  refine ⟨ha,?_⟩
  cases m with
  | weak => exact hh
  | full => exact hh.frequently

theorem effective_powers (C B₀ p q : ℝ) :
    effective (power C p) (power B₀ q) = power C p + power B₀ (q+2) := by
  funext a t
  simp only [effective,power,Pi.add_apply]
  by_cases ht : 0 < t
  · rw [ite_eq_left ht,ite_eq_left ht,ite_eq_left ht,Real.rpow_add ht,Real.rpow_two]
    ring
  simp [ht]

theorem power_classification (m : Mode) (hk : 0 < κ) (hf : S.Finite)
    (hc : 0 < C) (hb : 0 < B₀) (p q : ℝ) (T : Set ℝ) :
    (VacuumGeometry m (fun _ => 1) (power C p) (power B₀ q) S T ↔
      Dense T ∧ 1 < q ∧ (QuadraticSites S ∨ (HarmonicSites S ∧ 3 < p) ∨
        (Cocircular S ∧ 5 ≤ S.encard ∧ 1 < p))) ∧
    (SourceGeometry m (fun _ => 1) (power C p) (power B₀ q) κ S T ↔
      Dense T ∧ ((QuadraticSites S ∧ 3 < p ∧ 1 < q) ∨ (Seventh.Resolving S ∧ 7 < p ∧ 5 < q))) := by
  have h := finite_geometry m (power_valid hc p) (power_valid hb q) hk hf T
  rw [h.1,h.2,Readout.VacuumCriterion,EnergyCriterion,effective_powers,
    power_iff m T hb,two_powers m T hc hb,two_powers m T hc hb,two_powers m T hc hb]
  norm_num
  rw [show (3:ℝ) < q+2 ↔ 1 < q by constructor <;> intro <;> linarith,
      show (7:ℝ) < q+2 ↔ 5 < q by constructor <;> intro <;> linarith]
  tauto

end Gravity.Plane.Invariant
end
