import Gpt.GravityLaunchSeventh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Arbitrary timing allowances depending on launch phase and duration.
No continuity, measurability or monotonicity of the allowance is used.
The weak comparison shares a pair of receiver cuts for arbitrarily
short windows. The full comparison matches the entire receiver
directory, in both directions, for every sufficiently short window.
-/
noncomputable section
namespace Gravity.Plane.Gauge
open Matrix Gravity.Parallel Axis Timing Seventh Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

abbrev Allowance := ℝ → ℝ → ℝ

inductive Mode
  | weak
  | full

def Valid (w : Allowance) : Prop := ∀ a h, 0 < h → 0 ≤ w a h

def Rate (m : Mode) (w : Allowance) (n : ℕ) (ε a : ℝ) : Prop :=
  match m with
  | .weak => ∀ᶠ h in 𝓝[>] (0:ℝ), w a h < ε*h^n
  | .full => ∃ᶠ h in 𝓝[>] (0:ℝ), w a h < ε*h^n

def Fine (m : Mode) (w : Allowance) (n : ℕ) (T : Set ℝ) : Prop :=
  ∀ ε > 0, Dense {a ∈ T | Rate m w n ε a}

def Loose (w : Allowance) (D E : Tide) (S : Set (FieldVec 2)) (a : ℝ) : Prop :=
  ∃ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a),
    SharedReading D E S a p.1 p.2 ∧ |p.2-p.1| ≤ w a (p.1-a)

def Whole (w : Allowance) (D E : Tide) (S : Set (FieldVec 2)) (a : ℝ) : Prop :=
  ∀ U ∈ 𝓝[>] a, ∀ᶠ b in 𝓝[>] a, ∃ c ∈ U, Catalogue D E S a b c ∧ |c-b| ≤ w a (b-a)

def Fits (m : Mode) (w : Allowance) (D E : Tide) (S : Set (FieldVec 2)) (a : ℝ) : Prop :=
  match m with
  | .weak => Loose w D E S a
  | .full => Whole w D E S a ∧ Whole w E D S a

def Paired (m : Mode) (w : Allowance) (D E : Tide) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ a ∈ T, Fits m w D E S a

def lag (n : ℕ) (a : ℝ) (p : ℝ × ℝ) : ℝ := (p.2-p.1)/(p.1-a)^n

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w : Allowance}

theorem Fine.dense (h : Fine m w n T) : Dense T := by
  apply (h 1 one_pos).mono
  exact fun _ hv => hv.1

theorem Fine.lower (h : Fine m w n T) (hk : k ≤ n) : Fine m w k T := by
  intro ε hp
  apply (h ε hp).mono
  rintro a ⟨ha,hv⟩
  refine ⟨ha,?_⟩
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), w a t < ε*t^n → w a t < ε*t^k := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with t ht hu
    exact fun hx => hx.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (le_of_lt ht) (le_of_lt hu) hk) hp.le)
  cases m with
  | weak => exact Eventually.mp hv hh
  | full => exact (show ∃ᶠ t in 𝓝[>] (0:ℝ), w a t < ε*t^n from hv).mp hh

theorem duration (a : ℝ) : Tendsto (fun b => b-a) (𝓝[>] a) (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨time_right a,Eventually.mono self_mem_nhdsWithin
    fun b hb => (sub_pos.mpr (show a < b from hb))⟩

theorem translated (a : ℝ) : Tendsto (fun t => a+t) (𝓝[>] (0:ℝ)) (𝓝[>] a) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.mono self_mem_nhdsWithin fun t ht =>
    (show a < a+t by linarith [show 0 < t from ht])⟩
  have hu : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using hu.const_add a

theorem duration_often {P : ℝ → Prop} (hp : ∃ᶠ t in 𝓝[>] (0:ℝ), P t) (a : ℝ) :
    ∃ᶠ b in 𝓝[>] a, P (b-a) := by
  intro hh
  exact hp (by simpa using (translated a).eventually hh)

theorem Fits.asynchronous (h : Fits m w D E S a) : Asynchronous D E S a := by
  cases m with
  | weak => exact (show Loose w D E S a from h).mono fun _ hv => hv.1
  | full =>
    intro hh
    obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp hh
    obtain ⟨b,hb,c,hc,hc',_⟩ := (hp.and (h.1 {c | q c} hq)).exists
    exact hl hb hc hc'.shared

theorem Fits.select (h : Fits m w D E S a) (hr : Rate m w n ε a) :
    ∃ F, Matched D E S a F ∧ ∀ᶠ p in F, |lag n a p| < ε := by
  let Q : Set (ℝ × ℝ) := {p | SharedReading D E S a p.1 p.2 ∧ |lag n a p| < ε}
  let J := (𝓝[>] a ×ˢ 𝓝[>] a) ⊓ 𝓟 Q
  have hm (b c : ℝ) (hb : a < b) (hs : SharedReading D E S a b c)
      (hx : |c-b| ≤ w a (b-a)) (hg : w a (b-a) < ε*(b-a)^n) : (b,c) ∈ Q := by
    refine ⟨hs,?_⟩
    change |(c-b)/(b-a)^n| < ε
    rw [abs_div,abs_of_pos (pow_pos (sub_pos.mpr hb) n),
      div_lt_iff₀ (pow_pos (sub_pos.mpr hb) n)]
    exact hx.trans_lt hg
  have hn : ∃ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), p ∈ Q := by
    intro hh
    obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp hh
    cases m with
    | weak =>
      apply h
      filter_upwards [tendsto_fst.eventually hp,tendsto_snd.eventually hq,
        tendsto_fst.eventually self_mem_nhdsWithin,
        tendsto_fst.eventually ((duration a).eventually hr)] with z hu hv ht hw
      exact fun he => hl hu hv (hm _ _ ht he.1 he.2 hw)
    | full =>
      have hi := duration_often (P := fun t => w a t < ε*t^n) hr a
      obtain ⟨b,hb,hb',hs,hc⟩ := (hi.and_eventually (hp.and
        (Eventually.and self_mem_nhdsWithin (h.1 {c | q c} hq)))).exists
      obtain ⟨c,hc',hv,ht⟩ := hc
      exact hl hb' hc' (hm _ _ hs hv.shared ht hb)
  have he : ∀ᶠ p in J, p ∈ Q :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')
  exact ⟨J,⟨frequently_iff_neBot.mp hn,tendsto_fst.mono_left inf_le_left,
    tendsto_snd.mono_left inf_le_left,he.mono fun _ h' => h'.1⟩,he.mono fun _ h' => h'.2⟩

end Gravity.Plane.Gauge
end

noncomputable section
namespace Gravity.Plane.Gauge
open Matrix Gravity.Parallel Axis Timing Seventh Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w : Allowance}

theorem fit_sync (h : ∀ᶠ b in 𝓝[>] a, Catalogue D E S a b b)
    (hw : Valid w) (m : Mode) : Fits m w D E S a := by
  have hh : ∀ᶠ b in 𝓝[>] a, Catalogue D E S a b b ∧ |b-b| ≤ w a (b-a) := by
    filter_upwards [h,self_mem_nhdsWithin] with b hb ht
    exact ⟨hb,by rw [sub_self,abs_zero]; exact hw _ _ (sub_pos.mpr ht)⟩
  cases m with
  | weak =>
    intro he
    obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp he
    obtain ⟨b,hb,hp',hq'⟩ := (hh.and (hp.and hq)).exists
    exact hl hp' hq' ⟨hb.1.shared,hb.2⟩
  | full =>
    constructor
    · intro U hU
      filter_upwards [hh,hU] with b hb hu
      exact ⟨b,hu,hb⟩
    intro U hU
    filter_upwards [hh,hU] with b hb hu
    exact ⟨b,hu,hb.1.symm,hb.2⟩

theorem fit_equal (h : D =ᶠ[𝓝 a] E) (hw : Valid w) (m : Mode) (S : Set (FieldVec 2)) :
    Fits m w D E S a := by
  apply fit_sync _ hw m
  obtain ⟨l,r,ht,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩] with b hb
  have hf : EqOn D E (Icc a b) := fun t hv => hu (Icc_subset_Ioo ht.1 hb.2 hv)
  exact ⟨Equiv.refl _,fun p z _ t => reach_eq_on (p := co a t z) (q := co b p.2 p.1) hf⟩

theorem fit_rough (h : ¬ Rate m w n ε a)
    (hf : Whole (fun _ x => ε*x^n) D E S a)
    (hg : Whole (fun _ x => ε*x^n) E D S a) : Fits m w D E S a := by
  cases m with
  | weak =>
    intro he
    obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp he
    have hh : ∃ᶠ x in 𝓝[>] (0:ℝ), ¬ w a x < ε*x^n := not_eventually.mp h
    obtain ⟨b,hb,hp',c,hc,hv,ht⟩ := ((duration_often hh a).and_eventually
      (hp.and (hf {c | q c} hq))).exists
    exact hl hp' hc ⟨hv.shared,ht.trans (le_of_not_gt hb)⟩
  | full =>
    have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), ¬ w a x < ε*x^n := not_frequently.mp h
    have hr {X Y : Tide} (hc : Whole (fun _ x => ε*x^n) X Y S a) : Whole w X Y S a := by
      intro U hU
      filter_upwards [(duration a).eventually hh,hc U hU] with b hb hx
      obtain ⟨c,hu,hg',hp⟩ := hx
      exact ⟨c,hu,hg',hp.trans (le_of_not_gt hb)⟩
    exact ⟨hr hf,hr hg⟩

theorem whole_from_drift (h : CoversShort D E S a)
    (hd : ∀ F, Matched D E S a F → Tendsto (lag n a) F (𝓝 d)) (he : |d| < ε) :
    Whole (fun _ x => ε*x^n) D E S a := by
  let Q : Set (ℝ × ℝ) := {p | SharedReading D E S a p.1 p.2}
  let J := (𝓝[>] a ×ˢ 𝓝[>] a) ⊓ 𝓟 Q
  have hm : Matched D E S a J :=
    ⟨frequently_iff_neBot.mp h.asynchronous,tendsto_fst.mono_left inf_le_left,
      tendsto_snd.mono_left inf_le_left,
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')⟩
  have hv : ∀ᶠ p in J, |p.2-p.1| ≤ ε*(p.1-a)^n := by
    filter_upwards [hm.positive,(hd J hm).abs.eventually (gt_mem_nhds he)] with p hp hl
    change |(p.2-p.1)/(p.1-a)^n| < ε at hl
    rw [abs_div,abs_of_pos (pow_pos (sub_pos.mpr hp.1) n),
      div_lt_iff₀ (pow_pos (sub_pos.mpr hp.1) n)] at hl
    exact hl.le
  unfold J at hv
  obtain ⟨p,hp,q,hq,hr⟩ := eventually_prod_iff.mp (eventually_inf_principal.mp hv)
  intro U hU
  filter_upwards [hp,h (U ∩ {c | q c}) (inter_mem hU hq)] with b hb hc
  obtain ⟨c,⟨hn,hs⟩,hl⟩ := hc
  exact ⟨c,hn,hl,hr hb hs hl.shared⟩

theorem Fine.drift (h : Fine m w n T) (hh : Paired m w D E S T)
    {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ a ∈ T, f a ≠ 0 → ∀ F, Matched D E S a F → Tendsto (lag n a) F (𝓝 (f a))) :
    ∀ a, f a = 0 := by
  intro x
  have hz (ε : ℝ) (hp : 0 < ε) : |f x| ≤ ε := by
    apply (isClosed_le hc.abs continuous_const).closure_subset_iff.mpr _ (h ε hp x)
    rintro a ⟨ha,hr⟩
    change |f a| ≤ ε
    by_cases hn : f a = 0
    · simpa [hn] using hp.le
    obtain ⟨F,hF,hg⟩ := (hh a ha).select hr
    let : F.NeBot := hF.1
    exact le_of_tendsto (hd a ha hn F hF).abs (hg.mono fun _ hv => hv.le)
  by_contra hn
  have hu := abs_pos.mpr hn
  linarith [hz (|f x|/2) (by positivity)]

end Gravity.Plane.Gauge
end

/-!
The accuracy may be very uneven. There is no need to have a single
launch at which the entire accuracy budget is little-o of the critical
power. Density and continuity suffice at each of the successive powers.
-/
noncomputable section
namespace Gravity.Plane.Gauge
open Matrix Gravity.Parallel Axis Timing Seventh Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w : Allowance}

def ContinuousTest (m : Mode) (w : Allowance) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, Continuous D → (∀ t, (D t).IsSymm) →
    Continuous E → (∀ t, (E t).IsSymm) → Paired m w D E S T → D = E

def EnergyTest (m : Mode) (w : Allowance) (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Paired m w D E S T → D = E ∧ A = B

def VacuumTest (m : Mode) (w : Allowance) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E → Paired m w D E S T → D = E

theorem ContinuousTest.energy (h : ContinuousTest m w S T) (hk : 0 < κ) :
    EnergyTest m w κ S T := by
  intro D E A B hd he hh
  have hx := h D E hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hh
  refine ⟨hx,?_⟩
  rw [(hd.geometry hk).2.2.2.2.1,(he.geometry hk).2.2.2.2.1,hx]

theorem EnergyTest.sync (h : EnergyTest m w κ S T) (hw : Valid w) :
    Synchronized κ S T := by
  intro D E A B hd he hh
  exact h _ _ _ _ hd he fun a ha => fit_sync (hh a ha) hw m

theorem Paired.calibrate (h : Paired m w D E S T) (hf : Fine m w 3 T)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (hu : ∀ t, (E t).IsSymm)
    (hl : Radial S L) :
    ∀ a ∈ T, ∀ F, Matched D E S a F → bias 0 a F := by
  have hc : Continuous (fun t => L (D t-E t)/3) :=
    (L.continuous_of_finiteDimensional.comp (hd.sub he)).div_const _
  have hx := hf.drift h hc fun a _ _ F hF => by
    obtain ⟨G,hG⟩ := signal_curve hd hs a
    obtain ⟨H,hH⟩ := signal_curve he hu a
    exact hF.drift hG hH hl
  intro a _ F hF
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he hu a
  have hi := hF.drift hG hH hl
  rwa [hx a] at hi

theorem quadratic_test (hs : QuadraticSites S) (hf : Fine m w 3 T) :
    ContinuousTest m w S T := by
  intro D E hd ht he hu h
  obtain ⟨L,hl⟩ := radial_exists (S := S) (by
    rintro ⟨k,v,hv⟩
    exact one_ne_zero (hs _ _ _ Matrix.isSymm_one hv).1)
  apply quadratic_determines hs hf.dense _ _ hd ht he hu
  intro a ha
  obtain ⟨F,hF⟩ := matched_of_asynchronous (h a ha).asynchronous
  exact ⟨F,hF,h.calibrate hf hd ht he hu hl a ha F hF⟩

theorem projected_moment (h : Matched D E S a F) (hg : Rich D a G) (hh : Rich E a H)
    (hl : Radial S L) (hs : Near a (invisible S) X)
    (hx : Lead a n (normalized a G-normalized a H-X) (d • M)) :
    Tendsto (lag (n+1) a) F (𝓝 (-d * L M)) := by
  have hr := h.bias_relative (h.drift hg.1 hh.1 hl)
  obtain ⟨q,hq,hw⟩ := Seventh.quotient h hr hg.1 hh.1 hh.2.1 hl.2 hs hx
  rw [hl.1] at hq
  have hi := hw.div hq (by norm_num)
  rw [map_smul,smul_eq_mul,div_neg,div_one,← neg_mul] at hi
  apply hi.congr'
  filter_upwards [hq.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with p hp
  exact mul_div_cancel_right₀ _ (ne_of_lt hp)

theorem projected_second (hg : Rich D a G) (hh : Rich E a H)
    (hn : Near a (invisible S) (D-E)) :
    ∃ Z : Tide, Near a (invisible S) Z ∧
      Lead a 4 (normalized a G-normalized a H-Z) ((-(1/45):ℝ) • (D a*D a-E a*E a)) := by
  obtain ⟨J,hj,hc,_,hj₂,_⟩ := hg.2.2
  obtain ⟨V,hv,hd,_,hv₂,_⟩ := hh.2.2
  have hi : Near a (invisible S) (J-V) := by
    filter_upwards [hj,hv,hn] with t hp hq hu
    simpa only [Pi.sub_apply,hp,hq] using hu
  have hp := hj₂.compare hv₂
  rw [hj.eq_of_nhds,hv.eq_of_nhds] at hp
  exact ⟨_,first_near hc hd hi,hp⟩

theorem Paired.squares (h : Paired m w D E S T) (hf : Fine m w 5 T)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (hu : ∀ t, (E t).IsSymm)
    (hl : Radial S L) :
    (∀ a, D a - E a ∈ invisible S) ∧ (∀ a, D a*D a-E a*E a ∈ invisible S) := by
  have hdense (X : Tide) (hc : Continuous X) (hx : ∀ a ∈ T, X a ∈ invisible S) :
      ∀ a, X a ∈ invisible S :=
    fun a => ((invisible S).isClosed_of_finiteDimensional.preimage hc).closure_subset_iff.mpr
      (show T ⊆ X ⁻¹' (invisible S : Set (Mat 2)) from fun b hb => hx b hb) (hf.dense a)
  have hc := h.calibrate (hf.lower (by decide)) hd hs he hu hl
  have he₁ : ∀ a, D a-E a ∈ invisible S := by
    refine hdense (D-E) (hd.sub he) ?_
    intro a ha
    obtain ⟨G,hG⟩ := rich hd hs a
    obtain ⟨H,hH⟩ := rich he hu a
    obtain ⟨F,hF⟩ := matched_of_asynchronous (h a ha).asynchronous
    exact first_moment hF (hc _ ha _ hF) hG hH
  have hx (a : ℝ) : Near a (invisible S) (D-E) := Eventually.of_forall he₁
  let f (a : ℝ) := -(-(1/45):ℝ) * L (D a * D a-E a * E a)
  have hi : Continuous f := continuous_const.mul (L.continuous_of_finiteDimensional.comp
    ((hd.mul hd).sub (he.mul he)))
  have hv := hf.drift h hi fun a _ _ F hF => by
    obtain ⟨G,hG⟩ := rich hd hs a
    obtain ⟨H,hH⟩ := rich he hu a
    obtain ⟨Z,hz,hh⟩ := projected_second hG hH (hx a)
    exact projected_moment hF hG hH hl hz hh
  refine ⟨he₁,hdense (D*D-E*E) ((hd.mul hd).sub (he.mul he)) ?_⟩
  intro a ha
  obtain ⟨G,hG⟩ := rich hd hs a
  obtain ⟨H,hH⟩ := rich he hu a
  obtain ⟨F,hF⟩ := matched_of_asynchronous (h a ha).asynchronous
  obtain ⟨Z,hz,hh⟩ := projected_second hG hH (hx a)
  have ht := projected_moment hF hG hH hl hz hh
  change Tendsto _ F (𝓝 (f a)) at ht
  rw [hv a] at ht
  exact exact_moment hF (hF.bias_relative (hc a ha F hF)) ht hG.1 hH.1 hH.2.1 hz hh (by norm_num)

theorem resolving_test (hs : Seventh.Resolving S) (hf : Fine m w 7 T) :
    ContinuousTest m w S T := by
  intro D E hd ht he hu h
  obtain ⟨L,hL⟩ := radial_exists (fun hv => hs.2.1 ((cocircular_iff _).mpr hv))
  obtain ⟨h₁,h₂⟩ := h.squares (hf.lower (by decide)) hd ht he hu hL
  let f (a : ℝ) := (2/945:ℝ)*L (D a * D a * D a - E a * E a * E a)
  have hc : Continuous f := continuous_const.mul (L.continuous_of_finiteDimensional.comp
    (((hd.mul hd).mul hd).sub ((he.mul he).mul he)))
  have hv := hf.drift h hc fun a _ hn F hF => by
    have hne : D a ≠ E a := by
      intro hx
      exact hn (by simp [f,hx])
    have hh : Near a scalar (D+E) := by
      filter_upwards [(isClosed_eq hd he).isOpen_compl.mem_nhds hne] with b hb
      exact (hs.data (ht b) (hu b) hb (h₁ b) (h₂ b)).2.2
    obtain ⟨G,hG⟩ := rich hd ht a
    obtain ⟨H,hH⟩ := rich he hu a
    exact Seventh.drift hF hG hH (Eventually.of_forall h₁) hh hL
  funext a
  by_contra hn
  obtain ⟨hp,hq,hw⟩ := hs.data (ht a) (hu a) hn (h₁ a) (h₂ a)
  have hr := hv a
  unfold f at hr
  rw [exposed hL (h₁ a) hw] at hr
  exact (mul_ne_zero (by norm_num) (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hp hq))
    (by norm_num))) hr

end Gravity.Plane.Gauge
end

noncomputable section
namespace Gravity.Plane.Gauge
open Matrix Gravity.Parallel Axis Timing Seventh Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w : Allowance}

theorem projected_residual (h : Matched D E S a F) (hg : SignalCurve D a G)
    (hh : SignalCurve E a H) (hl : ∀ M ∈ invisible S, L M = 0)
    (h₀ : L 1 = 0) :
    ∀ᶠ p in F, L (regularPart a G p.1) - L (regularPart a H p.2) =
      lag 1 a p * L (regularPart a H p.2) := by
  filter_upwards [h.positive,h.gap hg hh] with p hp hv
  have he := hl _ hv
  rw [map_sub,sub_eq_zero,regular_decomposition G hp.1,regular_decomposition H hp.2,
    map_add,map_add,map_smul,map_smul,map_smul,map_smul,h₀,smul_zero,smul_zero,
    zero_add,zero_add,smul_eq_mul,smul_eq_mul] at he
  have hn := (sub_pos.mpr hp.1).ne'
  simp only [lag,pow_one]
  field_simp
  linear_combination he

theorem limit_regular (hg : SignalCurve D a G) (L : Mat 2 →ₗ[ℝ] ℝ) :
    Tendsto (fun b => L (regularPart a G b)) (𝓝[>] a) (𝓝 (-(1/3)*L (D a))) := by
  have hi := (L.continuous_of_finiteDimensional.tendsto _).comp hg.2.1
  rw [map_smul,smul_eq_mul] at hi
  exact hi

theorem projected_bound (h : Matched D E S a F) (hg : SignalCurve D a G)
    (hh : SignalCurve E a H) (hl : ∀ M ∈ invisible S, L M = 0)
    (h₀ : L 1 = 0) (he : ∀ᶠ p in F, |lag 1 a p| < ε) :
    |L (D a-E a)| ≤ ε*|L (E a)| := by
  let : F.NeBot := h.1
  have hi := (limit_regular hg L).comp h.2.1
  have hj := (limit_regular hh L).comp h.2.2.1
  have hs : ∀ᶠ p in F, |L (regularPart a G p.1) - L (regularPart a H p.2)| ≤
      ε * |L (regularPart a H p.2)| := by
    filter_upwards [projected_residual h hg hh hl h₀,he] with p hp hu
    rw [hp,abs_mul]
    exact mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)
  have hc := le_of_tendsto_of_tendsto ((hi.sub hj).abs) (hj.abs.const_mul ε) hs
  rw [← mul_sub,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/3)] at hc
  rw [map_sub]
  linarith

theorem circular_test (hs : HarmonicSites S) (hc : Cocircular S) (hf : Fine m w 1 T) :
    VacuumTest m w S T := by
  intro D E hd he hh
  funext a
  apply sub_eq_zero.mp
  apply hs _ ((hd.2.1 a).sub (he.2.1 a))
  · rw [trace_sub,((vacuum_profile_iff D).mp hd).2.2 a,
      ((vacuum_profile_iff E).mp he).2.2 a,sub_self]
  change D a-E a ∈ invisible S
  by_contra hn
  obtain ⟨L,hL,hz⟩ := dual_separate hn
  have hv := L.continuous_of_finiteDimensional
  have hi : Continuous (fun t => |L (D t-E t)|) :=
    (hv.comp (hd.1.continuous.sub he.1.continuous)).abs
  have hj : Continuous (fun t => |L (E t)|) := (hv.comp he.1.continuous).abs
  have hu (ε : ℝ) (hp : 0 < ε) : |L (D a-E a)| ≤ ε*|L (E a)| := by
    apply (isClosed_le hi (continuous_const.mul hj)).closure_subset_iff.mpr _ (hf ε hp a)
    rintro b ⟨hb,hr⟩
    obtain ⟨F,hF,ht⟩ := (hh b hb).select hr
    obtain ⟨G,hG⟩ := signal_curve hd.1.continuous hd.2.1 b
    obtain ⟨H,hH⟩ := signal_curve he.1.continuous he.2.1 b
    exact projected_bound hF hG hH hz (hz _ ((cocircular_iff _).mp hc)) ht
  have he' := hu (1/(1+|L (E a)|)) (by positivity)
  rw [hL,abs_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he'
  linarith

theorem noncircular_test (hs : HarmonicSites S) (hc : ¬ Cocircular S) (hf : Fine m w 3 T) :
    VacuumTest m w S T := by
  intro D E hd he hh
  obtain ⟨L,hL⟩ := radial_exists (fun hv => hc ((cocircular_iff _).mpr hv))
  apply (precise_iff S T).mpr ⟨hs,hf.dense⟩ D E hd he
  intro a ha
  obtain ⟨F,hF⟩ := matched_of_asynchronous (hh a ha).asynchronous
  exact ⟨F,hF,hh.calibrate hf hd.1.continuous hd.2.1 he.1.continuous he.2.1 hL a ha F hF⟩

end Gravity.Plane.Gauge
end

/-!
Localized perturbations are supported off the closure of the
accurate launches for one positive precision threshold. At all
other measured launches two complete directories may be paired.
-/
noncomputable section
namespace Gravity.Plane.Gauge
open Matrix Gravity.Parallel Axis Timing Seventh Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w : Allowance}

theorem failing (h : ¬ Fine m w n T) :
    ∃ ε > 0, ¬ Dense {a ∈ T | Rate m w n ε a} := by
  unfold Fine at h
  push Not at h
  exact h

theorem pulse {P : ℝ → Prop} (h : ¬ Dense {a ∈ T | Rate m w n ε a})
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ (f : ℝ → ℝ) (x : ℝ), ContDiff ℝ ∞ f ∧ 0 < f x ∧
      (∀ a, 0 ≤ f a ∧ P (f a)) ∧
      ∀ a ∈ T, (∀ᶠ t in 𝓝 a, f t = 0) ∨ ¬ Rate m w n ε a := by
  let U := {a ∈ T | Rate m w n ε a}
  obtain ⟨x,hx⟩ := (show ∃ x, x ∉ closure U from not_forall.mp h)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure U)ᶜ from hx))
  obtain ⟨c,hc,hu⟩ := Metric.mem_nhds_iff.mp hp
  let g : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let f (t : ℝ) := c/2 * g t
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul g.contDiff
  have hg : g x = 1 := g.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_self]; exact g.rIn_pos.le)
  refine ⟨f,x,hf,by unfold f; rw [hg]; positivity,?_,?_⟩
  · intro a
    have hh : 0 ≤ f a := mul_nonneg (by positivity) g.nonneg
    refine ⟨hh,hu (Metric.mem_ball.mpr ?_)⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hh]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) g.le_one) (by linarith)
  intro a ha
  by_cases hv : Rate m w n ε a
  · left
    have hd : r ≤ dist a x := le_of_not_gt fun h' =>
      hsub (Metric.mem_ball.mpr h') (subset_closure (show a ∈ U from ⟨ha,hv⟩))
    filter_upwards [(isOpen_lt continuous_const
      (continuous_id.dist (continuous_const (y := x)))).mem_nhds
        (show r/2 < dist a x by linarith)] with t ht
    have he : g t = 0 := g.zero_of_le_dist (le_of_lt ht)
    simp [f,he]
  exact Or.inr hv

theorem Whole.restrict {S' : Set (FieldVec 2)} (h : Whole w D E S a) (hu : S' ⊆ S) :
    Whole w D E S' a := by
  intro U hU
  filter_upwards [h U hU] with b hb
  obtain ⟨c,hc,⟨F,hF⟩,ht⟩ := hb
  exact ⟨c,hc,⟨F,fun p z hz => hF p z (hu hz)⟩,ht⟩

theorem radial_univ : ∃ L, Radial (Set.univ : Set (FieldVec 2)) L := by
  apply radial_exists
  rintro ⟨k,v,hv⟩
  exact one_ne_zero ((sum_quadratic 2) _ _ _ Matrix.isSymm_one (fun z _ => hv z trivial)).1

theorem scalar_rate (hd : RegularTide ∞ D) (he : RegularTide ∞ E)
    (hs : ∀ t, freePart (D t) = 0) (ht : ∀ t, freePart (E t) = 0)
    (hl : Radial (Set.univ : Set (FieldVec 2)) L) (hp : |L (D a - E a) / 3| < ε)
    (S : Set (FieldVec 2)) : Whole (fun _ x => ε*x^3) D E S a := by
  obtain ⟨G,hG⟩ := signal_curve hd.1.continuous hd.2 a
  obtain ⟨H,hH⟩ := signal_curve he.1.continuous he.2 a
  have hh := scalar_catalogues hd.1.continuous hd.2 he.1.continuous he.2
    (a := a) (Eventually.of_forall hs) (Eventually.of_forall ht) Set.univ
  exact (whole_from_drift (n := 3) hh (fun _ hF => hF.drift hG hH hl) hp).restrict (subset_univ _)

theorem EnergyTest.cubic (h : EnergyTest m w κ S T) (hk : 0 < κ) (hw : Valid w) :
    Fine m w 3 T := by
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
  have hp' : Paired m w E 0 S T := by
    intro a ha
    rcases ht a ha with hh|hr
    · exact fit_equal (D := E) (E := 0)
        (hh.mono fun t ht' => by simp [E,ht']) hw m S
    have hv (t : ℝ) : freePart (E t) = 0 := by simp [E]
    have hu (t : ℝ) : freePart ((0:Tide) t) = 0 := by simp
    apply fit_rough hr
    · exact scalar_rate he hd hv hu hL (by simpa [E,hL.1] using (hg a).2) S
    exact scalar_rate hd he hu hv hL (by simpa [E,hL.1,neg_div] using (hg a).2) S
  have hh := congrFun (h E 0 B A hB hA hp').1 x
  exact smul_ne_zero hx.ne' (one_ne_zero : (1:Mat 2) ≠ 0) hh

end Gravity.Plane.Gauge
end

noncomputable section
namespace Gravity.Plane.Gauge
open Matrix Gravity.Parallel Axis Timing Seventh Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w : Allowance}
    {f : ℝ → ℝ}

def perturb (M : Mat 2) (f : ℝ → ℝ) : Tide := fun t => Seventh.offset M (f t)

theorem perturb_reg (hs : M.IsSymm) (hf : ContDiff ℝ ∞ f) :
    RegularTide ∞ (perturb M f) :=
  ⟨contDiff_const.add (hf.smul contDiff_const),fun _ => offset_symm hs _⟩

theorem perturb_cover (hs : M.IsSymm) (hv : M ∈ invisible S) (hw : freePart M ≠ 0)
    (hl : Radial S L) (hf : Continuous f) (a : ℝ) :
    CoversShort (perturb M f) (perturb M (-f)) S a := by
  have he (f : ℝ → ℝ) : perturb M f =
      biased (freePart M) f (fun t => 1+f t*halfTrace M) :=
    funext fun t => congrFun (offset_biased M (f t)) t
  rw [he,he (-f)]
  exact (shadow hs hv hw hl).covers_biased hf hf.neg
    (continuous_const.add (hf.mul continuous_const)) (continuous_const.add
      (hf.neg.mul continuous_const)) (Or.inl hl.1)

theorem perturb_rate (hs : M.IsSymm) (hv : M ∈ invisible S) (hx : freePart M ≠ 0)
    (hl : Radial S L) (hf : ContDiff ℝ ∞ f) (a : ℝ) (hp : |skew M (f a)| < ε) :
    Whole (fun _ x => ε*x^7) (perturb M f) (perturb M (-f)) S a := by
  apply whole_from_drift (n := 7) (perturb_cover hs hv hx hl hf.continuous a) _ hp
  intro F hF
  have hd := perturb_reg hs hf
  have he := perturb_reg hs hf.neg
  obtain ⟨G,hG⟩ := rich hd.1.continuous hd.2 a
  obtain ⟨H,hH⟩ := rich he.1.continuous he.2 a
  have hu (t : ℝ) : (perturb M f-perturb M (-f)) t ∈ invisible S := by
    rw [show (perturb M f-perturb M (-f)) t = (2*f t) • M by
      simp only [Pi.sub_apply,perturb,Seventh.offset,Pi.neg_apply]
      module]
    exact (invisible S).smul_mem _ hv
  have ht (t : ℝ) : (perturb M f+perturb M (-f)) t ∈ Seventh.scalar := by
    refine Submodule.mem_span_singleton.mpr ⟨2,?_⟩
    simp only [Pi.add_apply,perturb,Seventh.offset,Pi.neg_apply]
    module
  have hh := Seventh.drift hF hG hH (Eventually.of_forall hu) (Eventually.of_forall ht) hl
  have h₁ : perturb M f a - perturb M (-f) a ∈ invisible S := hu a
  have h₂ : perturb M f a + perturb M (-f) a ∈ Seventh.scalar := ht a
  rw [exposed hl h₁ h₂] at hh
  exact hh

theorem invisible_axis (h : Seventh.Resolving S) (hn : ¬ QuadraticSites S) :
    ∃ (M : Mat 2) (L : Mat 2 →ₗ[ℝ] ℝ), M.IsSymm ∧ M ∈ invisible S ∧ freePart M ≠ 0 ∧
      M.trace ≠ 0 ∧ Radial S L := by
  obtain ⟨M,k,v,hs,hm,hv⟩ := invisible_quadratic 0 hn
  have hi : M ∈ invisible S := (show VanishesModuloAffine S M from ⟨k,v,hv⟩)
  have ht : M.trace ≠ 0 := fun hh => hm (h.1 M hs hh hi)
  obtain ⟨L,hl⟩ := radial_exists (fun hv => h.2.1 ((cocircular_iff _).mpr hv))
  refine ⟨M,L,hs,hi,?_,ht,hl⟩
  intro hh
  have hu := free_split M
  rw [hh,zero_add] at hu
  have hc : halfTrace M ≠ 0 := fun he => hm (by rw [← hu,he,zero_smul])
  have he := congrArg L hu
  rw [map_smul,hl.1,smul_eq_mul,mul_one,hl.2 _ hi] at he
  exact hc he

theorem EnergyTest.seventh (h : EnergyTest m w κ S T) (hk : 0 < κ) (hw : Valid w)
    (hn : ¬ QuadraticSites S) : Fine m w 7 T := by
  by_contra ht
  obtain ⟨ε,hp,hb⟩ := failing ht
  obtain ⟨M,L,hs,hi,hx,htr,hl⟩ := invisible_axis ((h.sync hw).necessary hk).1 hn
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
  have hv : Paired m w (perturb M f) (perturb M (-f)) S T := by
    intro a ha
    rcases hxt a ha with hh|hr
    · exact fit_equal (D := perturb M f) (E := perturb M (-f))
        (hh.mono fun t ht' => by simp [perturb,ht']) hw m S
    apply fit_rough hr
    · exact perturb_rate hs hi hx hl hf a (hg a).2.1
    have hu : |skew M ((-f) a)| < ε := by
      rw [Pi.neg_apply,show skew M (-f a) = -(skew M (f a)) by
        rw [skew_value,skew_value]; ring,abs_neg]
      exact (hg a).2.1
    simpa only [neg_neg] using perturb_rate (f := -f) hs hi hx hl hf.neg a hu
  have hh := congrArg Matrix.trace (congrFun (h _ _ _ _ hA hB hv).1 x)
  rw [perturb,perturb,offset_trace,offset_trace,Pi.neg_apply] at hh
  exact mul_ne_zero hp'.ne' htr (by linarith)

def EnergyCriterion (m : Mode) (w : Allowance) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  (QuadraticSites S ∧ Fine m w 3 T) ∨ (Seventh.Resolving S ∧ Fine m w 7 T)

theorem EnergyCriterion.test (h : EnergyCriterion m w S T) : ContinuousTest m w S T := by
  rcases h with h|h
  · exact quadratic_test h.1 h.2
  exact resolving_test h.1 h.2

theorem EnergyTest.criterion (h : EnergyTest m w κ S T) (hk : 0 < κ) (hw : Valid w) :
    EnergyCriterion m w S T := by
  by_cases hn : QuadraticSites S
  · exact Or.inl ⟨hn,h.cubic hk hw⟩
  exact Or.inr ⟨((h.sync hw).necessary hk).1,h.seventh hk hw hn⟩

theorem arbitrary_timing (m : Mode) (hw : Valid w) (hk : 0 < κ) (S : Set (FieldVec 2))
    (T : Set ℝ) :
    (ContinuousTest m w S T ↔ EnergyCriterion m w S T) ∧
    (EnergyTest m w κ S T ↔ EnergyCriterion m w S T) :=
  ⟨⟨fun h => (h.energy hk).criterion hk hw,EnergyCriterion.test⟩,
    ⟨fun h => h.criterion hk hw,fun h => h.test.energy hk⟩⟩

end Gravity.Plane.Gauge
end

/-!
The one-dimensional radial timing ambiguity becomes first-order
for a circular vacuum array. For an off-circle array with a hidden
quadratic it becomes third-order. These are exact alternatives for
both protocols, without a common choice of reception time.
-/
noncomputable section
namespace Gravity.Plane.Gauge
open Matrix Gravity.Parallel Axis Timing Seventh Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w : Allowance}

theorem circular_lapse (h : Matched D E S a F) (hg : SignalCurve D a G)
    (hh : SignalCurve E a H) (hl : ∀ M ∈ invisible S, L M = 0)
    (h₀ : L 1 = 0) (hy : 0 < L (E a)) :
    Tendsto (lag 1 a) F (𝓝 (L (D a)/L (E a)-1)) := by
  have hi := (limit_regular hg L).comp h.2.1
  have hj := (limit_regular hh L).comp h.2.2.1
  have hn : -(1/3)*L (E a) < 0 := mul_neg_of_neg_of_pos (by norm_num) hy
  have he := (hi.sub hj).div hj hn.ne
  rw [show (-(1/3)*L (D a)- -(1/3)*L (E a))/(-(1/3)*L (E a)) =
    L (D a)/L (E a)-1 by field_simp; ring] at he
  apply he.congr'
  filter_upwards [projected_residual h hg hh hl h₀,hj.eventually (gt_mem_nhds hn)]
    with p hp hv
  change (L (regularPart a G p.1) - L (regularPart a H p.2))/L (regularPart a H p.2) = _
  rw [hp]
  exact mul_div_cancel_right₀ _ (ne_of_lt hv)

theorem VacuumTest.obstruction (h : VacuumTest m w S T) (hw : Valid w) (hM : Shadow S M L)
    (n : ℕ) (coef : ℝ → ℝ → ℝ)
    (hs : ∀ ε > 0, ∀ᶠ t in 𝓝 (0:ℝ), |coef 1 (1+t)| < ε ∧ |coef (1+t) 1| < ε)
    (hd : ∀ (f r : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ r → ∀ a, 0 < f a → 0 < r a →
      ∀ F, Matched (fun t => f t • M) (fun t => r t • M) S a F →
        Tendsto (lag n a) F (𝓝 (coef (f a) (r a)))) :
    Fine m w n T := by
  by_contra ht
  obtain ⟨ε,hp,hb⟩ := failing ht
  obtain ⟨f,x,hf,hx,hg,hxt⟩ := pulse hb (hs ε hp)
  let r (t : ℝ) := 1 + f t
  let u : ℝ → ℝ := fun _ => 1
  have hu : ContDiff ℝ ∞ u := contDiff_const
  have hr : ContDiff ℝ ∞ r := contDiff_const.add hf
  have hm (a : ℝ) : 0 < r a := add_pos_of_pos_of_nonneg one_pos (hg a).1
  have hi : Paired m w (fun t => u t • M) (fun t => r t • M) S T := by
    intro a ha
    rcases hxt a ha with hh|hv
    · apply fit_equal _ hw m S
      filter_upwards [hh] with t ht'
      simp [u,r,ht']
    apply fit_rough hv
    · exact whole_from_drift (n := n) (hM.covers hu.continuous hr.continuous one_pos (hm a))
        (hd u r hu hr a one_pos (hm a)) (hg a).2.1
    exact whole_from_drift (n := n) (hM.covers hr.continuous hu.continuous (hm a) one_pos)
      (hd r u hr hu a (hm a) one_pos) (hg a).2.2
  have hh := congrFun (h _ _ (vacuum_polarized hM.1 hM.2.1 hu)
    (vacuum_polarized hM.1 hM.2.1 hr) hi) x
  have he : f x • M = 0 := by
    change (1:ℝ) • M = (1 + f x) • M at hh
    rw [add_smul] at hh
    exact (left_eq_add.mp hh)
  exact smul_ne_zero hx.ne' hM.2.2.1 he

theorem VacuumTest.standard (h : VacuumTest m w S T) (hw : Valid w) :
    HarmonicSites S ∧ Dense T := by
  apply (vacuum_sampling_iff S T).2.mp
  intro D E hd he hh
  exact h _ _ hd he fun a ha => fit_sync (hh a ha) hw m

theorem VacuumTest.noncircular (h : VacuumTest m w S T) (hw : Valid w)
    (hn : ¬ QuadraticSites S) (hc : ¬ Cocircular S) : Fine m w 3 T := by
  obtain ⟨M,L,hM⟩ := quadratic_shadow hn
  obtain ⟨U,hU⟩ := radial_exists (fun hv => hc ((cocircular_iff _).mpr hv))
  apply h.obstruction hw hM 3 (fun x y => ((x-y)*U M)/3)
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

theorem VacuumTest.circular (h : VacuumTest m w S T) (hw : Valid w)
    (hn : ¬ QuadraticSites S) (hc : Cocircular S) : Fine m w 1 T := by
  obtain ⟨M,L,hM⟩ := quadratic_shadow hn
  have hi : M ∉ invisible S := fun h' => hM.2.2.1
    ((h.standard hw).1 _ hM.1 hM.2.1 h')
  obtain ⟨U,hU,hz⟩ := dual_separate hi
  apply h.obstruction hw hM 1 (fun x y => x/y-1)
  · intro ε hp
    have hu : ContinuousAt (fun t : ℝ => |1/(1+t)-1|) 0 := by
      fun_prop (disch := norm_num)
    have hv : Continuous (fun t : ℝ => |(1+t)/1-1|) := by fun_prop
    exact (hu.eventually (gt_mem_nhds (by simpa using hp))).and
      (hv.continuousAt.eventually (gt_mem_nhds (by simpa using hp)))
  intro f r hf hr a _ hp F hF
  obtain ⟨G,hG⟩ := signal_curve (hf.continuous.smul continuous_const) (polarized_symm hM.1 f) a
  obtain ⟨H,hH⟩ := signal_curve (hr.continuous.smul continuous_const) (polarized_symm hM.1 r) a
  have hh := circular_lapse hF hG hH hz (hz _ ((cocircular_iff _).mp hc)) (by simpa [hU] using hp)
  simpa only [map_smul,hU,smul_eq_mul,mul_one] using hh

def VacuumCriterion (m : Mode) (w : Allowance) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  (QuadraticSites S ∧ Dense T) ∨ (HarmonicSites S ∧ Fine m w 3 T) ∨
    (Cocircular S ∧ 5 ≤ S.encard ∧ Fine m w 1 T)

theorem vacuum_timing (m : Mode) (hw : Valid w) (S : Set (FieldVec 2)) (T : Set ℝ) :
    VacuumTest m w S T ↔ VacuumCriterion m w S T := by
  constructor
  · intro h
    obtain ⟨hs,ht⟩ := h.standard hw
    by_cases hn : QuadraticSites S
    · exact Or.inl ⟨hn,ht⟩
    by_cases hc : Cocircular S
    · exact Or.inr (Or.inr ⟨hc,hs.minimum,h.circular hw hn hc⟩)
    exact Or.inr (Or.inl ⟨hs,h.noncircular hw hn hc⟩)
  rintro (⟨hs,ht⟩|⟨hs,hf⟩|⟨hc,h5,hf⟩)
  · intro D E hd he hh
    exact (asynchronous_iff S T).1.mpr ⟨hs,ht⟩ D E hd he fun a ha => (hh a ha).asynchronous
  · by_cases hc : Cocircular S
    · exact circular_test hs hc (hf.lower (by decide))
    exact noncircular_test hs hc hf
  exact circular_test (circle_harmonic hc h5) hc hf

theorem timing_classification (m : Mode) (hw : Valid w) (hk : 0 < κ)
    (S : Set (FieldVec 2)) (T : Set ℝ) :
    (VacuumTest m w S T ↔ VacuumCriterion m w S T) ∧
    (EnergyTest m w κ S T ↔ EnergyCriterion m w S T) ∧
    (ContinuousTest m w S T ↔ EnergyCriterion m w S T) :=
  ⟨vacuum_timing m hw S T,(arbitrary_timing m hw hk S T).2,(arbitrary_timing m hw hk S T).1⟩

end Gravity.Plane.Gauge
end

/-!
Two tests of the quantifiers. A strictly positive duration budget can
separate the protocols. A countable dense launch schedule can meet
the uniform recovery criterion even if no single launch has a
little-o budget at its critical exponent.
-/
noncomputable section
namespace Gravity.Plane.Gauge
open Matrix Gravity.Parallel Axis Timing Seventh Set MeasureTheory Filter TopologicalSpace
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {S : Set (FieldVec 2)} {T : Set ℝ}

def swing : Allowance := fun _ h => h^8 + h^3*(Real.sin (Real.pi/h))^2

theorem swing_positive (a h : ℝ) (hp : 0 < h) : 0 < swing a h := by
  unfold swing
  positivity

theorem swing_valid : Valid swing := fun t h hp => (swing_positive t h hp).le

theorem swing_smooth (a : ℝ) : ContDiffOn ℝ ∞ (swing a) (Ioi 0) := by
  intro t ht
  have hh : t ≠ 0 := (show 0 < t from ht).ne'
  apply ContDiffAt.contDiffWithinAt
  unfold swing
  fun_prop (disch := assumption)

theorem swing_continuous (a : ℝ) : Continuous (swing a) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    have hh : Tendsto (fun h : ℝ => h^8+|h|^3) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun h : ℝ => h^8+|h|^3) by fun_prop).tendsto 0
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hh
    intro h
    simp only [swing,Real.dist_eq,zero_pow (by decide : 8 ≠ 0),
      zero_pow (by decide : 3 ≠ 0),zero_mul,add_zero,sub_zero]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ h^8),abs_mul,abs_pow,abs_pow]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)))
  unfold swing
  fun_prop (disch := assumption)

theorem swing_full (ht : Dense T) : Fine .full swing 7 T := by
  intro ε hp
  apply ht.mono
  intro a ha
  refine ⟨ha,?_⟩
  intro hh
  obtain ⟨r,hr,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  change 0 < r at hr
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / min r ε)
  have hc : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hv := (one_div_lt (by positivity : 0 < min r ε) hc).mp hn
  have h₀ : 0 < 1 / (n:ℝ) := by positivity
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hv
  apply hq ⟨h₀,h₁⟩
  rw [swing,show Real.pi / (1/(n:ℝ)) = n*Real.pi by field_simp,
    Real.sin_nat_mul_pi]
  convert mul_lt_mul_of_pos_right h₂ (pow_pos h₀ 7) using 1
  ring

theorem swing_not_weak (T : Set ℝ) : ¬ Fine .weak swing 3 T := by
  intro hh
  obtain ⟨a,_,hv⟩ := (hh 1 one_pos).nonempty
  obtain ⟨r,hr,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  let x := 1 / ((1/2:ℝ)+n)
  have hx : 0 < x := by unfold x; positivity
  have hl : x < r := (one_div_lt (by positivity : (0:ℝ) < 1/2+n) hr).mpr (by linarith)
  have hm := hq (show x ∈ Ioo (0:ℝ) r from ⟨hx,hl⟩)
  change swing a x < 1*x^3 at hm
  have he : (Real.sin (Real.pi/x))^2 = 1 := by
    rw [show Real.pi/x = Real.pi/2+n*Real.pi by unfold x; field_simp,
      Real.sin_add_nat_mul_pi,Real.sin_pi_div_two,mul_one,← pow_mul,Nat.mul_comm,
      pow_mul,neg_sq,one_pow,one_pow]
  rw [swing,he,mul_one,one_mul] at hm
  linarith [pow_pos hx 8]

theorem protocols_differ (hk : 0 < κ) (ht : Dense T) :
    (∀ a, Continuous (swing a) ∧ ContDiffOn ℝ ∞ (swing a) (Ioi 0)) ∧
    (∀ a h, 0 < h → 0 < swing a h) ∧
    EnergyTest .full swing κ oblique T ∧
    ∀ S, ¬ EnergyTest .weak swing κ S T :=
  ⟨fun a => ⟨swing_continuous a,swing_smooth a⟩,swing_positive,
    (resolving_test oblique_resolves (swing_full ht)).energy hk,
    fun _ h => swing_not_weak T (h.cubic hk swing_valid)⟩

theorem dense_prices (hk : 0 < κ) :
    ∃ (U : Set ℝ) (c : ℝ → ℝ), U.Countable ∧ Dense U ∧ (∀ t, 0 < c t) ∧
      EnergyTest .weak (fun a h => c a * h^7) κ oblique U := by
  let u := denseSeq ℝ
  let c (a : ℝ) := 1 / ((Function.invFun u a : ℕ) + (1:ℝ))
  have hd : Dense (Set.range u) := denseRange_denseSeq ℝ
  refine ⟨Set.range u,c,countable_range _,hd,fun a => by unfold c; positivity,?_⟩
  apply ContinuousTest.energy _ hk
  apply resolving_test oblique_resolves
  intro ε hp
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  apply (hd.sdiff_finite (finite_range (fun i : Fin n => u i))).mono
  rintro a ⟨ha,hv⟩
  have hh : n ≤ Function.invFun u a := by
    by_contra! h
    exact hv ⟨⟨Function.invFun u a,h⟩,Function.invFun_eq ha⟩
  have h₀ : (n:ℝ) ≤ Function.invFun u a := by exact_mod_cast hh
  have hi : c a < ε := by
    unfold c
    exact (one_div_lt (by positivity) hp).mpr (by linarith)
  refine ⟨ha,?_⟩
  change ∀ᶠ h in 𝓝[>] (0:ℝ), c a*h^7 < ε*h^7
  filter_upwards [self_mem_nhdsWithin] with h ht
  exact mul_lt_mul_of_pos_right hi (pow_pos ht 7)

end Gravity.Plane.Gauge
end
