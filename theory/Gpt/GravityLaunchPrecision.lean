import Gpt.GravityLaunchVacuum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-!
Sharp reception timing in the four-dimensional vacuum problem.
The sender phase labels stay fixed. Only the unknown offsets of
the paired reception phases vary. All thresholds are exact.
-/
noncomputable section
namespace Gravity.Plane.Timing
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

abbrev Window := Filter (ℝ × ℝ)
abbrev Rule := ℝ → Window → Prop

variable {a d ε : ℝ} {M : Mat 2} {D E G H : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {F : Window} {R K : Rule}

def Matched (D E : ℝ → Mat 2) (S : Set (FieldVec 2)) (a : ℝ) (F : Window) : Prop :=
  F.NeBot ∧ Tendsto Prod.fst F (𝓝[>] a) ∧ Tendsto Prod.snd F (𝓝[>] a) ∧
  ∀ᶠ p in F, SharedReading D E S a p.1 p.2

def Recovers (R : Rule) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : ℝ → Mat 2, VacuumProfile D → VacuumProfile E →
    (∀ a ∈ T, ∃ F, Matched D E S a F ∧ R a F) → D = E

def relative : Rule := fun a F =>
  Tendsto (fun p => (p.2-a)/(p.1-a)) F (𝓝 1)

def bias (d : ℝ) : Rule := fun a F =>
  Tendsto (fun p => (p.2-p.1)/(p.1-a)^3) F (𝓝 d)

def bounded (ε : ℝ) : Rule := fun a F =>
  ∀ᶠ p in F, |p.2-p.1| ≤ ε * (p.1-a)^3

theorem Matched.asynchronous (h : Matched D E S a F) : Asynchronous D E S a := by
  let : F.NeBot := h.1
  have ht := h.2.1.prodMk h.2.2.1
  exact ht.frequently h.2.2.2.frequently

theorem matched_of_asynchronous (h : Asynchronous D E S a) : ∃ F, Matched D E S a F := by
  let Q : Set (ℝ × ℝ) := {p | SharedReading D E S a p.1 p.2}
  refine ⟨(𝓝[>] a ×ˢ 𝓝[>] a) ⊓ 𝓟 Q,frequently_iff_neBot.mp h,
    tendsto_fst.mono_left inf_le_left,tendsto_snd.mono_left inf_le_left,?_⟩
  exact eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')

theorem matched_of_shared (h : SharedGerm D E S a) :
    ∃ F, Matched D E S a F ∧ bias 0 a F := by
  let J := 𝓝[>] a ⊓ 𝓟 {b | SharedReading D E S a b b}
  let : J.NeBot := frequently_iff_neBot.mp h
  have hu : Tendsto id J (𝓝[>] a) := tendsto_id.mono_left inf_le_left
  refine ⟨J.map (fun b => (b,b)),⟨inferInstance,tendsto_map'_iff.mpr hu,
    tendsto_map'_iff.mpr hu,eventually_map.mpr ?_⟩,?_⟩
  · exact eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')
  apply tendsto_map'_iff.mpr
  simp [Function.comp_def]

theorem Matched.positive (h : Matched D E S a F) :
    ∀ᶠ p in F, a < p.1 ∧ a < p.2 :=
  (h.2.1.eventually self_mem_nhdsWithin).and (h.2.2.1.eventually self_mem_nhdsWithin)

theorem Matched.left (h : Matched D E S a F) :
    Tendsto (fun p => p.1-a) F (𝓝 0) := (time_right a).comp h.2.1

theorem Matched.right (h : Matched D E S a F) :
    Tendsto (fun p => p.2-a) F (𝓝 0) := (time_right a).comp h.2.2.1

theorem Matched.bias_relative (h : Matched D E S a F) (hr : bias d a F) :
    relative a F := by
  unfold bias at hr
  have hh := ((h.left.pow 2).mul hr).const_add 1
  rw [show (0:ℝ)^2 = 0 by norm_num,zero_mul,add_zero] at hh
  apply hh.congr'
  filter_upwards [h.positive] with p hp
  have hu := (sub_pos.mpr hp.1).ne'
  field_simp
  ring

theorem Matched.bias_bound (h : Matched D E S a F) (hr : bias d a F) (he : |d| < ε) :
    bounded ε a F := by
  unfold bias at hr
  filter_upwards [h.positive,hr.abs.eventually (gt_mem_nhds he)] with p hp hh
  change |(p.2-p.1)/(p.1-a)^3| < ε at hh
  rw [abs_div,abs_of_pos (pow_pos (sub_pos.mpr hp.1) 3),
    div_lt_iff₀ (pow_pos (sub_pos.mpr hp.1) 3)] at hh
  exact hh.le

theorem Matched.bound_relative (h : Matched D E S a F) (hr : bounded ε a F) :
    relative a F := by
  have hh := (h.left.pow 2).const_mul ε
  rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero] at hh
  unfold relative
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hh
  filter_upwards [h.positive,hr] with p hp hq
  have hu := sub_pos.mpr hp.1
  change dist ((p.2-a)/(p.1-a)) 1 ≤ _
  rw [Real.dist_eq,div_sub_one hu.ne',sub_sub_sub_cancel_right,
    abs_div,abs_of_pos hu,div_le_iff₀ hu]
  exact hq.trans_eq (by ring)

theorem Recovers.labelled (h : Recovers (bias 0) S T) : VacuumRecovery S T :=
  fun _ _ hd he hh => h _ _ hd he fun a ha => matched_of_shared (hh a ha)

theorem Recovers.weaken (h : Recovers R S T)
    (hi : ∀ {D E a F}, Matched D E S a F → K a F → R a F) : Recovers K S T := by
  intro D E hd he hh
  apply h _ _ hd he
  intro a ha
  obtain ⟨F,hF,hk⟩ := hh a ha
  exact ⟨F,hF,hi hF hk⟩

theorem Recovers.bound (h : Recovers relative S T) (ε : ℝ) : Recovers (bounded ε) S T :=
  h.weaken fun hh => hh.bound_relative

theorem Recovers.precise (h : Recovers (bounded ε) S T) (he : 0 < ε) :
    Recovers (bias 0) S T :=
  h.weaken fun hh hr => hh.bias_bound hr (by simpa using he)

end Gravity.Plane.Timing
end

/-!
Projecting the common signal onto a single linear functional
determines the leading clock discrepancy whenever the radial
quadratic is not hidden by affine sender offsets.
-/
noncomputable section
namespace Gravity.Plane.Timing
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a d ε : ℝ} {M : Mat 2} {D E G H : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {F : Window} {L : Mat 2 →ₗ[ℝ] ℝ}

def invisible (S : Set (FieldVec 2)) : Submodule ℝ (Mat 2) where
  carrier := {A | VanishesModuloAffine S A}
  zero_mem' := ⟨0,0,fun _ _ => by simp⟩
  add_mem' := by
    rintro A B ⟨k,v,hv⟩ ⟨r,w,hw⟩
    refine ⟨k+r,v+w,?_⟩
    intro z hz
    rw [add_mulVec,dotProduct_add,hv z hz,hw z hz,dotProduct_add]
    ring
  smul_mem' := fun c A h => (show VanishesModuloAffine S A from h).smul c

def Radial (S : Set (FieldVec 2)) (L : Mat 2 →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧ ∀ M ∈ invisible S, L M = 0

theorem radial_exists (h : ¬ VanishesModuloAffine S 1) : ∃ L, Radial S L := by
  let V := invisible S
  have hn : V.mkQ 1 ≠ 0 := by
    intro hh
    exact h (show (1:Mat 2) ∈ V by rw [← Submodule.ker_mkQ V,LinearMap.mem_ker]; exact hh)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  refine ⟨u.comp V.mkQ,hu,fun M hm => ?_⟩
  have hz : V.mkQ M = 0 := by rw [← LinearMap.mem_ker,Submodule.ker_mkQ]; exact hm
  rw [LinearMap.comp_apply,hz,map_zero]

theorem Matched.gap (h : Matched D E S a F) (hG : SignalCurve D a G)
    (hH : SignalCurve E a H) :
    ∀ᶠ p in F, G p.1 - H p.2 ∈ invisible S := by
  filter_upwards [h.2.1.eventually hG.2.2,h.2.2.1.eventually hH.2.2,h.2.2.2] with p hp hq hr
  exact hp.gap hq hr

theorem Matched.directory (h : Matched D E S a F)
    (hd : VacuumProfile D) (he : VacuumProfile E) :
    ∀ᶠ p in F, Catalogue D E S a p.1 p.2 := by
  obtain ⟨G,hG⟩ := signal_curve hd.1.continuous hd.2.1 a
  obtain ⟨H,hH⟩ := signal_curve he.1.continuous he.2.1 a
  filter_upwards [h.2.1.eventually hG.2.2,h.2.2.1.eventually hH.2.2,h.gap hG hH] with p hp hq hr
  exact hp.catalogue hq hr

theorem Matched.drift (h : Matched D E S a F) (hG : SignalCurve D a G)
    (hH : SignalCurve E a H) (hl : Radial S L) :
    bias (L (D a - E a) / 3) a F := by
  let α (p : ℝ × ℝ) := L (regularPart a G p.1)
  let β (p : ℝ × ℝ) := L (regularPart a H p.2)
  have hc := L.continuous_of_finiteDimensional
  have hi : Tendsto α F (𝓝 (L ((-(1/3):ℝ) • D a))) :=
    (hc.tendsto _).comp (hG.2.1.comp h.2.1)
  have hj : Tendsto β F (𝓝 (L ((-(1/3):ℝ) • E a))) :=
    (hc.tendsto _).comp (hH.2.1.comp h.2.2.1)
  have heq : ∀ᶠ p in F, (p.1-a)⁻¹ + (p.1-a)*α p =
      (p.2-a)⁻¹ + (p.2-a)*β p := by
    filter_upwards [h.positive,h.gap hG hH] with p hp hg
    have hh := hl.2 _ hg
    rw [map_sub,sub_eq_zero,regular_decomposition G hp.1,regular_decomposition H hp.2,
      map_add,map_add,map_smul,map_smul,map_smul,map_smul,hl.1,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh
    exact hh
  have hr : relative a F := by
    have hh := (h.right.mul ((h.right.mul hj).sub (h.left.mul hi))).const_add 1
    rw [zero_mul,add_zero] at hh
    apply hh.congr'
    filter_upwards [h.positive,heq] with p hp hg
    have hk := (sub_pos.mpr hp.2).ne'
    have hv : (p.2-a)*β p - (p.1-a)*α p = (p.1-a)⁻¹ - (p.2-a)⁻¹ := by linarith
    change 1 + (p.2-a)*((p.2-a)*β p - (p.1-a)*α p) = (p.2-a)/(p.1-a)
    rw [hv,mul_sub,mul_inv_cancel₀ hk,div_eq_mul_inv]
    ring
  unfold relative at hr
  have hh := hr.mul ((hr.mul hj).sub hi)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    show 1 * (1 * (-(1/3) * L (E a)) - -(1/3)*L (D a)) = L (D a - E a)/3 by
      rw [map_sub]; ring] at hh
  apply hh.congr'
  filter_upwards [h.positive,heq] with p hp hg
  have hu := (sub_pos.mpr hp.1).ne'
  have hv := (sub_pos.mpr hp.2).ne'
  change (p.2-a)/(p.1-a) * ((p.2-a)/(p.1-a)*β p - α p) = (p.2-p.1)/(p.1-a)^3
  field_simp at hg ⊢
  linear_combination -hg

end Gravity.Plane.Timing
end

/-!
Little-o cubic timing always has the synchronized threshold.
The relative-error regime selects a special family of arrays.
-/
noncomputable section
namespace Gravity.Plane.Timing
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a d ε : ℝ} {M : Mat 2} {D E G H : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {F : Window} {L : Mat 2 →ₗ[ℝ] ℝ}

theorem scaled_gap (G H : ℝ → Mat 2) {b c : ℝ} (hb : a < b) (hc : a < c) :
    (b-a)⁻¹ • (G b - H c) =
      regularPart a G b - ((c-a)/(b-a)) • regularPart a H c +
        (((c-b)/(b-a)^3) / ((c-a)/(b-a))) • (1 : Mat 2) := by
  have hu := (sub_pos.mpr hb).ne'
  have hv := (sub_pos.mpr hc).ne'
  conv_lhs => rw [regular_decomposition G hb,regular_decomposition H hc]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  field_simp
  ring

theorem Matched.equal (h : Matched D E S a F) (hd : VacuumProfile D) (he : VacuumProfile E)
    (hs : HarmonicSites S) (hr : relative a F)
    (hb : VanishesModuloAffine S 1 ∨ bias 0 a F) : D a = E a := by
  classical
  let : F.NeBot := h.1
  obtain ⟨G,hG⟩ := signal_curve hd.1.continuous hd.2.1 a
  obtain ⟨H,hH⟩ := signal_curve he.1.continuous he.2.1 a
  let r (p : ℝ × ℝ) := (p.2-a)/(p.1-a)
  let d (p : ℝ × ℝ) := ((p.2-p.1)/(p.1-a)^3) / r p
  let q (p : ℝ × ℝ) := if VanishesModuloAffine S 1 then 0 else d p
  unfold relative at hr
  have ht : Tendsto q F (𝓝 0) := by
    by_cases hn : VanishesModuloAffine S 1
    · simp [q,hn]
    have hz := hb.resolve_left hn
    unfold bias at hz
    have hj := hz.div hr one_ne_zero
    rw [zero_div] at hj
    simp only [q,hn,ite_false]
    exact hj
  have hi := (hG.2.1.comp h.2.1).sub (hr.smul (hH.2.1.comp h.2.2.1))
  have hj := hi.add (ht.smul (tendsto_const_nhds (x := (1 : Mat 2))))
  rw [zero_smul,add_zero,one_smul,← smul_sub] at hj
  have hm : (-(1/3):ℝ) • (D a - E a) ∈ invisible S := by
    apply (invisible S).isClosed_of_finiteDimensional.mem_of_tendsto hj
    filter_upwards [h.positive,h.gap hG hH] with p hp hv
    have hu := (invisible S).smul_mem (p.1-a)⁻¹ hv
    rw [scaled_gap G H hp.1 hp.2] at hu
    change regularPart a G p.1 - r p • regularPart a H p.2 + q p • (1 : Mat 2) ∈ invisible S
    by_cases hx : VanishesModuloAffine S 1
    · have hz := (invisible S).sub_mem hu ((invisible S).smul_mem (d p) hx)
      change regularPart a G p.1 - r p • regularPart a H p.2 + d p • (1 : Mat 2) -
        d p • 1 ∈ invisible S at hz
      rw [add_sub_cancel_right] at hz
      simpa [q,hx] using hz
    simpa only [q,hx,ite_false,d,r] using hu
  have hc : (-(1/3):ℝ) ≠ 0 := by norm_num
  have hz := (invisible S).smul_mem (-(1/3):ℝ)⁻¹ hm
  rw [inv_smul_smul₀ hc] at hz
  have h₀ := ((vacuum_profile_iff D).mp hd).2.2 a
  have h₁ := ((vacuum_profile_iff E).mp he).2.2 a
  exact sub_eq_zero.mp (hs _ ((hd.2.1 a).sub (he.2.1 a))
    (by rw [trace_sub,h₀,h₁,sub_self]) hz)

theorem precise_iff (S : Set (FieldVec 2)) (T : Set ℝ) :
    Recovers (bias 0) S T ↔ HarmonicSites S ∧ Dense T := by
  refine ⟨fun h => (vacuum_sampling_iff S T).1.mp h.labelled,?_⟩
  rintro ⟨hs,ht⟩ D E hd he hh
  have eq : EqOn D E T := by
    intro a ha
    obtain ⟨F,hF,hb⟩ := hh _ ha
    exact hF.equal hd he hs (hF.bias_relative hb) (Or.inr hb)
  exact funext fun a => (isClosed_eq hd.1.continuous he.1.continuous).closure_subset_iff.mpr
    (show T ⊆ {t | D t = E t} from fun _ h' => eq h') (ht a)

def RelativeSites (S : Set (FieldVec 2)) : Prop :=
  QuadraticSites S ∨ (HarmonicSites S ∧ VanishesModuloAffine S 1)

theorem RelativeSites.recovers (h : RelativeSites S) (ht : Dense T) :
    Recovers relative S T := by
  intro D E hd he hh
  have eq : EqOn D E T := by
    intro a ha
    obtain ⟨F,hF,hr⟩ := hh _ ha
    rcases h with hs|⟨hs,hv⟩
    · exact hF.asynchronous.eq hs hd he
    exact hF.equal hd he hs hr (Or.inl hv)
  exact funext fun a => (isClosed_eq hd.1.continuous he.1.continuous).closure_subset_iff.mpr
    (show T ⊆ {t | D t = E t} from fun _ h' => eq h') (ht a)

end Gravity.Plane.Timing
end

/-!
Sharpness at any fixed positive cubic tolerance. The profiles may
agree everywhere outside a compact time interval. The drift is
computed from the actual local signals, without choosing a time map
in advance.
-/
noncomputable section
namespace Gravity.Plane.Timing
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a d ε : ℝ} {M : Mat 2} {D E G H : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {F : Window} {L : Mat 2 →ₗ[ℝ] ℝ}

theorem close_pair (hs : ¬ QuadraticSites S) (_hl : Radial S L) (hp : 0 < ε) :
    ∃ D E : ℝ → Mat 2, VacuumProfile D ∧ VacuumProfile E ∧
      D 0 ≠ E 0 ∧ (∀ t, 1 < |t| → D t = E t) ∧
      ∀ a, CoversShort D E S a ∧ CoversShort E D S a ∧
        |L (D a - E a)/3| < ε := by
  obtain ⟨P,U,hP⟩ := quadratic_shadow hs
  let η := echoPulse (-3)
  let δ := ε / (1 + |L P|)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (1 + |L P|) = ε := div_mul_cancel₀ _ (by positivity)
  have hl' : δ * |L P| < ε := by linarith
  let f : ℝ → ℝ := fun _ => 1
  let g' := fun t => 1 + δ * η t
  have hη : ContDiff ℝ ∞ η := echo_smooth (-3)
  have ho : η 0 = 1 := by
    simpa [η] using (show η (-3+3) = 1 from echo_peak (-3))
  have hr (t : ℝ) : 0 ≤ η t := Real.smoothTransition.nonneg _
  have hu (t : ℝ) : η t ≤ 1 := Real.smoothTransition.le_one _
  have hf : ContDiff ℝ ∞ f := contDiff_const
  have hg : ContDiff ℝ ∞ g' := contDiff_const.add (contDiff_const.mul hη)
  have hv : ∀ t, 0 < g' t := fun t => add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hδ.le (hr t))
  have hi : ∀ t, 0 < f t := fun _ => zero_lt_one
  refine ⟨fun t => f t • P,fun t => g' t • P,vacuum_polarized hP.1 hP.2.1 hf,
    vacuum_polarized hP.1 hP.2.1 hg,?_,?_,fun a =>
    ⟨hP.covers hf.continuous hg.continuous (hi a) (hv a),
      hP.covers hg.continuous hf.continuous (hv a) (hi a),?_⟩⟩
  · intro hm
    change f 0 • P = g' 0 • P at hm
    have hh : (f 0 - g' 0) • P = 0 := by rw [sub_smul,hm,sub_self]
    have hn : f 0 - g' 0 ≠ 0 := by unfold f g'; rw [ho]; linarith
    exact smul_ne_zero hn hP.2.2.1 hh
  · intro t ht
    have hh : EchoExterior (-3) t := by
      rcases lt_abs.mp ht with h|h
      · right; linarith
      · left; linarith
    simp [f,g',η,pulse_far hh]
  have hw : f a - g' a = -(δ * η a) := by unfold f g'; ring
  rw [← sub_smul,hw,map_smul,smul_eq_mul,abs_div,abs_mul,abs_neg,
    abs_of_nonneg (mul_nonneg hδ.le (hr a)),abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact (div_lt_iff₀ (by norm_num : (0:ℝ)<3)).mpr (by
    linarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le (hu a)) (abs_nonneg (L P))])

theorem Recovers.sites (h : Recovers (bounded ε) S T) (hp : 0 < ε) : RelativeSites S := by
  have hh := ((precise_iff S T).mp (h.precise hp)).1
  by_cases hs : QuadraticSites S
  · exact Or.inl hs
  right
  refine ⟨hh,?_⟩
  by_contra hn
  obtain ⟨L,hl⟩ := radial_exists hn
  obtain ⟨D,E,hd,he,hne,_,hq⟩ := close_pair hs hl hp
  apply hne
  refine congrFun (h D E hd he ?_) 0
  intro a _
  obtain ⟨F,hF⟩ := matched_of_asynchronous (hq a).1.asynchronous
  obtain ⟨G,hG⟩ := signal_curve hd.1.continuous hd.2.1 a
  obtain ⟨H,hH⟩ := signal_curve he.1.continuous he.2.1 a
  exact ⟨F,hF,hF.bias_bound (hF.drift hG hH hl) (hq a).2.2⟩

theorem bounded_iff (hp : 0 < ε) (S : Set (FieldVec 2)) (T : Set ℝ) :
    Recovers (bounded ε) S T ↔ RelativeSites S ∧ Dense T :=
  ⟨fun h => ⟨h.sites hp,((precise_iff S T).mp (h.precise hp)).2⟩,
    fun h => (h.1.recovers h.2).bound ε⟩

theorem relative_iff (S : Set (FieldVec 2)) (T : Set ℝ) :
    Recovers relative S T ↔ RelativeSites S ∧ Dense T :=
  ⟨fun h => (bounded_iff zero_lt_one S T).mp (h.bound 1),fun h => h.1.recovers h.2⟩

end Gravity.Plane.Timing
end

/-!
The arrays with five entries admitting a relative timing error are
exactly the cocircular ones. The dot product specifies the Euclidean
circle independently of the default norm on a function space.
-/
noncomputable section
namespace Gravity.Plane.Timing
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a d ε : ℝ} {M : Mat 2} {S : Set (FieldVec 2)} {T : Set ℝ}

def Cocircular (S : Set (FieldVec 2)) : Prop :=
  ∃ x : FieldVec 2, ∃ d : ℝ, 0 ≤ d ∧ ∀ z ∈ S, (z-x) ⬝ᵥ (z-x) = d

theorem cocircular_iff (S : Set (FieldVec 2)) :
    Cocircular S ↔ VanishesModuloAffine S 1 := by
  constructor
  · rintro ⟨x,d,_,hd⟩
    refine ⟨d - x ⬝ᵥ x,(2:ℝ) • x,fun z hz => ?_⟩
    have hh := hd z hz
    rw [one_mulVec]
    simp [dotProduct,Fin.sum_univ_two] at hh ⊢
    linarith
  rintro ⟨k,v,hv⟩
  rcases S.eq_empty_or_nonempty with h|⟨z,hz⟩
  · exact ⟨0,0,le_rfl,by simp [h]⟩
  let c := (1/2:ℝ) • v
  refine ⟨c,(z-c) ⬝ᵥ (z-c),self_nonneg _,fun y hy => ?_⟩
  have hh := hv z hz
  have he := hv y hy
  rw [one_mulVec] at hh he
  simp [c,dotProduct,Fin.sum_univ_two] at hh he ⊢
  linarith

def chord (x v z : FieldVec 2) : ℝ :=
  (v 0 * (z-x) 1 - v 1 * (z-x) 0) / ((z-x) ⬝ᵥ (z-x))

def turn (v : FieldVec 2) : FieldVec 2 := ![-v 1,v 0]

theorem chord_equation (x v z : FieldVec 2) (hne : z ≠ x)
    (hc : (z-x) ⬝ᵥ (z-x) = (z-x) ⬝ᵥ v) :
    (1+(chord x v z)^2) • (z-x) = v + chord x v z • turn v := by
  let y := z-x
  have hy : y ≠ 0 := sub_ne_zero.mpr hne
  have hp : y ⬝ᵥ y ≠ 0 := (mt dotProduct_self_eq_zero.mp hy)
  let t := chord x v z
  change y ⬝ᵥ y = y ⬝ᵥ v at hc
  have eq : v = y - t • turn y := by
    have ht : t * (y ⬝ᵥ y) = v 0 * y 1 - v 1 * y 0 := div_mul_cancel₀ _ hp
    ext i
    apply mul_right_cancel₀ hp
    simp [dotProduct,Fin.sum_univ_two] at hc ht
    fin_cases i
    · change v 0 * (y ⬝ᵥ y) = (y 0 - t * -y 1) * (y ⬝ᵥ y)
      simp only [dotProduct,Fin.sum_univ_two]
      linear_combination -(y 0)*hc - (y 1)*ht
    · change v 1 * (y ⬝ᵥ y) = (y 1 - t * y 0) * (y ⬝ᵥ y)
      simp only [dotProduct,Fin.sum_univ_two]
      linear_combination -(y 1)*hc + (y 0)*ht
  suffices ∀ w : FieldVec 2, w = y - t • turn y →
      (1+t^2) • y = w + t • turn w from this v eq
  rintro _ rfl
  ext i
  fin_cases i
  · change (1+t^2)*y 0 = (y 0 - t * -y 1) + t * -(y 1 - t * y 0)
    ring
  · change (1+t^2)*y 1 = (y 1 - t * y 0) + t * (y 0 - t * -y 1)
    ring

open Polynomial in
theorem cubic_four {α : Type*} [Fintype α] {t : α → ℝ} (hi : Function.Injective t)
    (hc : Fintype.card α = 4) (A B l r : ℝ)
    (h : ∀ i, A + 2*t i*B - (t i)^2*A = (1+(t i)^2)*(l+t i*r)) :
    A = 0 ∧ B = 0 := by
  let p : Polynomial ℝ := C A + C (2*B)*X - X^2*C A - (1+X^2)*(C l+X*C r)
  have he (s : ℝ) : p.eval s = A+2*s*B-s^2*A-(1+s^2)*(l+s*r) := by
    simp [p]
    ring
  have hd : p.natDegree ≤ 3 := by unfold p; compute_degree!
  have hp : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hi
    (fun i => by rw [he,h i,sub_self]) (by omega)
  have hh (s : ℝ) : A+2*s*B-s^2*A-(1+s^2)*(l+s*r) = 0 := by
    rw [← he,hp,eval_zero]
  constructor <;> linarith [hh 0,hh 1,hh (-1),hh 2]

def cosineTerm (M : Mat 2) (v : FieldVec 2) : ℝ :=
  (v 0 ^ 2 - v 1 ^ 2) * M 0 0 + 2 * v 0 * v 1 * M 0 1

def sineTerm (M : Mat 2) (v : FieldVec 2) : ℝ :=
  -2 * v 0 * v 1 * M 0 0 + (v 0 ^ 2 - v 1 ^ 2) * M 0 1

theorem terms_zero (hs : M.IsSymm) (hz : M.trace = 0) {v : FieldVec 2}
    (hv : v ≠ 0) (hh : cosineTerm M v = 0 ∧ sineTerm M v = 0) : M = 0 := by
  have hp : (v 0 ^ 2 + v 1 ^ 2)^2 ≠ 0 := by
    apply pow_ne_zero
    simpa [dotProduct,Fin.sum_univ_two,pow_two] using (mt dotProduct_self_eq_zero.mp hv)
  obtain ⟨ha,hb⟩ := hh
  unfold cosineTerm at ha
  unfold sineTerm at hb
  have e₀ : M 0 0 = 0 := by
    apply (mul_eq_zero.mp (show (v 0 ^ 2 + v 1 ^ 2)^2*M 0 0 = 0 by
      linear_combination (v 0^2 - v 1^2)*ha - (2*v 0*v 1)*hb)).resolve_left hp
  have e₁ : M 0 1 = 0 := by
    apply (mul_eq_zero.mp (show (v 0 ^ 2 + v 1 ^ 2)^2*M 0 1 = 0 by
      linear_combination (2*v 0*v 1)*ha + (v 0^2 - v 1^2)*hb)).resolve_left hp
  obtain ⟨h₁,h₂⟩ := trace_entries hs hz
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,e₀,e₁]

theorem chord_quadratic (hs : M.IsSymm) (hz : M.trace = 0)
    (v r y : FieldVec 2) (t : ℝ) (he : (1+t^2) • y = v + t • turn v)
    (hq : y ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ r) :
    cosineTerm M v + 2*t*sineTerm M v - t^2*cosineTerm M v =
      (1+t^2)*(v ⬝ᵥ r + t * (turn v ⬝ᵥ r)) := by
  have hn : (v+t • turn v) ⬝ᵥ (M *ᵥ (v+t • turn v)) =
      (1+t^2)*((v+t • turn v) ⬝ᵥ r) := by
    rw [← he,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_dotProduct,hq,smul_eq_mul]
  have hr : (v+t • turn v) ⬝ᵥ r = v ⬝ᵥ r + t * (turn v ⬝ᵥ r) := by
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [← hr,← hn]
  obtain ⟨h₁,h₂⟩ := trace_entries hs hz
  simp [cosineTerm,sineTerm,turn,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h₁,h₂]
  ring

theorem circle_harmonic (hc : Cocircular S) (h5 : 5 ≤ S.encard) : HarmonicSites S := by
  classical
  obtain ⟨k,u,hu⟩ := (cocircular_iff S).mp hc
  obtain ⟨x,hx⟩ := Set.encard_pos.mp (lt_of_lt_of_le (by norm_num) h5)
  let v : FieldVec 2 := u - (2:ℝ) • x
  have he (z : FieldVec 2) (hz : z ∈ S) : (z-x) ⬝ᵥ (z-x) = (z-x) ⬝ᵥ v := by
    have hz' := hu z hz
    have hx' := hu x hx
    rw [one_mulVec] at hx' hz'
    simp [v,dotProduct,Fin.sum_univ_two] at hx' hz' ⊢
    linarith
  have h4 : 4 ≤ (S \ {x}).encard := by
    rw [encard_sdiff_singleton_of_mem hx]
    exact le_trans (show (4:ENat) ≤ 5 - 1 by decide) (tsub_le_tsub_right h5 1)
  obtain ⟨U,hU,hcU⟩ := exists_subset_encard_eq h4
  have hu' : U.Finite := encard_lt_top_iff.mp (by rw [hcU]; exact ENat.natCast_lt_top 4)
  let := hu'.fintype
  have hu4 : Fintype.card ↥U = 4 := by
    rw [Set.encard,ENat.card_eq_coe_fintype_card] at hcU
    exact_mod_cast hcU
  have hv : v ≠ 0 := by
    obtain ⟨y,hy⟩ := Set.encard_pos.mp (show 0 < U.encard by rw [hcU]; norm_num)
    obtain ⟨hz,hn⟩ := hU hy
    intro h
    have hh := he y hz
    rw [h,dotProduct_zero] at hh
    exact (sub_ne_zero.mpr (show y ≠ x from hn)) (dotProduct_self_eq_zero.mp hh)
  let t (i : ↥U) := chord x v i
  have ht (i : ↥U) : (1+t i ^2) • (i.val-x) = v + t i • turn v :=
    chord_equation _ _ _ (hU i.property).2 (he i (hU i.property).1)
  have hi : Function.Injective t := by
    intro i j hij
    have hh := ht i
    rw [hij,← ht j] at hh
    exact Subtype.ext (sub_left_inj.mp (smul_right_injective _ (by positivity : 1 + t j ^2 ≠ 0) hh))
  rintro M hs hz ⟨l,r,hr⟩
  let w := r - (2:ℝ) • (M *ᵥ x)
  apply terms_zero hs hz hv
  apply cubic_four hi hu4 _ _ (v ⬝ᵥ w) (turn v ⬝ᵥ w)
  intro i
  apply chord_quadratic hs hz v w _ _ (ht i)
  have hx' := hr x hx
  have hy' := hr i (hU i.property).1
  simp [w,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hs.apply 0 1] at hx' hy' ⊢
  linarith

end Gravity.Plane.Timing
end

/-!
Sharp four-regime classification for exact binary reception
records. A common affine phase and vertical calibration are still
known on the emission side.
-/
noncomputable section
namespace Gravity.Plane.Timing
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a d ε : ℝ} {M : Mat 2} {S : Set (FieldVec 2)} {T : Set ℝ}

theorem relative_geometry (S : Set (FieldVec 2)) :
    RelativeSites S ↔ QuadraticSites S ∨ (Cocircular S ∧ 5 ≤ S.encard) := by
  apply or_congr_right
  exact ⟨fun h => ⟨(cocircular_iff S).mpr h.2,h.1.minimum⟩,
    fun h => ⟨circle_harmonic h.1 h.2,(cocircular_iff S).mp h.1⟩⟩

theorem clock_precision (hp : 0 < ε) (S : Set (FieldVec 2)) (T : Set ℝ) :
    (Recovers (bias 0) S T ↔ HarmonicSites S ∧ Dense T) ∧
    (Recovers (bounded ε) S T ↔
      (QuadraticSites S ∨ (Cocircular S ∧ 5 ≤ S.encard)) ∧ Dense T) ∧
    (Recovers relative S T ↔
      (QuadraticSites S ∨ (Cocircular S ∧ 5 ≤ S.encard)) ∧ Dense T) ∧
    (AsyncRecovery S T ↔ QuadraticSites S ∧ Dense T) :=
  ⟨precise_iff S T,(bounded_iff hp S T).trans (and_congr_left' (relative_geometry S)),
    (relative_iff S T).trans (and_congr_left' (relative_geometry S)),(asynchronous_iff S T).1⟩

theorem five_iff (hp : 0 < ε) (ht : Dense T) (h5 : S.encard = 5) :
    (Recovers (bounded ε) S T ↔ Cocircular S) ∧
    (Recovers relative S T ↔ Cocircular S) ∧ ¬ AsyncRecovery S T := by
  have hn : ¬ QuadraticSites S := by
    intro h
    have hh := h.minimum
    rw [h5] at hh
    norm_num [Nat.choose] at hh
  obtain ⟨_,h₁,h₂,h₃⟩ := clock_precision hp S T
  simp [h₁,h₂,h₃,ht,hn,h5]

def roundSites : Set (FieldVec 2) :=
  {![0,0],![1,0],![-1/5,3/5],![0,1],![1,1]}

theorem round_harmonic : HarmonicSites roundSites := by
  rintro M hs hz ⟨k,r,h⟩
  obtain ⟨h₀,h₁⟩ := trace_entries hs hz
  have e₀ := h ![0,0] (by simp [roundSites])
  have e₁ := h ![1,0] (by simp [roundSites])
  have e₂ := h ![-1/5,3/5] (by simp [roundSites])
  have e₃ := h ![0,1] (by simp [roundSites])
  have e₄ := h ![1,1] (by simp [roundSites])
  norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_two] at e₀ e₁ e₂ e₃ e₄
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

theorem round_count : roundSites.encard = 5 := by
  refine le_antisymm ?_ round_harmonic.minimum
  unfold roundSites
  calc
    _ ≤ _ := encard_insert_le _ _
    _ ≤ _ := add_le_add_left (encard_insert_le _ _) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1) 1
    _ = _ := by rw [encard_singleton]; norm_num

theorem round_circle : Cocircular roundSites := by
  refine (cocircular_iff _).mpr ⟨0,![1,1],?_⟩
  intro z hz
  simp only [roundSites,mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with h|h|h|h|h <;> subst z <;> norm_num [dotProduct,Fin.sum_univ_two]

theorem five_nonround : ¬ Cocircular fiveSites := by
  intro hh
  obtain ⟨k,v,h⟩ := (cocircular_iff _).mp hh
  have e₀ := h ![0,0] (by simp [fiveSites])
  have e₁ := h ![1,0] (by simp [fiveSites])
  have e₂ := h ![-1,0] (by simp [fiveSites])
  norm_num [dotProduct,Fin.sum_univ_two] at e₀ e₁ e₂
  linarith

theorem clock_examples (hp : 0 < ε) (ht : Dense T) :
    roundSites.encard = 5 ∧ Recovers relative roundSites T ∧
    ¬ AsyncRecovery roundSites T ∧
    fiveSites.encard = 5 ∧ Recovers (bias 0) fiveSites T ∧
    ¬ Recovers (bounded ε) fiveSites T ∧
    ∀ S, Recovers relative S T → 5 ≤ S.encard :=
  ⟨round_count,(five_iff hp ht round_count).2.1.mpr round_circle,
    (five_iff hp ht round_count).2.2,five_count,(precise_iff _ _).mpr ⟨five_harmonic,ht⟩,
    fun h => five_nonround ((five_iff hp ht five_count).1.mp h),
    fun _ h => ((precise_iff _ _).mp ((h.bound ε).precise hp)).1.minimum⟩

end Gravity.Plane.Timing
end
