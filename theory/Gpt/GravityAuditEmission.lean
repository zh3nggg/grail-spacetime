import Gpt.GravityLaunchRicci

/-!
Test the radiation density alone. Under deficient transverse sampling
even the entire Weyl tensor can be fixed in advance while arbitrary
nonnegative smooth radiation profiles give the same unclocked catalogues.
The reflection and lag calculations below generalize those in this
project's GravityLaunchVacuum to arbitrary additional scalar tides.
No assumption of disconjugacy is used.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b κ : ℝ} {M A P : Mat 2} {D E G : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {f q r : ℝ → ℝ} {L : Mat 2 →ₗ[ℝ] ℝ}

def biased (P : Mat 2) (f q : ℝ → ℝ) (t : ℝ) : Mat 2 :=
  f t • P + q t • (1 : Mat 2)

theorem biased_symm (hs : P.IsSymm) (f q : ℝ → ℝ) (t : ℝ) :
    (biased P f q t).IsSymm := by
  rw [biased,Matrix.IsSymm,transpose_add,transpose_smul,transpose_smul,hs.eq,transpose_one]

theorem biased_cont (P : Mat 2) (hf : Continuous f) (hq : Continuous q) :
    Continuous (biased P f q) :=
  (hf.smul continuous_const).add (hq.smul continuous_const)

/-- An arbitrary scalar addition commutes with the reflection preserving P. -/
theorem biased_commutes (f q : ℝ → ℝ) (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    (ha : A.IsSymm) (hf : ∀ z, flight (Reach (g (biased M f q))) a b z 0 = z ⬝ᵥ (A *ᵥ z)) :
    A * M = M * A := by
  obtain ⟨c,hc,hu⟩ := trace_reflection hs hz hn
  let Q := c • M
  have he : inFrame Q (biased M f q) = biased M f q := by
    funext t
    have hh : biased M f q t * Q = Q * biased M f q t := by
      unfold biased Q
      simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
      simp only [smul_smul,mul_comm c]
    rw [inFrame,Matrix.mul_assoc,hh,← Matrix.mul_assoc,
      show Qᵀ * Q = 1 from hu,one_mul]
  have hi : A = Qᵀ * A * Q := by
    refine symmetric_ext ha (inFrame_symm (E := fun _ => A) (fun _ => ha) Q a) ?_
    intro z
    have hh := rotated_flight (D := biased M f q) (biased_symm hs f q) (Q := Q) hu a b z
    rw [he,hf,hf] at hh
    rw [inFrame_dot]
    exact hh
  have hr : Q * A = A * Q := by
    calc
      _ = Q * (Qᵀ * A * Q) := congrArg (fun N => Q * N) hi
      _ = _ := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show Q * Qᵀ = 1 from mul_eq_one_comm.mp hu,
          one_mul]
  unfold Q at hr
  rw [Matrix.smul_mul,Matrix.mul_smul] at hr
  exact smul_right_injective _ hc hr.symm

theorem Signal.aligned_biased (hp : Signal (biased P f q) a b A)
    (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0) : PolarSpan P A := by
  let W := (1/2:ℝ) • A
  have hw : W.IsSymm := by rw [Matrix.IsSymm,transpose_smul,hp.1.eq]
  have hx : ∀ z, flight (Reach (g (biased P f q))) a b z 0 = z ⬝ᵥ (W *ᵥ z) := by
    intro z
    unfold W
    rw [hp.2.1,smul_mulVec,dotProduct_smul,smul_eq_mul]
    ring
  obtain ⟨k,he⟩ := trace_alignment hs hz hn hw (biased_commutes f q hs hz hn hw hx)
  refine ⟨k,?_⟩
  rw [← he,freePart_apply,halfTrace_apply,trace_fin_two]
  have h₀ : A 1 0 = A 0 1 := hp.1.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarter,W,Matrix.mul_apply,Function.swap,Fin.sum_univ_two,h₀] <;> ring

theorem SignalCurve.linear_lag (h : SignalCurve D a G)
    (hl : L 1 = 1 ∨ (L 1 = 0 ∧ L (D a) < 0)) : ShortScale a (scaledLag L G) := by
  have ht := time_right a
  have hc := L.continuous_of_finiteDimensional
  have hi := (hc.tendsto _).comp h.2.1
  have ha (t : ℝ) (ht : a < t) : ContinuousAt (fun t => L (G t)) t :=
    hc.continuousAt.comp (h.1.continuousAt (isOpen_Ioi.mem_nhds ht))
  rcases hl with hL|⟨hL,hP⟩
  · have hh : Tendsto (fun t => (t-a) * L (G t)) (𝓝[>] a) (𝓝 1) := by
      have hh := ((ht.pow 2).mul hi).const_add 1
      rw [show (0:ℝ)^2 = 0 by norm_num,zero_mul,add_zero] at hh
      apply hh.congr'
      filter_upwards [self_mem_nhdsWithin] with t hs
      have h₀ := (sub_pos.mpr (show a < t from hs)).ne'
      change 1 + (t-a)^2 * L (regularPart a G t) = (t-a) * L (G t)
      conv_rhs => rw [regular_decomposition G hs]
      rw [map_add,map_smul,map_smul,hL,smul_eq_mul,smul_eq_mul,mul_one]
      field_simp
    rw [show scaledLag L G = fun t => (L (G t))⁻¹ by funext t; simp [scaledLag,hL]]
    constructor
    · have hq := ht.div hh one_ne_zero
      rw [zero_div] at hq
      apply hq.congr'
      filter_upwards [self_mem_nhdsWithin] with t hs
      have h₀ := (sub_pos.mpr (show a < t from hs)).ne'
      change (t-a) / ((t-a) * L (G t)) = (L (G t))⁻¹
      simp only [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ h₀,one_mul]
    filter_upwards [self_mem_nhdsWithin,hh.eventually (lt_mem_nhds zero_lt_one)] with t hs hv
    have hu : 0 < L (G t) :=
      pos_of_mul_pos_right (show 0 < (t-a)*L (G t) from hv) (sub_pos.mpr (show a < t from hs)).le
    exact ⟨inv_pos.mpr hu,(ha t hs).inv₀ hu.ne'⟩
  have h₀ : 0 < L ((-(1/3):ℝ) • D a) := by
    rw [map_smul,smul_eq_mul]
    exact mul_pos_of_neg_of_neg (by norm_num) hP
  have he (t : ℝ) (hs : a < t) : L (G t) = (t-a) * L (regularPart a G t) := by
    conv_lhs => rw [regular_decomposition G hs]
    rw [map_add,map_smul,map_smul,hL,smul_zero,zero_add,smul_eq_mul]
  rw [show scaledLag L G = fun t => L (G t) by funext t; simp [scaledLag,hL]]
  constructor
  · have hq := ht.mul hi
    rw [zero_mul] at hq
    exact hq.congr' (eventually_mem_nhdsWithin.mono fun t hs => (he t hs).symm)
  filter_upwards [self_mem_nhdsWithin,hi.eventually
    (lt_mem_nhds h₀)] with t hs hv
  refine ⟨?_,ha t hs⟩
  rw [he t hs]
  exact mul_pos (sub_pos.mpr (show a < t from hs)) hv

theorem SignalCurve.lag_biased (h : SignalCurve (biased P f q) a G)
    (hl : LagScale P L) (hp : L 1 = 1 ∨ 0 < f a) : ShortScale a (scaledLag L G) := by
  apply h.linear_lag
  rcases hl with hl|⟨h₀,h₁⟩
  · exact Or.inl hl
  refine Or.inr ⟨h₀,?_⟩
  have ht := hp.resolve_left (by rw [h₀]; norm_num)
  rw [biased,map_add,map_smul,map_smul,h₀,h₁,smul_zero,add_zero,smul_eq_mul]
  linarith

theorem Shadow.covers_biased {g : ℝ → ℝ} (h : Shadow S P L)
    (hf : Continuous f) (hg : Continuous g) (hq : Continuous q) (hr : Continuous r)
    (hp : L 1 = 1 ∨ (0 < f a ∧ 0 < g a)) :
    CoversShort (biased P f q) (biased P g r) S a := by
  obtain ⟨hs,hz,hn,hl,hh⟩ := h
  obtain ⟨G,hG⟩ := signal_curve (biased_cont P hf hq) (biased_symm hs f q) a
  obtain ⟨H,hH⟩ := signal_curve (biased_cont P hg hr) (biased_symm hs g r) a
  intro U hU
  have hw := (hG.lag_biased hl (hp.imp_right And.left)).hit
    (hH.lag_biased hl (hp.imp_right And.right)) (inter_mem hU hH.2.2)
  filter_upwards [hG.2.2,hw] with b hb hx
  obtain ⟨c,hc,he⟩ := hx
  have hc' : Signal (biased P g r) a c (H c) := hc.2
  refine ⟨c,hc.1,hb.catalogue hc' (hh _
    ((hb.aligned_biased hs hz hn).sub (hc'.aligned_biased hs hz hn)) ?_)⟩
  rw [map_sub,scaledLag_equal he,sub_self]

#print axioms Signal.aligned_biased
#print axioms SignalCurve.lag_biased
#print axioms Shadow.covers_biased

/-! Deficient sites hide entire profiles of pure radiation. The common
nonzero Weyl coefficient depends on the sites and is fixed before the
two radiation profiles are chosen. -/

def emitter (κ : ℝ) (P : Mat 2) (ρ : ℝ → ℝ) :=
  biased P (fun _ => 1) (fun t => κ * ρ t / 2)

theorem emitter_free (hz : P.trace = 0) (κ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    freePart (emitter κ P ρ t) = P := by
  have he : freePart P = P := by simp [freePart_apply,halfTrace_apply,hz]
  simp [emitter,biased,map_smul,he]

theorem emitter_trace (hz : P.trace = 0) (κ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    (emitter κ P ρ t).trace = κ * ρ t := by
  rw [emitter,biased,trace_add,trace_smul,trace_smul,hz,smul_zero]
  norm_num [trace_fin_two]

theorem emitter_energy (hk : 0 < κ) (hs : P.IsSymm) (hz : P.trace = 0)
    {ρ : ℝ → ℝ} (hc : ContDiff ℝ ∞ ρ) (hr : ∀ t, 0 ≤ ρ t) :
    EnergySolution κ (emitter κ P ρ) (radiation ρ) := by
  have hu : ContDiff ℝ ∞ (fun t => κ * ρ t / 2) := (contDiff_const.mul hc).div_const _
  have hd : RegularTide ∞ (emitter κ P ρ) :=
    ⟨((contDiff_const (c := (1:ℝ))).smul (contDiff_const (c := P))).add
      (hu.smul (contDiff_const (c := (1 : Mat 2)))),biased_symm hs _ _⟩
  obtain ⟨A,hA⟩ := hd.energy (fun t => by
    rw [emitter_trace hz]; exact mul_nonneg hk.le (hr t)) hk
  have he : A = radiation ρ := by
    rw [(hA.geometry hk).2.2.2.2.1]
    simp only [emitter_trace hz,mul_div_cancel_left₀ _ hk.ne']
  rwa [← he]

theorem Shadow.emitter_pair (h : Shadow S P L) (hk : 0 < κ)
    {ρ σ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hσ : ContDiff ℝ ∞ σ)
    (hp : ∀ t, 0 ≤ ρ t) (hq : ∀ t, 0 ≤ σ t) :
    EnergySolution κ (emitter κ P ρ) (radiation ρ) ∧
    EnergySolution κ (emitter κ P σ) (radiation σ) ∧
    (∀ p i j k l,
      weyl4 (g (emitter κ P ρ)) (inverse (emitter κ P ρ)) p i j k l = covPattern P i j k l ∧
      weyl4 (g (emitter κ P σ)) (inverse (emitter κ P σ)) p i j k l = covPattern P i j k l) ∧
    ∀ a, CoversShort (emitter κ P ρ) (emitter κ P σ) S a ∧
      CoversShort (emitter κ P σ) (emitter κ P ρ) S a := by
  have hd := emitter_energy hk h.1 h.2.1 hρ hp
  have he := emitter_energy hk h.1 h.2.1 hσ hq
  have hc : Continuous (fun t => κ * ρ t / 2) := (continuous_const.mul hρ.continuous).div_const _
  have hh : Continuous (fun t => κ * σ t / 2) := (continuous_const.mul hσ.continuous).div_const _
  refine ⟨hd,he,?_,fun a => ?_⟩
  · intro p i j k l
    rw [weyl_profile hd.tide,weyl_profile he.tide,emitter_free h.2.1,emitter_free h.2.1]
    exact ⟨rfl,rfl⟩
  exact ⟨h.covers_biased continuous_const continuous_const hc hh (Or.inr ⟨one_pos,one_pos⟩),
    h.covers_biased continuous_const continuous_const hh hc (Or.inr ⟨one_pos,one_pos⟩)⟩

theorem hidden_emissions (hs : ¬ QuadraticSites S) (hk : 0 < κ) :
    ∃ P : Mat 2, P.IsSymm ∧ P.trace = 0 ∧ P ≠ 0 ∧
    ∀ ρ σ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ σ → (∀ t, 0 ≤ ρ t) → (∀ t, 0 ≤ σ t) →
    EnergySolution κ (emitter κ P ρ) (radiation ρ) ∧
    EnergySolution κ (emitter κ P σ) (radiation σ) ∧
    (∀ p i j k l,
      weyl4 (g (emitter κ P ρ)) (inverse (emitter κ P ρ)) p i j k l = covPattern P i j k l ∧
      weyl4 (g (emitter κ P σ)) (inverse (emitter κ P σ)) p i j k l = covPattern P i j k l) ∧
    ∀ a, CoversShort (emitter κ P ρ) (emitter κ P σ) S a ∧
      CoversShort (emitter κ P σ) (emitter κ P ρ) S a := by
  obtain ⟨P,L,h⟩ := quadratic_shadow hs
  exact ⟨P,h.1,h.2.1,h.2.2.1,fun _ _ => h.emitter_pair hk⟩

/-! Pointwise and uniform identification. The requested answer contains
only the single density on the central null ray. -/

variable {U Z : MetricField 2}

def ReadsEmission (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ)
    (D : ℝ → Mat 2) (U : MetricField 2) : Prop :=
  ∀ E Z, EnergySolution κ E Z →
    (∀ a ∈ T, Asynchronous D E S a) → ∀ t, U (axis 2 t) u u = Z (axis 2 t) u u

def ReadsCatalogueEmission (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ)
    (D : ℝ → Mat 2) (U : MetricField 2) : Prop :=
  ∀ E Z, EnergySolution κ E Z →
    (∀ a ∈ T, CoversShort D E S a ∧ CoversShort E D S a) →
      ∀ t, U (axis 2 t) u u = Z (axis 2 t) u u

theorem ReadsEmission.catalogue (h : ReadsEmission κ S T D U) :
    ReadsCatalogueEmission κ S T D U :=
  fun _ _ he hh => h _ _ he fun a ha => (hh a ha).1.asynchronous

theorem IdentifiesSource.emission (h : IdentifiesSource κ S T D U) :
    ReadsEmission κ S T D U := by
  intro E Z he hh t
  rw [(h E Z he hh).2]

theorem ReadsCatalogueEmission.dense (h : ReadsCatalogueEmission κ S T D U)
    (hd : EnergySolution κ D U) (hk : 0 < κ) :
    Dense T ∧ Dense (WeylActive D) := by
  have hi (x : ℝ) : x ∈ closure T ∧ x ∈ closure (WeylActive D) := by
    by_contra hn
    obtain ⟨E,Z,_,he,_,_,_,_,_,hv,hh⟩ := hidden_energy hd hk one_pos (not_and_or.mp hn)
    linarith only [hv,h E Z he (hh S) x]
  exact ⟨fun x => (hi x).1,fun x => (hi x).2⟩

theorem emission_sampling_iff (hd : EnergySolution κ D U) (hk : 0 < κ)
    (hq : QuadraticSites S) (T : Set ℝ) :
    (ReadsEmission κ S T D U ↔ Dense T ∧ Dense (WeylActive D)) ∧
    (ReadsCatalogueEmission κ S T D U ↔ Dense T ∧ Dense (WeylActive D)) :=
  ⟨⟨fun h => h.catalogue.dense hd hk,fun h => (energy_recovery hd hk hq h.1 h.2).emission⟩,
    ⟨fun h => h.dense hd hk,fun h => (energy_recovery hd hk hq h.1 h.2).emission.catalogue⟩⟩

#print axioms hidden_emissions
#print axioms emission_sampling_iff

/-- Only the central density, for arbitrary Weyl-active targets. -/
def EmissionArray (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D U, EnergySolution κ D U → Dense (WeylActive D) → ReadsEmission κ S T D U

/-- A weaker identification task. Both radiation densities are everywhere
positive and the same nonzero, constant Weyl coefficient is supplied for
both models. The data include two-way short-window catalogues. -/
def KnownWeylTest (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ (P : Mat 2) D E U Z, P ≠ 0 → EnergySolution κ D U → EnergySolution κ E Z →
    (∀ t, freePart (D t) = P ∧ freePart (E t) = P) →
    (∀ p, 0 < U p u u ∧ 0 < Z p u u) →
    (∀ a ∈ T, CoversShort D E S a ∧ CoversShort E D S a) →
    ∀ t, U (axis 2 t) u u = Z (axis 2 t) u u

theorem EmissionArray.known (h : EmissionArray κ S T) : KnownWeylTest κ S T := by
  intro P D E U Z hn hd he hw _ hh
  have ha : Dense (WeylActive D) := by
    rw [weyl_active_eq hd.tide]
    intro t
    apply subset_closure
    change freePart (D t) ≠ 0
    rwa [(hw t).1]
  exact (h D U hd ha).catalogue E Z he hh

theorem KnownWeylTest.quadratic (h : KnownWeylTest κ S T) (hk : 0 < κ) :
    QuadraticSites S := by
  by_contra hn
  obtain ⟨P,_,hz,hp,hhide⟩ := hidden_emissions hn hk
  obtain ⟨hd,he,_,hh⟩ := hhide (fun _ => 1) (fun _ => 2)
    contDiff_const contDiff_const (by intro; norm_num) (by intro; norm_num)
  have heq := h P _ _ _ _ hp hd he
    (fun t => ⟨emitter_free hz _ _ t,emitter_free hz _ _ t⟩)
    (fun p => by norm_num [radiation]) (fun a _ => hh a) 0
  norm_num [radiation] at heq

theorem KnownWeylTest.dense (h : KnownWeylTest κ S T) (hk : 0 < κ) : Dense T := by
  let P : Mat 2 := !![1,0;0,-1]
  have hs : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : P.trace = 0 := by norm_num [P,trace_fin_two]
  have hn : P ≠ 0 := by
    intro he
    have hh := congrArg (fun A => A 0 0) he
    norm_num [P] at hh
  have hd := emitter_energy hk hs hz (ρ := fun _ => 1) contDiff_const (fun _ => zero_le_one)
  intro x
  by_contra hx
  obtain ⟨E,Z,_,he,_,_,_,hw,hp,h₀,hh⟩ :=
    hidden_energy (T := T) (x := x) hd hk one_pos (Or.inl hx)
  have ha (t : ℝ) : freePart (E t) = P := by
    have hi : freePart (emitter κ P (fun _ => 1) t) = freePart (E t) := by
      ext i j
      have hv := hw (axis 2 t) (w i) u (w j) u
      rw [weyl_profile hd.tide,weyl_profile he.tide,axis_u] at hv
      exact hv
    exact hi.symm.trans (emitter_free hz _ _ _)
  have h₁ (p : Point 2) := (hp p).1
  have heq := h P _ _ _ _ hn hd he (fun t => ⟨emitter_free hz _ _ t,ha t⟩)
    (fun p => ⟨one_pos,one_pos.trans_le (h₁ p)⟩) (hh S) x
  linarith only [h₀,heq]

theorem emission_array_iff (hk : 0 < κ) (S : Set (FieldVec 2)) (T : Set ℝ) :
    (EmissionArray κ S T ↔ QuadraticSites S ∧ Dense T) ∧
    (KnownWeylTest κ S T ↔ QuadraticSites S ∧ Dense T) := by
  have h (h₀ : QuadraticSites S ∧ Dense T) : EmissionArray κ S T :=
    fun _ _ hd hw => (energy_recovery hd hk h₀.1 h₀.2 hw).emission
  exact ⟨⟨fun g => ⟨g.known.quadratic hk,g.known.dense hk⟩,h⟩,
    ⟨fun g => ⟨g.quadratic hk,g.dense hk⟩,fun h₀ => (h h₀).known⟩⟩

theorem emission_array_optimum (hk : 0 < κ) (ht : Dense T) :
    (sumSites 2).encard = 6 ∧ EmissionArray κ (sumSites 2) T ∧
      ∀ S, KnownWeylTest κ S T → 6 ≤ S.encard := by
  refine ⟨(asynchronous_optimum ht).1,
    (emission_array_iff hk _ _).1.mpr ⟨sum_quadratic 2,ht⟩,fun _ h => ?_⟩
  simpa [Nat.choose] using (h.quadratic hk).minimum

#print axioms KnownWeylTest.quadratic
#print axioms KnownWeylTest.dense
#print axioms emission_array_iff
#print axioms emission_array_optimum

end Gravity.Plane

