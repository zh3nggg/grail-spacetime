import Gpt.GravityLaunchGauge

/-!
Two-sided errors in causal cuts and in receiver phase. Each source
line has a fixed error multiplier β. A query returning true on one
side must return true on the other after lowering the emission
coordinate by at most the allowed error. No choice of coordinates
or algebraic error in the Jacobi matrix is supplied to the observer.
-/
noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

def Weights (S : Set (FieldVec 2)) (β : FieldVec 2 → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ z ∈ S, z ⬝ᵥ z ≤ K * β z

def Aligned (β : FieldVec 2 → ℝ) (d : ℝ) (D E : Tide) (S : Set (FieldVec 2))
    (a b c : ℝ) (p q : Receiver 2) : Prop :=
  ∀ z ∈ S, ∀ r : ℝ,
    (Reach (g D) (co a r z) (co b p.2 p.1) →
      Reach (g E) (co a (r - d * β z) z) (co c q.2 q.1)) ∧
    (Reach (g E) (co a r z) (co c q.2 q.1) →
      Reach (g D) (co a (r - d * β z) z) (co b p.2 p.1))

def Shared (β : FieldVec 2 → ℝ) (d : ℝ) (D E : Tide) (S : Set (FieldVec 2))
    (a b c : ℝ) : Prop :=
  ∃ p q, Aligned β d D E S a b c p q

def Directory (β : FieldVec 2 → ℝ) (d : ℝ) (D E : Tide) (S : Set (FieldVec 2))
    (a b c : ℝ) : Prop :=
  ∃ U : Receiver 2 ≃ Receiver 2, ∀ p, Aligned β d D E S a b c p (U p)

def AllWindows (β : FieldVec 2 → ℝ) (w δ : Allowance) (D E : Tide)
    (S : Set (FieldVec 2)) (a : ℝ) : Prop :=
  ∀ U ∈ 𝓝[>] a, ∀ᶠ b in 𝓝[>] a, ∃ c ∈ U,
    Directory β (δ a (b-a)) D E S a b c ∧ |c-b| ≤ w a (b-a)

def Compares (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance) (D E : Tide)
    (S : Set (FieldVec 2)) (a : ℝ) : Prop :=
  match m with
  | .weak => ∃ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a),
      Shared β (δ a (p.1-a)) D E S a p.1 p.2 ∧ |p.2-p.1| ≤ w a (p.1-a)
  | .full => AllWindows β w δ D E S a ∧ AllWindows β w δ E D S a

def Same (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance) (D E : Tide)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ a ∈ T, Compares m β w δ D E S a

def Determines (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, Continuous D → (∀ t, (D t).IsSymm) →
    Continuous E → (∀ t, (E t).IsSymm) → Same m β w δ D E S T → D = E

def DeterminesSource (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance) (κ : ℝ)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Same m β w δ D E S T → D = E ∧ A = B

def DeterminesVacuum (m : Mode) (β : FieldVec 2 → ℝ) (w δ : Allowance)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E → Same m β w δ D E S T → D = E

def effective (w δ : Allowance) : Allowance := fun a h => w a h + h^2 * δ a h

theorem finite_weights (hS : S.Finite) : Weights S (fun _ => 1) := by
  obtain ⟨K,hK⟩ := (hS.image (fun z => z ⬝ᵥ z)).bddAbove
  exact ⟨max 1 K,lt_max_of_lt_left one_pos,fun z hz => by
    rw [mul_one]
    exact le_max_of_le_right (hK ⟨z,hz,rfl⟩)⟩

theorem wide_weights (S : Set (FieldVec 2)) : Weights S (fun z => 1 + z ⬝ᵥ z) :=
  ⟨1,one_pos,fun z _ => by simp⟩

theorem Weights.nonneg (h : Weights S β) (z : FieldVec 2) (hz : z ∈ S) : 0 ≤ β z := by
  obtain ⟨K,hp,hk⟩ := h
  exact nonneg_of_mul_nonneg_right ((self_nonneg z).trans (hk z hz)) hp

theorem Directory.shared (h : Directory β d D E S a b c) : Shared β d D E S a b c := by
  obtain ⟨U,hU⟩ := h
  exact ⟨0,U 0,hU 0⟩

theorem Directory.symm (h : Directory β d D E S a b c) : Directory β d E D S a c b := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U.symm,fun p z hz r => ?_⟩
  have hh := (hU (U.symm p) z hz r).symm
  rwa [U.apply_symm_apply] at hh

def Residual (S : Set (FieldVec 2)) (β : FieldVec 2 → ℝ) (d : ℝ) (M : Mat 2) : Prop :=
  ∃ k : ℝ, ∃ v : FieldVec 2, ∀ z ∈ S, |z ⬝ᵥ (M *ᵥ z) - (k + z ⬝ᵥ v)| ≤ 2*d*β z

theorem Shared.residual (h : Shared β d D E S a b c) (hg : Signal D a b A)
    (hh : Signal E a c B) : Residual S β d (A-B) := by
  obtain ⟨P,hP⟩ := hg.2.2
  obtain ⟨Q,hQ⟩ := hh.2.2
  obtain ⟨p,q,hc⟩ := h
  refine ⟨2*((P p).2-(Q q).2),(2:ℝ) • ((P p).1-(Q q).1),?_⟩
  intro z hz
  have hi := hc z hz
  simp_rw [hP,hQ] at hi
  rw [sub_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_sub,smul_eq_mul,abs_le]
  exact ⟨by linarith [(hi _).1 le_rfl],by linarith [(hi _).2 le_rfl]⟩

theorem Residual.directory (hg : Signal D a b A) (hh : Signal E a c B)
    (h : Residual S β d (A-B)) : Directory β d D E S a b c := by
  obtain ⟨k,v,hv⟩ := h
  obtain ⟨P,hP⟩ := hg.2.2
  obtain ⟨Q,hQ⟩ := hh.2.2
  let r := ((1/2:ℝ) • v,k/2)
  let τ : Receiver 2 ≃ Receiver 2 :=
    ⟨fun p => p-r,fun p => p+r,fun _ => sub_add_cancel _ _,fun _ => add_sub_cancel_right _ _⟩
  let U := (P.trans τ).trans Q.symm
  have hf (p : Receiver 2) : Q (U p) = P p - r := Q.apply_symm_apply _
  refine ⟨U,fun p z hz u => ?_⟩
  have hi := hv z hz
  rw [sub_mulVec,dotProduct_sub,abs_le] at hi
  simp only [hP p,hQ (U p),hf,Prod.snd_sub,Prod.fst_sub,dotProduct_sub]
  dsimp only [r]
  rw [dotProduct_smul,smul_eq_mul]
  constructor <;> intro hu <;> linarith

end Gravity.Plane.Readout
end

/-!
The space of residual measurements, including the readout of a
fixed linear functional, has finite rank even for an infinite set S.
Pointwise closure yields a finite bound without choosing a basis of S.
-/
noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

def lifted (S : Set (FieldVec 2)) (L : Mat 2 →ₗ[ℝ] ℝ) :
    (Mat 2 × Receiver 2) →ₗ[ℝ] ((↥S → ℝ) × ℝ) where
  toFun p := (fun z => z.val ⬝ᵥ (p.1 *ᵥ z.val) - (p.2.2 + z.val ⬝ᵥ p.2.1),L p.1)
  map_add' p q := by
    refine Prod.ext (funext fun z => ?_) (L.map_add p.1 q.1)
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mulVec,dotProduct_add]
    ring
  map_smul' c p := by
    refine Prod.ext (funext fun z => ?_) (L.map_smul c p.1)
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,Pi.smul_apply,smul_mulVec,
      dotProduct_smul,smul_eq_mul]
    ring

theorem normalize (h : Residual S β d M) (hd : 0 ≤ d) (ht : 0 < t)
    (hu : d/t < |L M|) :
    ∃ f : ↥S → ℝ, (f,(1:ℝ)) ∈ LinearMap.range (lifted S L) ∧
      ∀ z, |f z| ≤ 2*t*|β z.val| := by
  obtain ⟨k,v,hv⟩ := h
  have hp := lt_of_le_of_lt (div_nonneg hd ht.le) hu
  have hh := (abs_pos.mp hp)
  let p := (M,v,k)
  let f := (L M)⁻¹ • (lifted S L p).1
  refine ⟨f,⟨(L M)⁻¹ • p,?_⟩,?_⟩
  · rw [map_smul]
    exact Prod.ext rfl (inv_mul_cancel₀ hh)
  intro z
  change |(L M)⁻¹ * (z.val ⬝ᵥ (M *ᵥ z.val)-(k+z.val ⬝ᵥ v))| ≤ _
  rw [abs_mul,abs_inv,inv_mul_le_iff₀ hp]
  have hi := (div_lt_iff₀ ht).mp hu
  exact (hv z z.property).trans (calc
    2*d*β z.val ≤ 2*(|L M| *t)*|β z.val| := by
      calc
        _ ≤ 2*d*|β z.val| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _)
    _ = _ := by ring)

theorem read_bound (hl : ∀ M ∈ invisible S, L M = 0) (β : FieldVec 2 → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℝ} {M : Mat 2},
      0 ≤ d → Residual S β d M → |L M| ≤ K*d := by
  by_contra hn
  push Not at hn
  have he (t : ℝ) : ∃ f : ↥S → ℝ,
      0 < t → (f,(1:ℝ)) ∈ LinearMap.range (lifted S L) ∧
        ∀ z, |f z| ≤ 2*t*|β z.val| := by
    by_cases ht : 0 < t
    · obtain ⟨d,M,hd,hv,hu⟩ := hn t⁻¹ (by positivity)
      rw [inv_mul_eq_div] at hu
      obtain ⟨f,hf⟩ := normalize hv hd ht hu
      exact ⟨f,fun _ => hf⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose f hf using he
  have hh : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun z => ?_
    have h₀ : Tendsto (fun t : ℝ => 2*t*|β z.val|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => 2*t*|β z.val|) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₀
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [Real.dist_eq] using (hf t ht).2 z
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), (f t,(1:ℝ)) ∈ LinearMap.range (lifted S L) :=
    Eventually.mono self_mem_nhdsWithin fun t ht => (hf t ht).1
  obtain ⟨p,hp⟩ := (LinearMap.range (lifted S L)).isClosed_of_finiteDimensional
    |>.mem_of_tendsto (hh.prodMk_nhds (tendsto_const_nhds (x := (1:ℝ)))) hv
  have h₁ : L p.1 = 1 := congrArg Prod.snd hp
  have h₂ : p.1 ∈ invisible S := by
    refine ⟨p.2.2,p.2.1,fun z hz => sub_eq_zero.mp ?_⟩
    exact congrFun (congrArg Prod.fst hp) ⟨z,hz⟩
  exact one_ne_zero (h₁.symm.trans (hl p.1 h₂))

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

def Samples (D E : Tide) (S : Set (FieldVec 2)) (a : ℝ) (F : Window)
    (β : FieldVec 2 → ℝ) (w δ : Allowance) : Prop :=
  F.NeBot ∧ Tendsto Prod.fst F (𝓝[>] a) ∧ Tendsto Prod.snd F (𝓝[>] a) ∧
  ∀ᶠ p in F, Shared β (δ a (p.1-a)) D E S a p.1 p.2 ∧ |p.2-p.1| ≤ w a (p.1-a)

theorem Compares.select {r : Allowance} (h : Compares m β w δ D E S a) (hr : Rate m r n ε a) :
    ∃ F, Samples D E S a F β w δ ∧ ∀ᶠ p in F, r a (p.1-a) < ε*(p.1-a)^n := by
  let Q : Set (ℝ × ℝ) := {p | (Shared β (δ a (p.1-a)) D E S a p.1 p.2 ∧
    |p.2-p.1| ≤ w a (p.1-a)) ∧ r a (p.1-a) < ε*(p.1-a)^n}
  let J := (𝓝[>] a ×ˢ 𝓝[>] a) ⊓ 𝓟 Q
  have hn : ∃ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), p ∈ Q := by
    intro hh
    obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp hh
    cases m with
    | weak =>
      apply h
      filter_upwards [tendsto_fst.eventually hp,tendsto_snd.eventually hq,
        tendsto_fst.eventually ((duration a).eventually hr)] with z hu hv ht
      exact fun he => hl hu hv ⟨he,ht⟩
    | full =>
      have hi := duration_often (P := fun t => r a t < ε*t^n) hr a
      obtain ⟨b,hb,hb',hs⟩ := (hi.and_eventually (hp.and (h.1 {c | q c} hq))).exists
      obtain ⟨c,hc',hv,ht⟩ := hs
      exact hl hb' hc' ⟨⟨hv.shared,ht⟩,hb⟩
  have he : ∀ᶠ p in J, p ∈ Q :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')
  exact ⟨J,⟨frequently_iff_neBot.mp hn,tendsto_fst.mono_left inf_le_left,
    tendsto_snd.mono_left inf_le_left,he.mono fun _ h' => h'.1⟩,he.mono fun _ h' => h'.2⟩

/-- Only the clock convergence is used by the earlier mean-value lemma. -/
theorem Samples.clocks (h : Samples D E S a F β w δ) : Matched D E ∅ a F :=
  ⟨h.1,h.2.1,h.2.2.1,Eventually.of_forall fun _ => ⟨0,0,0,0,fun _ hz => hz.elim⟩⟩

theorem Samples.read (h : Samples D E S a F β w δ) (hg : SignalCurve D a G)
    (hh : SignalCurve E a H) :
    ∀ᶠ p in F, Residual S β (δ a (p.1-a)) (G p.1-H p.2) := by
  filter_upwards [h.2.2.2,h.2.1.eventually hg.2.2,h.2.2.1.eventually hh.2.2]
    with p hp hi hj
  exact hp.1.residual hi hj

theorem Samples.relative (h : Samples D E S a F β w δ)
    (hδ : Valid δ) (hu : 1 < n)
    (hr : ∀ᶠ p in F, effective w δ a (p.1-a) < ε*(p.1-a)^n) :
    Timing.relative a F := by
  have h₀ := h.clocks.left
  have hi := (h₀.pow (n-1)).const_mul ε
  rw [zero_pow (by omega : n-1 ≠ 0),mul_zero] at hi
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hi
  filter_upwards [h.clocks.positive,h.2.2.2,hr] with p hb hc he
  have ht := sub_pos.mpr hb.1
  have hd := hδ a _ ht
  change dist ((p.2-a)/(p.1-a)) 1 ≤ _
  rw [Real.dist_eq,div_sub_one ht.ne',sub_sub_sub_cancel_right,abs_div,abs_of_pos ht,
    div_le_iff₀ ht,mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  unfold effective at he
  exact hc.2.trans ((le_add_of_nonneg_right (by positivity)).trans he.le)

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

theorem amplitude_continuous : Continuous (amplitude : Mat 2 → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((Gravity.Parallel.eval i j).continuous_of_finiteDimensional).abs

theorem movement (hv : Slope a H) :
    ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), p.1-a ≤ 2*(p.2-a) → ∀ z : FieldVec 2,
      (p.1-a)^2 * |z ⬝ᵥ ((H p.2-H p.1) *ᵥ z)| ≤ 12 * |p.2-p.1| * (z ⬝ᵥ z) := by
  have h₀ : amplitude (-(1:Mat 2)) < 3 := by
    norm_num [amplitude,Fin.sum_univ_two,Matrix.one_apply]
  have h₁ := ((amplitude_continuous.tendsto _).comp hv.2).eventually (gt_mem_nhds h₀)
  have he : ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), ∀ r ∈ uIcc p.1 p.2,
      amplitude ((r-a)^2 • deriv H r) < 3 :=
    tendsto_smallSets_iff.mp (tendsto_fst.uIcc tendsto_snd) _ h₁
  filter_upwards [he,tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually self_mem_nhdsWithin] with p hp hb hc
  change a < p.1 at hb
  change a < p.2 at hc
  intro hm z
  obtain ⟨r,hr,hq⟩ := hv.point (quadLinear z) p.1 p.2
  have hi := (form_bound ((r-a)^2 • deriv H r) z).trans
    (mul_le_mul_of_nonneg_right (hp r hr).le (self_nonneg z))
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg _)] at hi
  have hk : p.1-a ≤ 2*(r-a) := by
    have hu : p.1 ≤ r ∨ p.2 ≤ r := min_le_iff.mp hr.1
    rcases hu with hs|hs <;> linarith
  have ht := pow_le_pow_left₀ (sub_nonneg.mpr hb.le) hk 2
  change (p.1-a)^2 * |quadLinear z (H p.2-H p.1)| ≤ _
  rw [map_sub,hq hb hc,abs_mul,mul_left_comm]
  calc
    _ ≤ |p.2-p.1| * ((2*(r-a))^2 * |quadLinear z (deriv H r)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) (abs_nonneg _)
    _ = |p.2-p.1| * (4*((r-a)^2 * |z ⬝ᵥ (deriv H r *ᵥ z)|)) := by
      change _ * (_ * |z ⬝ᵥ (deriv H r *ᵥ z)|) = _
      ring
    _ ≤ |p.2-p.1| * (4*(3*(z ⬝ᵥ z))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by norm_num)) (abs_nonneg _)
    _ = _ := by ring

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

def wider (β : FieldVec 2 → ℝ) (z : FieldVec 2) := |β z| + 6*(z ⬝ᵥ z)

theorem shift (h : Residual S β d M) (hn : N ∈ invisible S) :
    Residual S β d (M-N) := by
  obtain ⟨k,v,hv⟩ := h
  obtain ⟨r,y,hy⟩ := hn
  refine ⟨k-r,v-y,?_⟩
  intro z hz
  rw [sub_mulVec,dotProduct_sub,hy z hz,dotProduct_sub,
    show z ⬝ᵥ (M *ᵥ z)-(r+z ⬝ᵥ y)-(k-r+(z ⬝ᵥ v-z ⬝ᵥ y)) =
      z ⬝ᵥ (M *ᵥ z)-(k+z ⬝ᵥ v) by ring]
  exact hv z hz

theorem transport {C : Mat 2} {g h : ℝ} (hp : 0 < h)
    (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hr : Residual S β d (A-B)) (hm : ∀ z : FieldVec 2,
      h^2 * |z ⬝ᵥ ((B-C) *ᵥ z)| ≤ 12*g*(z ⬝ᵥ z))
    (he : g + h^2*d ≤ ε*h^(n+1)) :
    Residual S (wider β) ε ((h^n)⁻¹ • (h • (A-C))) := by
  obtain ⟨k,v,hv⟩ := hr
  let r := (h^n)⁻¹ * h
  refine ⟨r*k,r • v,?_⟩
  intro z hz
  have hh : h^2*d ≤ ε*h^(n+1) := (le_add_of_nonneg_left hg).trans he
  have h₀ : g ≤ ε*h^(n+1) := (le_add_of_nonneg_right (by positivity)).trans he
  let u := z ⬝ᵥ ((A-B) *ᵥ z) - (k+z ⬝ᵥ v)
  let y := z ⬝ᵥ ((B-C) *ᵥ z)
  have hu : h^2 * |u| ≤ 2*(ε*h^(n+1))*|β z| := calc
    _ ≤ h^2 * (2*d*|β z|) := mul_le_mul_of_nonneg_left
      ((hv z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))) (sq_nonneg _)
    _ = 2*(h^2*d)*|β z| := by ring
    _ ≤ _ := by gcongr
  have hw : h^2 * |y| ≤ 12*(ε*h^(n+1))*(z ⬝ᵥ z) :=
    (hm z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₀ (by norm_num)) (self_nonneg z))
  have hi : h^2 * |u+y| ≤ h^(n+1) * (2*ε*wider β z) := by
    refine (mul_le_mul_of_nonneg_left (abs_add_le u y) (sq_nonneg h)).trans ?_
    rw [mul_add]
    refine (add_le_add hu hw).trans_eq ?_
    unfold wider
    ring
  have hs : z ⬝ᵥ (((h^n)⁻¹ • (h • (A-C))) *ᵥ z) - (r*k+z ⬝ᵥ (r • v)) = r*(u+y) := by
    simp only [u,y,r,smul_mulVec,dotProduct_smul,smul_eq_mul,sub_mulVec,dotProduct_sub]
    ring
  rw [hs,abs_mul,abs_of_pos (by unfold r; positivity : 0 < r)]
  apply le_of_mul_le_mul_left _ (pow_pos hp (n+1))
  refine le_trans (le_of_eq ?_) hi
  unfold r
  rw [pow_succ]
  field_simp

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

theorem Samples.estimate (h : Samples D E S a F β w δ)
    (hg : Rich D a G) (hh : Rich E a H)
    (hδ : Valid δ) (hn : 0 < n)
    (hr : ∀ᶠ p in F, effective w δ a (p.1-a) < ε*(p.1-a)^(n+1))
    (hs : Near a (invisible S) X)
    (hl : Lead a n (normalized a G-normalized a H-X) M)
    (hb : ∀ {d : ℝ} {M : Mat 2}, 0 ≤ d → Residual S (wider β) d M → |L M| ≤ K*d)
    (he : 0 < ε) : |L M| ≤ K*ε := by
  let : F.NeBot := h.1
  have ht := h.relative hδ (by omega) hr
  have hu := ht.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  have hi := (L.continuous_of_finiteDimensional.tendsto _).comp (Tendsto.comp hl h.2.1)
  apply le_of_tendsto hi.abs
  filter_upwards [h.clocks.positive,h.2.2.2,hr,hu,h.read hg.1 hh.1,
    (h.2.1.prodMk h.2.2.1).eventually (movement hh.2.1),
    (h.2.1.mono_right nhdsWithin_le_nhds).eventually hs] with p hp hc he' hv hz hm hx
  have ht := sub_pos.mpr hp.1
  have hn := (lt_div_iff₀ ht).mp (show (1/2:ℝ) < (p.2-a)/(p.1-a) from hv)
  have hy := transport (n := n) (ε := ε) ht (abs_nonneg _) (hδ _ _ ht) hz
    (hm (by linarith)) ((add_le_add_left hc.2 _).trans he'.le)
  apply hb he.le
  change Residual S (wider β) ε (((p.1-a)^n)⁻¹ •
    ((normalized a G-normalized a H-X) p.1))
  simp only [Pi.sub_apply,normalized,sub_sub_sub_cancel_right,← smul_sub]
  rw [smul_sub]
  exact shift hy ((invisible S).smul_mem _ hx)

theorem Same.moment (h : Same m β w δ D E S T) {Y : Tide} (hy : Continuous Y)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (hu : ∀ t, (E t).IsSymm)
    (hδ : Valid δ) (hn : 0 < n) (hf : Gauge.Fine m (effective w δ) (n+1) T)
    (hc : d ≠ 0)
    (hi : ∀ a, Y a ∉ invisible S → ∀ G H, Rich D a G → Rich E a H →
      ∃ Z : Tide, Near a (invisible S) Z ∧
        Lead a n (normalized a G-normalized a H-Z) (d • Y a)) :
    ∀ x, Y x ∈ invisible S := by
  intro x
  by_contra hx
  obtain ⟨L,hl,hk⟩ := dual_separate hx
  obtain ⟨K,hK,hb⟩ := read_bound hk (wider β)
  let ε := |d|/(2*K)
  have hp : 0 < ε := div_pos (abs_pos.mpr hc) (by positivity)
  have hz : |L (d • Y x)| ≤ K*ε := by
    have hu' : Continuous (fun t => L (d • Y t)) :=
      L.continuous_of_finiteDimensional.comp ((continuous_const (y := d)).smul hy)
    apply (isClosed_le hu'.abs continuous_const).closure_subset_iff.mpr _ (hf ε hp x)
    rintro a ⟨ha,hr⟩
    change |L (d • Y a)| ≤ K*ε
    by_cases hw : Y a ∈ invisible S
    · rw [map_smul,hk _ hw,smul_zero,abs_zero]
      positivity
    obtain ⟨G,hG⟩ := rich hd hs a
    obtain ⟨H,hH⟩ := rich he hu a
    obtain ⟨Z,hZ,hz⟩ := hi a hw G H hG hH
    obtain ⟨F,hF,ht⟩ := (h a ha).select hr
    exact hF.estimate hG hH hδ hn ht hZ hz hb hp
  rw [map_smul,hl,smul_eq_mul,mul_one,show K*ε = |d|/2 by unfold ε; field_simp] at hz
  linarith [abs_pos.mpr hc]

theorem Same.first (h : Same m β w δ D E S T) (hδ : Valid δ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (hu : ∀ t, (E t).IsSymm)
    (hf : Gauge.Fine m (effective w δ) 3 T) : ∀ t, D t-E t ∈ invisible S := by
  refine h.moment (Y := D-E) (hd.sub he) hd hs he hu hδ (n := 2) (by decide) hf
    (by norm_num : (-(1/3):ℝ) ≠ 0) ?_
  intro a _ G H hg hh
  obtain ⟨J,hj,_,hj₁,_,_⟩ := hg.2.2
  obtain ⟨V,hv,_,hv₁,_,_⟩ := hh.2.2
  have hp := hj₁.sub hv₁
  rw [hj.eq_of_nhds,hv.eq_of_nhds,← smul_sub] at hp
  exact ⟨0,Eventually.of_forall fun _ => (invisible S).zero_mem,by rw [sub_zero]; exact hp⟩

theorem sufficient (hδ : Valid δ) (hc : EnergyCriterion m (effective w δ) S T) :
    Determines m β w δ S T := by
  intro D E hd hs he hu h
  rcases hc with ⟨hq,hf⟩|⟨hr,hf⟩
  · funext t
    obtain ⟨k,v,hv⟩ := h.first hδ hd hs he hu hf t
    exact sub_eq_zero.mp (hq _ k v ((hs t).sub (hu t)) hv).1
  have h₁ := h.first hδ hd hs he hu (hf.lower (by decide : 3 ≤ 7))
  have h₂ : ∀ t, D t*D t-E t*E t ∈ invisible S := by
    refine h.moment (Y := D*D-E*E) ((hd.mul hd).sub (he.mul he)) hd hs he hu hδ
      (n := 4) (by decide) (hf.lower (by decide : 5 ≤ 7)) (by norm_num : (-(1/45):ℝ) ≠ 0) ?_
    exact fun _ _ _ _ hg hh => projected_second hg hh (Eventually.of_forall h₁)
  have h₃ : ∀ t, D t*D t*D t-E t*E t*E t ∈ invisible S := by
    refine h.moment (Y := D*D*D-E*E*E) (((hd.mul hd).mul hd).sub ((he.mul he).mul he))
      hd hs he hu hδ (n := 6) (by decide) hf (by norm_num : (-(2/945):ℝ) ≠ 0) ?_
    intro a ha G H hg hh
    have hn : D a ≠ E a := by
      intro hx
      exact ha (by simp [hx])
    apply third_moment hg hh (Eventually.of_forall h₁)
    filter_upwards [(isClosed_eq hd he).isOpen_compl.mem_nhds hn] with b hb
    exact (hr.data (hs b) (hu b) hb (h₁ b) (h₂ b)).2.2
  obtain ⟨L,hl⟩ := radial_exists (fun hv => hr.2.1 ((cocircular_iff _).mpr hv))
  funext t
  by_contra hn
  obtain ⟨hp,hq,hw⟩ := hr.data (hs t) (hu t) hn (h₁ t) (h₂ t)
  have ht := hl.2 _ (h₃ t)
  rw [exposed hl (h₁ t) hw] at ht
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hp hq)) (by norm_num) ht

theorem Determines.source (h : Determines m β w δ S T) (hk : 0 < κ) :
    DeterminesSource m β w δ κ S T := by
  intro D E A B hd he hh
  have hx := h D E hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hh
  refine ⟨hx,?_⟩
  rw [(hd.geometry hk).2.2.2.2.1,(he.geometry hk).2.2.2.2.1,hx]

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

theorem close_clocks (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hl : Radial S L) :
    ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), SharedReading D E S a p.1 p.2 → p.1-a ≤ 2*(p.2-a) := by
  let Q : Set (ℝ × ℝ) := {p | SharedReading D E S a p.1 p.2}
  let J := (𝓝[>] a ×ˢ 𝓝[>] a) ⊓ 𝓟 Q
  change ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), p ∈ Q → p.1-a ≤ 2*(p.2-a)
  apply eventually_inf_principal.mp
  change ∀ᶠ p in J, p.1-a ≤ 2*(p.2-a)
  by_cases hn : J.NeBot
  · have hm : Matched D E S a J :=
      ⟨hn,tendsto_fst.mono_left inf_le_left,tendsto_snd.mono_left inf_le_left,
        eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')⟩
    have hu := (hm.bias_relative (hm.drift hg hh hl)).eventually
      (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))
    filter_upwards [hu,hm.positive] with p hp ht
    have hv := (lt_div_iff₀ (sub_pos.mpr ht.1)).mp hp
    linarith
  rw [not_neBot.mp hn]
  exact eventually_bot

theorem equal_residual (h : VanishesModuloAffine S M)
    (hβ : Weights S β) (hd : 0 ≤ d) : Residual S β d M := by
  obtain ⟨k,v,hv⟩ := h
  refine ⟨k,v,fun z hz => ?_⟩
  rw [hv z hz,sub_self,abs_zero]
  exact mul_nonneg (by positivity) (hβ.nonneg z hz)

theorem substitute {C : Mat 2} {g h : ℝ} (hi : VanishesModuloAffine S (A-B))
    (hk : 0 < K) (hβ : ∀ z ∈ S, z ⬝ᵥ z ≤ K * β z)
    (hp : 0 < h) (hd : 0 ≤ d) (hg : g ≤ h^2*d/(6*K))
    (hm : ∀ z : FieldVec 2, h^2 * |z ⬝ᵥ ((B-C) *ᵥ z)| ≤ 12*g*(z ⬝ᵥ z)) :
    Residual S β d (A-C) := by
  obtain ⟨k,v,hv⟩ := hi
  refine ⟨k,v,fun z hz => ?_⟩
  rw [← hv z hz,← dotProduct_sub,← sub_mulVec,sub_sub_sub_cancel_left]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  calc
    _ ≤ _ := hm z
    _ ≤ 12*(h^2*d/(6*K))*(K*β z) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num)) (hβ z hz)
        (self_nonneg z) (by positivity)
    _ = _ := by field_simp; ring

def Reposition (S : Set (FieldVec 2)) (β : FieldVec 2 → ℝ)
    (w δ r : Allowance) : Prop :=
  (r = w ∧ Weights S β) ∨ (¬ Cocircular S ∧ ∃ K : ℝ, 0 < K ∧
    (∀ z ∈ S, z ⬝ᵥ z ≤ K * β z) ∧ r = fun a h => max (w a h) (h^2 * δ a h / (6*K)))

theorem Reposition.directory {r : Allowance} (hr : Reposition S β w δ r) (hw : Valid w)
    (hδ : Valid δ) (hg : Rich D a G) (hh : Rich E a H) :
    ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a),
      SharedReading D E S a p.1 p.2 → |p.2-p.1| ≤ r a (p.1-a) →
      ∃ c ∈ ({p.1,p.2} : Set ℝ), Directory β (δ a (p.1-a)) D E S a p.1 c ∧
        |c-p.1| ≤ w a (p.1-a) := by
  have hb : Weights S β := hr.elim And.right fun h =>
    let ⟨K,hK,hi,_⟩ := h.2
    ⟨K,hK,hi⟩
  have hz : ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a),
      SharedReading D E S a p.1 p.2 → r ≠ w → p.1-a ≤ 2*(p.2-a) := by
    rcases hr with ⟨hh',_⟩|⟨hc,_⟩
    · exact Eventually.of_forall fun _ _ h => (h hh').elim
    obtain ⟨L,hl⟩ := radial_exists (fun hv => hc ((cocircular_iff _).mpr hv))
    exact (close_clocks hg.1 hh.1 hl).mono fun _ hv ht _ => hv ht
  filter_upwards [hz,movement hh.2.1,tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_fst.eventually hg.1.2.2,tendsto_fst.eventually hh.1.2.2,
    tendsto_snd.eventually hh.1.2.2] with p hp hm ht hi hj hu
  intro hs hd
  have hn := sub_pos.mpr (show a < p.1 from ht)
  have he := hi.gap hu hs
  by_cases hv : |p.2-p.1| ≤ w a (p.1-a)
  · exact ⟨p.2,by simp,(equal_residual he hb (hδ _ _ hn)).directory hi hu,hv⟩
  have hne : r ≠ w := fun hh => hv (hh ▸ hd)
  rcases hr with ⟨h',_⟩|⟨_,K,hK,hβ,h'⟩
  · exact (hne h').elim
  rw [h'] at hd
  have hl := substitute he hK hβ hn (hδ _ _ hn) ((le_max_iff.mp hd).resolve_left hv)
    (hm (hp hs hne))
  exact ⟨p.1,by simp,hl.directory hi hj,by simpa using hw _ _ hn⟩

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

variable {r : Allowance}

theorem Reposition.fits (hr : Reposition S β w δ r) (hw : Valid w) (hδ : Valid δ)
    (hg : Rich D a G) (hh : Rich E a H) (h : Gauge.Fits m r D E S a) : Compares m β w δ D E S a := by
  have move {A B C J : Tide} (hi : Rich A a C) (hj : Rich B a J)
      (hx : Gauge.Whole r A B S a) : AllWindows β w δ A B S a := by
    obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp (hr.directory hw hδ hi hj)
    intro U hU
    filter_upwards [hp,hU,hx (U ∩ {c | q c}) (inter_mem hU hq)] with b hb hu ht
    obtain ⟨c,⟨hc,hs⟩,hd,he⟩ := ht
    obtain ⟨z,hz,hz'⟩ := hl hb hs hd.shared he
    exact ⟨z,(show ({b,c} : Set ℝ) ⊆ U by
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl|hs
      · exact hu
      · rwa [Set.mem_singleton_iff.mp hs]) hz,hz'⟩
  cases m with
  | full => exact ⟨move hg hh h.1,move hh hg h.2⟩
  | weak =>
    intro he
    obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp he
    apply h
    filter_upwards [tendsto_fst.eventually hp,tendsto_fst.eventually hq,
      tendsto_snd.eventually hq,hr.directory hw hδ hg hh] with z hp' hs ht hv
    rintro ⟨hi,hj⟩
    obtain ⟨c,hc,hd,hu⟩ := hv hi hj
    have hc' : q c := by
      rcases Set.mem_insert_iff.mp hc with rfl|hx
      · exact hs
      · rwa [Set.mem_singleton_iff.mp hx]
    exact hl hp' hc' ⟨hd.shared,hu⟩

theorem Reposition.same (hr : Reposition S β w δ r) (hw : Valid w) (hδ : Valid δ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (hu : ∀ t, (E t).IsSymm)
    (h : Paired m r D E S T) : Same m β w δ D E S T := by
  intro a ha
  obtain ⟨G,hG⟩ := rich hd hs a
  obtain ⟨H,hH⟩ := rich he hu a
  exact hr.fits hw hδ hG hH (h a ha)

theorem DeterminesSource.test (h : DeterminesSource m β w δ κ S T)
    (hw : Valid w) (hδ : Valid δ) (hr : Reposition S β w δ r) : EnergyTest m r κ S T :=
  fun D E A B hd he hh => h D E A B hd he
    (hr.same hw hδ hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hh)

theorem fine_transfer {u : Allowance} (hk : 0 < K)
    (hu : ∀ a h, 0 < h → u a h ≤ K*r a h)
    (hf : Gauge.Fine m r n T) : Gauge.Fine m u n T := by
  intro ε hp
  apply (hf (ε/K) (by positivity)).mono
  rintro a ⟨ha,hv⟩
  refine ⟨ha,?_⟩
  have hh (t : ℝ) (ht : 0 < t) (hx : r a t < ε/K*t^n) : u a t < ε*t^n :=
    (hu a t ht).trans_lt ((mul_lt_mul_of_pos_left hx hk).trans_eq (by field_simp))
  cases m with
  | weak =>
    filter_upwards [self_mem_nhdsWithin,hv] with t ht he
    exact hh t ht he
  | full =>
    exact (Frequently.and_eventually hv self_mem_nhdsWithin).mono fun t ht => hh t ht.2 ht.1

theorem reduced (hw : Valid w) (δ : Allowance) (hb : Weights S β) (hs : ¬ Cocircular S) :
    ∃ r : Allowance, Valid r ∧ Reposition S β w δ r ∧
      ∀ n : ℕ, Gauge.Fine m r n T → Gauge.Fine m (effective w δ) n T := by
  obtain ⟨K,hK,hi⟩ := hb
  let r : Allowance := fun a h => max (w a h) (h^2 * δ a h / (6*K))
  refine ⟨r,fun a h ht => le_max_of_le_left (hw a h ht),Or.inr ⟨hs,K,hK,hi,rfl⟩,fun _ =>
    fine_transfer (K := 1+6*K) (by positivity) ?_⟩
  intro a t _
  have hx : w a t ≤ r a t := le_max_left _ _
  have hy : t^2*δ a t ≤ r a t*(6*K) :=
    (div_le_iff₀ (by positivity : 0 < 6*K)).mp (le_max_right _ _)
  unfold effective
  linarith

theorem energy_classification (hk : 0 < κ) (hw : Valid w) (hδ : Valid δ) (hb : Weights S β)
    (m : Mode) (T : Set ℝ) :
    (DeterminesSource m β w δ κ S T ↔ EnergyCriterion m (effective w δ) S T) ∧
    (Determines m β w δ S T ↔ EnergyCriterion m (effective w δ) S T) := by
  have hn : DeterminesSource m β w δ κ S T → EnergyCriterion m (effective w δ) S T := by
    intro h
    have hh := ((h.test hw hδ (Or.inl ⟨rfl,hb⟩)).sync hw).necessary hk
    obtain ⟨r,hr,hp,hi⟩ := reduced (m := m) (T := T) hw δ hb hh.1.2.1
    rcases (h.test hw hδ hp).criterion hk hr with ⟨hq,hf⟩|⟨hq,hf⟩
    · exact Or.inl ⟨hq,hi _ hf⟩
    · exact Or.inr ⟨hq,hi _ hf⟩
  exact ⟨⟨hn,fun h => (sufficient (β := β) hδ h).source hk⟩,
    ⟨fun h => hn (h.source hk),sufficient hδ⟩⟩

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

theorem Samples.calibrate (h : Samples D E S a F β w δ)
    (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hδ : Valid δ) (hl : Radial S L)
    (hr : ∀ᶠ p in F, δ a (p.1-a) ≤ ε*(p.1-a)) : Timing.relative a F := by
  obtain ⟨K,hK,hb⟩ := read_bound hl.2 β
  have he : Tendsto (fun p => L (G p.1-H p.2)) F (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hu := (h.clocks.left.const_mul ε).const_mul K
    rw [mul_zero,mul_zero] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
    filter_upwards [h.clocks.positive,h.read hg hh,hr] with p hp hv ht
    rw [Real.dist_eq,sub_zero]
    exact (hb (hδ _ _ (sub_pos.mpr hp.1)) hv).trans (mul_le_mul_of_nonneg_left ht hK.le)
  let α (p : ℝ × ℝ) := L (regularPart a G p.1)
  let γ (p : ℝ × ℝ) := L (regularPart a H p.2)
  have hi : Tendsto α F (𝓝 (-(1/3)*L (D a))) := (limit_regular hg L).comp h.2.1
  have hj : Tendsto γ F (𝓝 (-(1/3)*L (E a))) := (limit_regular hh L).comp h.2.2.1
  have hw := (h.clocks.right.mul ((he.add (h.clocks.right.mul hj)).sub
    (h.clocks.left.mul hi))).const_add 1
  rw [zero_mul,add_zero] at hw
  apply hw.congr'
  filter_upwards [h.clocks.positive] with p hp
  have hk := (sub_pos.mpr hp.2).ne'
  change 1 + (p.2-a)*(L (G p.1-H p.2)+(p.2-a)*γ p-(p.1-a)*α p) = (p.2-a)/(p.1-a)
  unfold α γ
  rw [map_sub,regular_decomposition G hp.1,regular_decomposition H hp.2,
    map_add,map_add,map_smul,map_smul,map_smul,map_smul,hl.1,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv]
  linear_combination -(mul_inv_cancel₀ hk)

theorem Samples.free (h : Samples D E S a F β w δ)
    (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hδ : Valid δ) (h₀ : L 1 = 0)
    (hb : ∀ {d : ℝ} {M : Mat 2}, 0 ≤ d → Residual S β d M → |L M| ≤ K*d) (hk : 0 < K)
    (hr : ∀ᶠ p in F, δ a (p.1-a) ≤ ε*(p.1-a))
    (ht : ∀ᶠ p in F, |p.2-p.1| ≤ ε*(p.1-a)) :
    |L (D a-E a)| ≤ ε*(3*K+|L (E a)|) := by
  let : F.NeBot := h.1
  have hi := (limit_regular hg L).comp h.2.1
  have hj := (limit_regular hh L).comp h.2.2.1
  have hs : ∀ᶠ p in F, |L (regularPart a G p.1) - L (regularPart a H p.2)| ≤
      K*ε + ε * |L (regularPart a H p.2)| := by
    filter_upwards [h.clocks.positive,h.read hg hh,hr,ht] with p hp hv hu hq
    have hx := sub_pos.mpr hp.1
    have he := (hb (hδ _ _ hx) hv).trans (mul_le_mul_of_nonneg_left hu hk.le)
    let u := L (regularPart a G p.1)
    let v := L (regularPart a H p.2)
    have hw : (p.1-a)*(u-v) = L (G p.1-H p.2)+(p.2-p.1)*v := by
      unfold u v
      rw [map_sub,regular_decomposition G hp.1,regular_decomposition H hp.2,
        map_add,map_add,map_smul,map_smul,map_smul,map_smul,h₀,smul_zero,smul_zero,
        zero_add,zero_add,smul_eq_mul,smul_eq_mul]
      ring
    change |u-v| ≤ K*ε + ε*|v|
    apply le_of_mul_le_mul_left _ hx
    rw [← abs_of_pos hx,← abs_mul,hw,abs_of_pos hx]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add he (mul_le_mul_of_nonneg_right hq (abs_nonneg v))).trans_eq (by ring)
  have hc := le_of_tendsto_of_tendsto ((hi.sub hj).abs)
    ((hj.abs.const_mul ε).const_add (K*ε)) hs
  rw [← mul_sub,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/3)] at hc
  rw [map_sub]
  linarith

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

def VacuumCriterion (m : Mode) (w δ : Allowance)
    (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  (QuadraticSites S ∧ Gauge.Fine m δ 1 T) ∨
    (HarmonicSites S ∧ Gauge.Fine m (effective w δ) 3 T) ∨
      (Cocircular S ∧ 5 ≤ S.encard ∧ Gauge.Fine m (w+δ) 1 T)

theorem projected (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hw : Valid w) (hδ : Valid δ) (hp : 0 < ε) (hc : Compares m β w δ D E S a)
    (ht : (QuadraticSites S ∧ Rate m δ 1 ε a) ∨ Rate m (w+δ) 1 ε a) :
    ∃ F, Samples D E S a F β w δ ∧
      (∀ᶠ p in F, δ a (p.1-a) ≤ ε*(p.1-a)) ∧ (∀ᶠ p in F, |p.2-p.1| ≤ ε*(p.1-a)) := by
  rcases ht with ⟨hq,hr⟩|hr
  · obtain ⟨F,hF,hg'⟩ := hc.select hr
    simp only [pow_one] at hg'
    have h₀ := hg'.mono fun _ hv => hv.le
    obtain ⟨L,hl⟩ := radial_exists (S := S) (by
      rintro ⟨k,v,hv⟩
      exact one_ne_zero (hq _ k v Matrix.isSymm_one hv).1)
    have ht := hF.calibrate hg hh hδ hl h₀
    refine ⟨F,hF,h₀,?_⟩
    filter_upwards [hF.clocks.positive,ht.eventually (Metric.ball_mem_nhds _ hp)] with p hb hv
    have hu := sub_pos.mpr hb.1
    change dist ((p.2-a)/(p.1-a)) 1 < ε at hv
    rw [Real.dist_eq,div_sub_one hu.ne',sub_sub_sub_cancel_right,
      abs_div,abs_of_pos hu,div_lt_iff₀ hu] at hv
    exact hv.le
  obtain ⟨F,hF,hg'⟩ := hc.select hr
  simp only [pow_one,Pi.add_apply] at hg'
  refine ⟨F,hF,?_,?_⟩
  · filter_upwards [hF.clocks.positive,hg'] with p hb hv
    exact (le_add_of_nonneg_left (hw _ _ (sub_pos.mpr hb.1))).trans hv.le
  filter_upwards [hF.clocks.positive,hg',hF.2.2.2] with p hb hv hi
  exact hi.2.trans ((le_add_of_nonneg_right (hδ _ _ (sub_pos.mpr hb.1))).trans hv.le)

theorem separates (hs : QuadraticSites S ∨ Cocircular S) (hn : M ∉ invisible S)
    (hm : M.IsSymm) (ht : M.trace = 0) :
    ∃ L : Mat 2 →ₗ[ℝ] ℝ, L M = 1 ∧ L 1 = 0 ∧ ∀ x ∈ invisible S, L x = 0 := by
  have hh : M ∉ invisible S ⊔ Seventh.scalar := by
    intro he
    obtain ⟨U,hu,V,hv,hk⟩ := Submodule.mem_sup.mp he
    rcases hs with hq|hc
    · obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hw : U.IsSymm := by
        rw [show U = M-c • 1 by rw [← hk,add_sub_cancel_right]]
        exact hm.sub (Matrix.isSymm_one.smul c)
      obtain ⟨k,v,hv⟩ := hu
      have hz := (hq _ k v hw hv).1
      rw [hz,zero_add] at hk
      rw [← hk,trace_smul,trace_one,smul_eq_mul] at ht
      norm_num at ht
      exact hn (by rw [← hk,ht,zero_smul]; exact (invisible S).zero_mem)
    apply hn
    rw [← hk]
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact (invisible S).add_mem hu ((invisible S).smul_mem _ ((cocircular_iff _).mp hc))
  obtain ⟨L,hl,hh⟩ := dual_separate hh
  exact ⟨L,hl,hh _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
    fun x hx => hh _ (Submodule.mem_sup_left hx)⟩

theorem free_test (hw : Valid w) (hδ : Valid δ) (hs : HarmonicSites S)
    (ht : (QuadraticSites S ∧ Gauge.Fine m δ 1 T) ∨ (Cocircular S ∧ Gauge.Fine m (w+δ) 1 T)) :
    DeterminesVacuum m β w δ S T := by
  intro D E hd he hh
  funext a
  apply sub_eq_zero.mp
  have hz : (D a-E a).trace = 0 := by
    rw [trace_sub,((vacuum_profile_iff D).mp hd).2.2 a,
      ((vacuum_profile_iff E).mp he).2.2 a,sub_self]
  have hm := (hd.2.1 a).sub (he.2.1 a)
  apply hs _ hm hz
  change D a-E a ∈ invisible S
  by_contra hn
  obtain ⟨L,hL,h₀,hl⟩ := separates (ht.imp And.left And.left) hn hm hz
  obtain ⟨K,hK,hb⟩ := read_bound hl β
  have hv := L.continuous_of_finiteDimensional
  have hi : Continuous (fun t => |L (D t-E t)|) :=
    (hv.comp (hd.1.continuous.sub he.1.continuous)).abs
  have hj : Continuous (fun t => 3*K+|L (E t)|) :=
    continuous_const.add (hv.comp he.1.continuous).abs
  let ε := 1/(2*(3*K+|L (E a)|))
  have hp : 0 < ε := by unfold ε; positivity
  have hf : Dense {b ∈ T | (QuadraticSites S ∧ Rate m δ 1 ε b) ∨ Rate m (w+δ) 1 ε b} := by
    rcases ht with ⟨hq,hf⟩|⟨_,hf⟩
    · apply (hf ε hp).mono
      rintro x ⟨hx,hr⟩
      exact ⟨hx,Or.inl ⟨hq,hr⟩⟩
    apply (hf ε hp).mono
    rintro x ⟨hx,hr⟩
    exact ⟨hx,Or.inr hr⟩
  have hu : |L (D a-E a)| ≤ ε*(3*K+|L (E a)|) := by
    apply (isClosed_le hi (continuous_const.mul hj)).closure_subset_iff.mpr _ (hf a)
    rintro b ⟨ht,hr⟩
    obtain ⟨G,hG⟩ := signal_curve hd.1.continuous hd.2.1 b
    obtain ⟨H,hH⟩ := signal_curve he.1.continuous he.2.1 b
    obtain ⟨F,hF,hg,hh'⟩ := projected hG hH hw hδ hp (hh b ht) hr
    exact hF.free hG hH hδ h₀ hb hK hg hh'
  rw [hL,abs_one,show ε*(3*K+|L (E a)|) = 1/2 by unfold ε; field_simp] at hu
  norm_num at hu

theorem vacuum_sufficient (hw : Valid w) (hδ : Valid δ) (hc : VacuumCriterion m w δ S T) :
    DeterminesVacuum m β w δ S T := by
  rcases hc with ⟨hq,hf⟩|⟨hr,hf⟩|⟨hs,h5,hf⟩
  · apply free_test hw hδ _ (Or.inl ⟨hq,hf⟩)
    rintro M hM _ ⟨k,y,hv⟩
    exact (hq M k y hM hv).1
  · intro D E hd he hh
    funext t
    apply sub_eq_zero.mp
    apply hr _ ((hd.2.1 t).sub (he.2.1 t))
    · rw [trace_sub,((vacuum_profile_iff D).mp hd).2.2 t,
        ((vacuum_profile_iff E).mp he).2.2 t,sub_self]
    exact hh.first hδ hd.1.continuous hd.2.1 he.1.continuous he.2.1 hf t
  exact free_test hw hδ (circle_harmonic hs h5) (Or.inr ⟨hs,hf⟩)

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

theorem synchronous (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hk : 0 < K) (hb : ∀ z ∈ S, z ⬝ᵥ z ≤ K * β z)
    (hp : amplitude ((-(1/3):ℝ) • (D a-E a)) * K < ε) :
    ∀ᶠ b in 𝓝[>] a, ∀ d ≥ ε/2*(b-a), Directory β d D E S a b b := by
  have ht := hg.2.1.sub hh.2.1
  rw [← smul_sub] at ht
  have hu := ((amplitude_continuous.tendsto _).comp ht).mul_const K
  filter_upwards [hu.eventually (gt_mem_nhds hp),hg.2.2,hh.2.2,self_mem_nhdsWithin]
    with b hm hi hj he
  let M := (b-a)⁻¹ • (G b-H b)
  have hn := sub_pos.mpr (show a < b from he)
  change amplitude (regularPart a G b-regularPart a H b)*K < ε at hm
  rw [regularPart,regularPart,← smul_sub,sub_sub_sub_cancel_right] at hm
  change amplitude M*K < ε at hm
  have h₀ : 0 ≤ amplitude M := by unfold amplitude; positivity
  intro d hd
  refine Residual.directory hi hj ⟨0,0,fun z hz => ?_⟩
  have hβ := (show Weights S β from ⟨K,hk,hb⟩).nonneg z hz
  have hf := (form_bound M z).trans (mul_le_mul_of_nonneg_left (hb z hz) h₀)
  rw [← mul_assoc] at hf
  have hl := hf.trans (mul_le_mul_of_nonneg_right hm.le hβ)
  unfold M at hl
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hn,
    inv_mul_le_iff₀ hn] at hl
  rw [dotProduct_zero,add_zero,sub_zero]
  exact hl.trans (calc
    (b-a)*(ε*β z) = 2*(ε/2*(b-a))*β z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) hβ)

theorem exact_directory (hb : Weights S β) (h : Catalogue D E S a b c) (hd : 0 ≤ d) :
    Directory β d D E S a b c := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U,fun p z hz r => ?_⟩
  have move (X : Tide) : Reach (g X) (co a (r-d*β z) z) (co a r z) :=
    reach_vertical X rfl rfl (sub_le_self r (mul_nonneg hd (hb.nonneg z hz)))
  exact ⟨fun h => (move E).trans ((hU p z hz r).mp h),
    fun h => (move D).trans ((hU p z hz r).mpr h)⟩

theorem rough {r : Allowance} (hr : ¬ Rate m (r+δ) 1 ε a)
    (hβ : Weights S β) (hw : Valid w) (hδ : Valid δ) (hp : 0 < ε)
    (hd : ∀ᶠ b in 𝓝[>] a, ∀ d ≥ ε/2*(b-a), Directory β d D E S a b b)
    (ht : r = 0 ∨ (r = w ∧
      Gauge.Whole (fun _ x => ε/2*x^1) D E S a ∧
      Gauge.Whole (fun _ x => ε/2*x^1) E D S a)) :
    Compares m β w δ D E S a := by
  have hm {A B : Tide} (hf : ∀ᶠ b in 𝓝[>] a,
      ∀ d ≥ ε/2*(b-a), Directory β d A B S a b b)
      (hx : r = 0 ∨ (r = w ∧ Gauge.Whole (fun _ x => ε/2*x^1) A B S a))
      (U : Set ℝ) (hU : U ∈ 𝓝[>] a) :
      ∀ᶠ b in 𝓝[>] a, ¬ (r+δ) a (b-a) < ε*(b-a)^1 →
        ∃ c ∈ U, Directory β (δ a (b-a)) A B S a b c ∧ |c-b| ≤ w a (b-a) := by
    have hu : ∀ᶠ b in 𝓝[>] a, 0 < r a (b-a) →
        r = w ∧ ∃ c ∈ U, Directory β (δ a (b-a)) A B S a b c ∧ |c-b| ≤ ε/2*(b-a) := by
      rcases hx with h₀|⟨he,h⟩
      · exact Eventually.of_forall fun _ hb => (by simp [h₀] at hb)
      filter_upwards [h U hU,self_mem_nhdsWithin] with b hb he'
      intro _
      obtain ⟨c,hc,hc',hv⟩ := hb
      exact ⟨he,c,hc,exact_directory hβ hc' (hδ _ _ (sub_pos.mpr he')),by simpa using hv⟩
    filter_upwards [hf,hU,hu,self_mem_nhdsWithin] with b hb hy hv he
    intro hn
    have hh := sub_pos.mpr (show a < b from he)
    rw [Pi.add_apply,Pi.add_apply,pow_one] at hn
    by_cases h : ε/2*(b-a) ≤ δ a (b-a)
    · exact ⟨b,hy,hb _ h,by simpa using hw _ _ hh⟩
    have hi : ε/2*(b-a) ≤ r a (b-a) := by linarith
    obtain ⟨hr',c,hc,hc',hc''⟩ := hv (lt_of_lt_of_le (by positivity) hi)
    exact ⟨c,hc,hc',hc''.trans (by rwa [← hr'])⟩
  have hi := hm hd (ht.imp_right fun h => ⟨h.1,h.2.1⟩)
  cases m with
  | weak =>
    intro he
    obtain ⟨p,hp',q,hq,hl⟩ := eventually_prod_iff.mp he
    have hy := duration_often (not_eventually.mp hr) a
    obtain ⟨b,hb,hb',hu⟩ := (hy.and_eventually (hp'.and (hi {c | q c} hq))).exists
    obtain ⟨c,hc,hc',hv⟩ := hu hb
    exact hl hb' hc ⟨hc'.shared,hv⟩
  | full =>
    have hy := (duration a).eventually (not_frequently.mp hr)
    have hj := hm (A := E) (B := D) (hd.mono fun _ hh _ hv => (hh _ hv).symm)
      (ht.imp_right fun h => ⟨h.1,h.2.2⟩)
    exact ⟨fun U hU => Eventually.mp hy (hi U hU),fun U hU => Eventually.mp hy (hj U hU)⟩

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

theorem DeterminesVacuum.test (h : DeterminesVacuum m β w δ S T)
    (hw : Valid w) (hδ : Valid δ) {r : Allowance} (hr : Reposition S β w δ r) :
    VacuumTest m r S T :=
  fun _ _ hd he hh => h _ _ hd he
    (hr.same hw hδ hd.1.continuous hd.2.1 he.1.continuous he.2.1 hh)

theorem circular_model (hs : HarmonicSites S) (hc : Cocircular S) (hM : Shadow S M L)
    {f r : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hr : ContDiff ℝ ∞ r)
    (hp : 0 < f a) (hu : 0 < r a) (he : |f a/r a-1| < ε/2) :
    Gauge.Whole (fun _ x => ε/2*x^1) (fun s => f s • M) (fun s => r s • M) S a := by
  have hi : M ∉ invisible S := fun h' => hM.2.2.1 (hs _ hM.1 hM.2.1 h')
  obtain ⟨U,hU,hz⟩ := dual_separate hi
  refine whole_from_drift (n := 1) (hM.covers hf.continuous hr.continuous hp hu) ?_ he
  intro F hF
  obtain ⟨G,hG⟩ := signal_curve (hf.continuous.smul continuous_const) (polarized_symm hM.1 f) a
  obtain ⟨H,hH⟩ := signal_curve (hr.continuous.smul continuous_const) (polarized_symm hM.1 r) a
  have hh := circular_lapse hF hG hH hz (hz _ ((cocircular_iff _).mp hc)) (by simpa [hU] using hu)
  simpa only [map_smul,hU,smul_eq_mul,mul_one] using hh

theorem DeterminesVacuum.linear (h : DeterminesVacuum m β w δ S T)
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
  obtain ⟨f,x,hf,hx',hg,hh'⟩ := pulse hv hh
  let j (t : ℝ) := 1 + f t
  let i (_ : ℝ) := (1:ℝ)
  have hj : ContDiff ℝ ∞ j := contDiff_const.add hf
  have hi' : ContDiff ℝ ∞ i := contDiff_const
  have hm (a : ℝ) : 0 < j a := add_pos_of_pos_of_nonneg one_pos (hg a).1
  have hd := vacuum_polarized hs hz hi'
  have hy := vacuum_polarized hs hz hj
  have hv := (h.test hw hδ (Or.inl ⟨rfl,hb⟩)).standard hw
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
    exact Or.inr ⟨h₀,circular_model hv.1 hc hL hi' hj one_pos (hm a) hu.1,
      circular_model hv.1 hc hL hj hi' (hm a) one_pos hu.2.1⟩
  have hh := congrFun (h _ _ hd hy hs') x
  have he : f x • M = 0 := by
    change (1:ℝ) • M = (1 + f x) • M at hh
    rw [add_smul] at hh
    exact left_eq_add.mp hh
  exact smul_ne_zero hx'.ne' hn he

end Gravity.Plane.Readout
end

noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

theorem vacuum_classification (hw : Valid w) (hδ : Valid δ) (hb : Weights S β)
    (m : Mode) (T : Set ℝ) :
    DeterminesVacuum m β w δ S T ↔ VacuumCriterion m w δ S T := by
  refine ⟨?_,vacuum_sufficient hw hδ⟩
  intro h
  have hh := (h.test hw hδ (Or.inl ⟨rfl,hb⟩)).standard hw
  by_cases hq : QuadraticSites S
  · have hs : (!![1,0;0,-1] : Mat 2).IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hz : (!![1,0;0,-1] : Mat 2).trace = 0 := by simp [trace_fin_two]
    have hn : (!![1,0;0,-1] : Mat 2) ≠ 0 := by
      intro hx
      have hv := congrArg (fun M : Mat 2 => M 0 0) hx
      simp at hv
    have hf := h.linear (r := 0) hw hδ hb hs hz hn (Or.inl rfl)
    rw [zero_add] at hf
    exact Or.inl ⟨hq,hf⟩
  by_cases hc : Cocircular S
  · obtain ⟨M,L,hM⟩ := quadratic_shadow hq
    exact Or.inr (Or.inr ⟨hc,hh.1.minimum,h.linear hw hδ hb hM.1 hM.2.1
      hM.2.2.1 (Or.inr ⟨rfl,hc,L,hM⟩)⟩)
  obtain ⟨r,hr,hp,hi⟩ := reduced (m := m) (T := T) hw δ hb hc
  exact Or.inr (Or.inl ⟨hh.1,hi 3 ((h.test hw hδ hp).noncircular hr hq hc)⟩)

theorem readout_classification (m : Mode) (hw : Valid w) (hδ : Valid δ)
    (hk : 0 < κ) (hb : Weights S β) (T : Set ℝ) :
    (DeterminesVacuum m β w δ S T ↔ VacuumCriterion m w δ S T) ∧
    (DeterminesSource m β w δ κ S T ↔ EnergyCriterion m (effective w δ) S T) ∧
    (Determines m β w δ S T ↔ EnergyCriterion m (effective w δ) S T) :=
  ⟨vacuum_classification hw hδ hb m T,energy_classification hk hw hδ hb m T⟩

theorem finite_readout (m : Mode) (hw : Valid w) (hδ : Valid δ)
    (hk : 0 < κ) (hf : S.Finite) (T : Set ℝ) :
    (DeterminesVacuum m (fun _ => 1) w δ S T ↔ VacuumCriterion m w δ S T) ∧
    (DeterminesSource m (fun _ => 1) w δ κ S T ↔ EnergyCriterion m (effective w δ) S T) ∧
    (Determines m (fun _ => 1) w δ S T ↔ EnergyCriterion m (effective w δ) S T) :=
  readout_classification m hw hδ hk (finite_weights hf) T

end Gravity.Plane.Readout
end

/-!
Sharpness of the joint budget. For complete directories each
separate imperfection can be tolerated. When both are present,
the accurate duration windows can have empty intersection.
-/
noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

def slip : Allowance := fun _ h => h^6 + h * (Real.cos (Real.pi/h))^2

theorem slip_positive (a h : ℝ) (hp : 0 < h) : 0 < slip a h := by
  unfold slip
  positivity

theorem slip_valid : Valid slip := fun a h hp => (slip_positive a h hp).le

theorem slip_full (ht : Dense T) : Gauge.Fine .full (effective 0 slip) 7 T := by
  intro ε hp
  apply ht.mono
  intro a ha
  refine ⟨ha,?_⟩
  intro hh
  obtain ⟨r,hr,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  change 0 < r at hr
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / min r ε)
  let x := 1 / ((1/2:ℝ)+n)
  have hx : 0 < x := by unfold x; positivity
  have hl : x < min r ε := (one_div_lt (by positivity : (0:ℝ) < 1/2+n)
    (lt_min hr hp)).mpr (by linarith)
  apply hq ⟨hx,(lt_min_iff.mp hl).1⟩
  have he : Real.cos (Real.pi/x) = 0 := by
    rw [show Real.pi/x = Real.pi/2+n*Real.pi by unfold x; field_simp,
      Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]
  simp only [effective,slip,he,Pi.zero_apply,mul_zero,zero_add,add_zero,zero_pow (by decide : 2 ≠ 0)]
  convert mul_lt_mul_of_pos_right (lt_min_iff.mp hl).2 (pow_pos hx 7) using 1
  ring

theorem total_failure (T : Set ℝ) : ¬ Gauge.Fine .full (effective swing slip) 3 T := by
  intro h
  obtain ⟨a,_,hv⟩ := (h 1 one_pos).nonempty
  apply hv
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hh : effective swing slip a x = 2*x^8+x^3 := by
    unfold effective swing slip
    linear_combination x^3 * Real.sin_sq_add_cos_sq (Real.pi/x)
  rw [hh,one_mul]
  linarith [show 0 ≤ x^8 by positivity]

theorem separated_errors (hk : 0 < κ) (ht : Dense T) :
    DeterminesSource .full (fun _ => 1) swing 0 κ oblique T ∧
    DeterminesSource .full (fun _ => 1) 0 slip κ oblique T ∧
    ∀ S : Set (FieldVec 2), S.Finite →
      ¬ DeterminesSource .full (fun _ => 1) swing slip κ S T := by
  have h₀ : Valid 0 := fun _ _ _ => le_rfl
  have he : effective swing 0 = swing := by funext a h; simp [effective]
  refine ⟨(sufficient h₀ (Or.inr ⟨oblique_resolves,by rw [he]; exact swing_full ht⟩)).source hk,
    (sufficient slip_valid (Or.inr ⟨oblique_resolves,slip_full ht⟩)).source hk,?_⟩
  intro S hs hn
  have hx := (finite_readout .full swing_valid slip_valid hk hs T).2.1.mp hn
  rcases hx with ⟨_,hf⟩|⟨_,hf⟩
  · exact total_failure T hf
  exact total_failure T (hf.lower (by decide))

end Gravity.Plane.Readout
end

/-!
The weight hypothesis is substantive. On the full transverse plane
any finite absolute vertical error leaves the quadratic coefficient
exactly determined by the unbounded family of measurements.
-/
noncomputable section
namespace Gravity.Plane.Readout
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H X : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {w δ : Allowance}
    {β : FieldVec 2 → ℝ}

theorem absolute_unbounded (h : Residual Set.univ (fun _ => 1) d M) :
    VanishesModuloAffine Set.univ M := by
  obtain ⟨k,y,hv⟩ := h
  refine ⟨0,0,fun z _ => ?_⟩
  rw [dotProduct_zero,add_zero]
  let q := z ⬝ᵥ (M *ᵥ z)
  have he (t : ℝ) : |t^2*q| ≤ |k|+2*d := by
    have h₁ := hv (t • z) trivial
    have h₂ := hv ((-t) • z) trivial
    simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_one,abs_le] at h₁ h₂
    unfold q
    rw [abs_le]
    constructor <;> linarith [le_abs_self k,neg_le_abs k]
  by_contra hn
  have hp := abs_pos.mpr (show q ≠ 0 from hn)
  let r := (|k|+2*d)/|q|+1
  have hr : 0 < r := add_pos_of_nonneg_of_pos
    (div_nonneg ((abs_nonneg _).trans (he 0)) hp.le) one_pos
  have hh := he (Real.sqrt r)
  rw [Real.sq_sqrt hr.le,abs_mul,abs_of_pos hr] at hh
  unfold r at hh
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  linarith

theorem unbounded_pair (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (hu : ∀ t, (E t).IsSymm)
    (h : Same m (fun _ => 1) w δ D E Set.univ T) :
    Paired m w D E Set.univ T := by
  intro a ha
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he hu a
  have step {A B C J : Tide} (hi : SignalCurve A a C) (hj : SignalCurve B a J)
      (hx : AllWindows (fun _ => 1) w δ A B Set.univ a) : Gauge.Whole w A B Set.univ a := by
    intro U hU
    filter_upwards [hi.2.2,hx (U ∩ {c | Signal B a c (J c)}) (inter_mem hU hj.2.2)]
      with b hb ht
    obtain ⟨c,⟨hc,hc'⟩,hv,hw⟩ := ht
    exact ⟨c,hc,hb.catalogue hc' (absolute_unbounded (hv.shared.residual hb hc')),hw⟩
  have hx := h a ha
  cases m with
  | full => exact ⟨step hG hH hx.1,step hH hG hx.2⟩
  | weak =>
    intro ht
    apply hx
    filter_upwards [ht,tendsto_fst.eventually hG.2.2,tendsto_snd.eventually hH.2.2]
      with p hp hb hc
    rintro ⟨hv,hw⟩
    exact hp ⟨(hb.catalogue hc (absolute_unbounded (hv.residual hb hc))).shared,hw⟩

theorem unbounded_joint (hk : 0 < κ) (ht : Dense T) :
    DeterminesSource .full (fun _ => 1) swing slip κ Set.univ T := by
  have hq : QuadraticSites (Set.univ : Set (FieldVec 2)) :=
    fun M k y hM hv => sum_quadratic 2 M k y hM fun z _ => hv z trivial
  have hc := (arbitrary_timing .full swing_valid hk Set.univ T).2.mpr
    (Or.inl ⟨hq,(swing_full ht).lower (by decide)⟩)
  intro D E A B hd he h
  exact hc D E A B hd he
    (unbounded_pair hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 h)

end Gravity.Plane.Readout
end
