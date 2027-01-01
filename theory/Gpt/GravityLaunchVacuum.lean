import Gpt.GravityLaunch
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Gpt.GravityAuditPlaneRegular
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Phase sampling for vacuum plane waves

The main statements are `vacuum_sampling_iff`, `asynchronous_iff`,
`vacuum_optimum` and `asynchronous_optimum`. Actual Einstein components
and all partial derivatives are part of the vacuum requirement. No
assumption is made about conjugate points far from the launch time.
-/

/-!
Two-dimensional trace-free screens. The quarter-turn negates the
tide. Its other reflection symmetry forces the odd part of each
local source quadratic to be proportional to that same tide.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {a b : ℝ} {M A : Mat 2} {D E : ℝ → Mat 2} {S : Set (FieldVec 2)}

def quarter : Mat 2 := Matrix.of fun i j =>
  if i = j then 0 else if i = 0 then -1 else 1

theorem quarter_unit : quarterᵀ * quarter = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quarter,Matrix.mul_apply,Fin.sum_univ_two,Function.swap]

theorem trace_entries (hs : M.IsSymm) (hz : M.trace = 0) :
    M 1 1 = -M 0 0 ∧ M 1 0 = M 0 1 := by
  rw [trace_fin_two] at hz
  exact ⟨by linarith,hs.apply 0 1⟩

theorem quarter_neg (hs : M.IsSymm) (hz : M.trace = 0) : quarterᵀ * M * quarter = -M := by
  obtain ⟨h₁,h₂⟩ := trace_entries hs hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarter,Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂]

theorem trace_ne (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0) :
    M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := trace_entries hs hz
  apply hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h.1,h.2]

theorem trace_reflection (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (c • M)ᵀ * (c • M) = 1 := by
  let s := (M 0 0)^2 + (M 0 1)^2
  have hp : 0 < s := by
    rcases trace_ne hs hz hn with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have he : Mᵀ * M = s • (1 : Mat 2) := by
    obtain ⟨h₁,h₂⟩ := trace_entries hs hz
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂,s] <;> ring
  refine ⟨(Real.sqrt s)⁻¹,by positivity,?_⟩
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,← sq,
    inv_pow,Real.sq_sqrt hp.le,inv_smul_smul₀ hp.ne']

theorem trace_alignment (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    (ha : A.IsSymm) (hc : A * M = M * A) :
    ∃ k : ℝ, A - quarterᵀ * A * quarter = k • M := by
  obtain ⟨h₁,h₂⟩ := trace_entries hs hz
  have h₃ : A 1 0 = A 0 1 := ha.apply 0 1
  have he : (A 0 0 - A 1 1)*M 0 1 = (2*A 0 1)*M 0 0 := by
    have hh := congrArg (fun N => N 0 1) hc
    simp only [Matrix.mul_apply,Fin.sum_univ_two,h₁] at hh
    linarith
  have hm : ∃ k : ℝ, A 0 0 - A 1 1 = k * M 0 0 ∧ 2 * A 0 1 = k * M 0 1 := by
    rcases trace_ne hs hz hn with h|h
    · refine ⟨(A 0 0-A 1 1)/M 0 0,(div_mul_cancel₀ _ h).symm,?_⟩
      rw [div_mul_eq_mul_div,eq_div_iff h]
      exact he.symm
    · refine ⟨(2*A 0 1)/M 0 1,?_,(div_mul_cancel₀ _ h).symm⟩
      rw [div_mul_eq_mul_div,eq_div_iff h]
      exact he
  obtain ⟨k,hk,hk'⟩ := hm
  refine ⟨k,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,quarter,h₁,h₂,h₃] <;> linarith

theorem polarized_symm (hs : M.IsSymm) (f : ℝ → ℝ) (t : ℝ) :
    (f t • M).IsSymm := by rw [Matrix.IsSymm,transpose_smul,hs.eq]

theorem reflection_commutes (f : ℝ → ℝ) (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    (ha : A.IsSymm) (hf : ∀ z, flight (Reach (g (fun s => f s • M))) a b z 0 = z ⬝ᵥ (A *ᵥ z)) :
    A * M = M * A := by
  obtain ⟨c,hc,hu⟩ := trace_reflection hs hz hn
  let Q := c • M
  have he : inFrame Q (fun s => f s • M) = (fun s => f s • M) := by
    funext t
    have hh : M * Q = Q * M := by unfold Q; rw [Matrix.smul_mul,Matrix.mul_smul]
    rw [inFrame,show Qᵀ * (f t • M) = f t • (Qᵀ * M) from Matrix.mul_smul _ _ _,
      Matrix.smul_mul,Matrix.mul_assoc,hh,← Matrix.mul_assoc,
      show Qᵀ * Q = 1 from hu,one_mul]
  have hi : A = Qᵀ * A * Q := by
    refine symmetric_ext ha (inFrame_symm (E := fun _ => A) (fun _ => ha) Q a) ?_
    intro z
    have hh := rotated_flight (D := fun s => f s • M) (polarized_symm hs f) (Q := Q) hu a b z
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

theorem trace_ambiguous (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    (hm : VanishesModuloAffine S M) {f : ℝ → ℝ} (hcont : Continuous f) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, SharedReading (fun s => f s • M) (fun s => -(f s • M)) S a b b := by
  have hd : Continuous (fun s => f s • M) := hcont.smul continuous_const
  have he : Continuous (fun s => -(f s • M)) := hd.neg
  have hs' := polarized_symm hs f
  have ht : ∀ s, (-(f s • M)).IsSymm := fun s => (hs' s).neg
  obtain ⟨l,r,D,hr,h₀,h₁,h₂,h₃⟩ := patch_model hd hs' a
  obtain ⟨B,hB⟩ := (whole_iff_disconjugate h₀ h₁).mpr h₂
  filter_upwards [reading_affine_near hd hs' he ht S a,
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr.2,Subset.rfl⟩] with b hgap hb
  obtain ⟨A,hA,hf⟩ := arrival_matrix h₀ h₁ hB h₂ hb.1
  rw [← flight_replace (h₃.mono (Icc_subset_Ioo hr.1 hb.2))] at hf
  obtain ⟨c,hc⟩ := trace_alignment hs hz hn hA (reflection_commutes f hs hz hn hA hf)
  have heq : inFrame quarter (fun s => f s • M) = (fun s => -(f s • M)) := by
    funext t
    rw [inFrame,Matrix.mul_smul,Matrix.smul_mul,quarter_neg hs hz,smul_neg]
  obtain ⟨k,v,hv⟩ := hm
  apply hgap.mpr
  refine ⟨c*k,c • v,?_⟩
  intro z hz
  rw [← heq,rotated_flight hs' quarter_unit,hf,hf,← inFrame_dot,← dotProduct_sub,← sub_mulVec,hc,
    smul_mulVec,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,hv z hz,mul_add]

end Gravity.Plane
end

/-!
Five lines are necessary and sufficient for the four-dimensional
trace-free local problem. The scalar term removed by the field
equation saves one quadratic coefficient.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b : ℝ} {M : Mat n} {D E : ℝ → Mat n} {S : Set (FieldVec n)}

def HarmonicSites (S : Set (FieldVec n)) : Prop :=
  ∀ M : Mat n, M.IsSymm → M.trace = 0 → VanishesModuloAffine S M → M = 0

theorem SharedGerm.tracefree (h : SharedGerm D E S a) (hq : HarmonicSites S)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E)
    (ht : ∀ t, (E t).IsSymm) (hz : (D a).trace = (E a).trace) : D a = E a :=
  sub_eq_zero.mp (hq _ ((hs a).sub (ht a)) (by rw [trace_sub,hz,sub_self])
    (h.defect hd hs he ht))

def harmonicEvaluation (S : Set (FieldVec 2)) :
    LaunchCode 2 →ₗ[ℝ] (↥S → ℝ) × ℝ :=
  (quadraticEvaluation S).prod ((traceLinearMap (Fin 2) ℝ ℝ).comp
    (codeLinearMap 2).toLinearMap)

variable {T : Set (FieldVec 2)}

theorem HarmonicSites.affine (h : HarmonicSites T) (k : ℝ) (r : FieldVec 2)
    (hr : ∀ z ∈ T, k + z ⬝ᵥ r = 0) : k = 0 ∧ r = 0 := by
  let L : Mat 2 := !![-2*r 0*r 1, (r 0)^2-(r 1)^2; (r 0)^2-(r 1)^2, 2*r 0*r 1]
  have hl : L = 0 := by
    refine h L ?_ ?_ ⟨0,![2*k*r 1,-2*k*r 0],?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [L]
    · simp [L,trace_fin_two]
    intro z hz
    have hh := hr z hz
    simp [L,dotProduct,Matrix.mulVec,Fin.sum_univ_two] at hh ⊢
    linear_combination 2*(z 1*r 0-z 0*r 1)*hh
  have ha : -2*r 0*r 1 = 0 := congrArg (fun A => A 0 0) hl
  have hb : (r 0)^2-(r 1)^2 = 0 := congrArg (fun A => A 0 1) hl
  have h₀ : r 0 = 0 ∧ r 1 = 0 := by
    rcases mul_eq_zero.mp ha with he|he
    · have h₁ : r 0 = 0 := by linarith
      exact ⟨h₁,by rw [h₁] at hb; nlinarith⟩
    · exact ⟨by rw [he] at hb; nlinarith,he⟩
  have hr' : r = 0 := by
    funext i
    fin_cases i
    · exact h₀.1
    exact h₀.2
  refine ⟨?_,hr'⟩
  by_contra hk
  let A : Mat 2 := !![1,0;0,-1]
  have ha' : A = 0 := by
    refine h A ?_ ?_ ⟨0,0,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · simp [A,trace_fin_two]
    intro z hz
    exact (hk (by simpa [hr'] using hr z hz)).elim
  exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun X => X 0 0) ha')

theorem HarmonicSites.minimum (h : HarmonicSites T) : (5 : ENat) ≤ T.encard := by
  classical
  by_cases hf : T.Finite
  · let := hf.fintype
    have hi : Function.Injective (harmonicEvaluation T) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro p hp
      have hh : ∀ z ∈ T, z ⬝ᵥ (coefficientMatrix p *ᵥ z) =
          p (Sym2.mk none none) + z ⬝ᵥ coefficientLinear p := fun z hz =>
        sub_eq_zero.mp (congrFun (congrArg Prod.fst hp) ⟨z,hz⟩)
      have hm := h _ (coefficient_symm p) (congrArg Prod.snd hp) ⟨_,_,hh⟩
      have he := h.affine (p (Sym2.mk none none)) (coefficientLinear p)
        (fun z hz => by rw [← hh z hz,hm,zero_mulVec,dotProduct_zero])
      apply (sum_quadratic 2).eval_injective
      rw [map_zero]
      funext z
      change z.val ⬝ᵥ (coefficientMatrix p *ᵥ z.val) -
        (p (Sym2.mk none none) + z.val ⬝ᵥ coefficientLinear p) = 0
      rw [hm,he.1,he.2,zero_mulVec,dotProduct_zero,add_zero,sub_zero]
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp only [LaunchCode,Module.finrank_pi,Module.finrank_prod,Module.finrank_self,
      PairIndex,Sym2.card,Fintype.card_option,Fintype.card_fin] at hh
    have hl : 5 ≤ Fintype.card T := by
      norm_num [Nat.choose] at hh
      rw [Set.fintypeCard_eq_ncard]
      omega
    rw [Set.encard,ENat.card_eq_coe_fintype_card]
    exact_mod_cast hl
  · rw [Infinite.encard_eq hf]
    exact le_top

def fiveSites : Set (FieldVec 2) :=
  {![0,0],![1,0],![-1,0],![0,1],![1,1]}

theorem five_harmonic : HarmonicSites fiveSites := by
  rintro M hs hz ⟨k,r,h⟩
  obtain ⟨h₀,h₁⟩ := trace_entries hs hz
  have e₀ := h ![0,0] (by simp [fiveSites])
  have e₁ := h ![1,0] (by simp [fiveSites])
  have e₂ := h ![-1,0] (by simp [fiveSites])
  have e₃ := h ![0,1] (by simp [fiveSites])
  have e₄ := h ![1,1] (by simp [fiveSites])
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two] at e₀ e₁ e₂ e₃ e₄
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

theorem five_count : fiveSites.encard = 5 := by
  refine le_antisymm ?_ five_harmonic.minimum
  unfold fiveSites
  calc
    _ ≤ _ := encard_insert_le _ _
    _ ≤ _ := add_le_add_left (encard_insert_le _ _) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1) 1
    _ = _ := by rw [encard_singleton]; norm_num

end Gravity.Plane
end

/-!
Sharp local recovery in vacuum with remote caustics allowed.
An insufficient array misses the relative sign of two separated
wave packets. No fixed linear mixing of the screen matrix can repair
this ambiguity, even after an arbitrary change of phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b : ℝ} {M A : Mat 2} {D E : ℝ → Mat 2} {S : Set (FieldVec 2)}

def VacuumProfile (D : ℝ → Mat 2) : Prop :=
  ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
  AllPartials (g D) (inverse D) ∧
    ∀ p : Point 2, ∀ i j, einstein (g D) (inverse D) p i j = 0

theorem vacuum_profile_iff (D : ℝ → Mat 2) :
    VacuumProfile D ↔ ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ ∀ t, (D t).trace = 0 := by
  unfold VacuumProfile
  apply and_congr_right
  intro hd
  apply and_congr_right
  intro hs
  simpa only [mem_univ,forall_const] using vacuum_regular_iff (hd.of_le (by simp)) hs univ

theorem VacuumProfile.geometry (h : VacuumProfile D) :
    Brinkmann (g D) (inverse D) ∧ Complete (g D) (inverse D) ∧
      nullRay (g D) (inverse D) (axis 2) (fun _ => tangent 2) ∧
      rayTidal (g D) (inverse D) (axis 2) (fun _ => tangent 2) = D := by
  have hb : Brinkmann (g D) (inverse D) := ⟨D,h.1,h.2.1,rfl,rfl⟩
  have hc := h.1.differentiable (by simp)
  exact ⟨hb,hb.complete,axis_ray hc h.2.1,axis_tidal hc h.2.1⟩

theorem vacuum_polarized (hs : M.IsSymm) (hz : M.trace = 0) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : VacuumProfile (fun s => f s • M) := by
  apply (vacuum_profile_iff _).mpr
  exact ⟨hf.smul contDiff_const,polarized_symm hs f,fun _ => by rw [trace_smul,hz,smul_zero]⟩

def samePulse (t : ℝ) : ℝ := echoPulse (-6) t + echoPulse 0 t

def flippedPulse (t : ℝ) : ℝ := echoPulse (-6) t - echoPulse 0 t

theorem paired_pulses (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    (hm : VanishesModuloAffine S M) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a,
      SharedReading (fun s => samePulse s • M) (fun s => flippedPulse s • M) S a b b := by
  rcases lt_or_ge a 0 with ha|ha
  · filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨0,ha,Subset.rfl⟩] with b hb
    have hu : EqOn (fun s => flippedPulse s • M) (fun s => samePulse s • M) (Icc a b) := by
      intro t ht
      have hh := pulse_far (a := 0) (t := t) (Or.inl (by linarith [hb.2,ht.2]))
      simp only [flippedPulse,samePulse,hh,sub_zero,add_zero]
    rw [shared_replace (show EqOn (fun s => samePulse s • M) (fun s => samePulse s • M) (Icc a b) from fun _ _ => rfl) hu]
    exact ⟨0,0,0,0,fun _ _ _ => Iff.rfl⟩
  have hc : Continuous samePulse := (echo_smooth (-6)).continuous.add (echo_smooth 0).continuous
  filter_upwards [trace_ambiguous hs hz hn hm hc a] with b hb
  have hu : EqOn (fun s => flippedPulse s • M) (fun s => -(samePulse s • M)) (Icc a b) := by
    intro t ht
    have hh := pulse_far (a := -6) (t := t) (Or.inr (by linarith [ht.1]))
    simp only [flippedPulse,samePulse,hh,zero_sub,zero_add,neg_smul]
  rw [shared_replace (show EqOn (fun s => samePulse s • M) (fun s => samePulse s • M) (Icc a b) from fun _ _ => rfl) hu]
  exact hb

theorem sign_obstruction (hn : M ≠ 0)
    (U : ℝ → ℝ) (L : Mat 2 →ₗ[ℝ] Mat 2) :
    ¬ ∀ t, flippedPulse t • M = L (samePulse (U t) • M) := by
  intro h
  have hp (t : ℝ) : 0 ≤ samePulse t :=
    add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have he : flippedPulse (-3) = 1 := by
    have hf := pulse_far (a := 0) (t := -3) (Or.inl (by norm_num))
    have hg := echo_peak (-6)
    norm_num at hg
    rw [flippedPulse,hf,hg,sub_zero]
  have hf : flippedPulse 3 = -1 := by
    have hg := pulse_far (a := -6) (t := 3) (Or.inr (by norm_num))
    have hi := echo_peak 0
    rw [zero_add] at hi
    rw [flippedPulse,hg,hi,zero_sub]
  have hx := h (-3)
  have hy := h 3
  rw [he,one_smul,map_smul] at hx
  rw [hf,neg_smul,one_smul,map_smul] at hy
  have hv : (samePulse (U (-3)) + samePulse (U 3)) • L M = 0 := by
    rw [add_smul,← hx,← hy,add_neg_cancel]
  rcases smul_eq_zero.mp hv with hr|hr
  · have hh : samePulse (U (-3)) = 0 := by linarith [hp (U (-3)),hp (U 3)]
    exact hn (by rw [hx,hh,zero_smul])
  exact hn (by rw [hx,hr,smul_zero])

/-- Launch times belong to T. The matched receivers can be chosen
anew for each pair of labels. -/
def VacuumRecovery (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : ℝ → Mat 2, VacuumProfile D → VacuumProfile E →
    (∀ a ∈ T, SharedGerm D E S a) → D = E

/-- An adversary sees all possible receiver readings at every
sufficiently short flight time. The matching bijection at a given
pair of times need not be the same as the one at any other pair. -/
def VacuumCatalogueRecovery (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : ℝ → Mat 2, VacuumProfile D → VacuumProfile E →
    (∀ a ∈ T, ∀ᶠ b in 𝓝[>] a, Catalogue D E S a b b) → D = E

variable {T : Set ℝ}

theorem HarmonicSites.recover (h : HarmonicSites S) (ht : Dense T) :
    VacuumRecovery S T := by
  intro D E hd he hh
  obtain ⟨hd₁,hd₂,hd₃⟩ := (vacuum_profile_iff _).mp hd
  obtain ⟨he₁,he₂,he₃⟩ := (vacuum_profile_iff _).mp he
  have eq : EqOn D E T := fun a ha =>
    (hh a ha).tracefree h hd₁.continuous hd₂ he₁.continuous he₂ ((hd₃ a).trans (he₃ a).symm)
  exact funext fun a => (isClosed_eq hd₁.continuous he₁.continuous).closure_subset_iff.mpr
    (show T ⊆ {t | D t = E t} from fun _ h' => eq h') (ht a)

theorem VacuumRecovery.catalogues (h : VacuumRecovery S T) :
    VacuumCatalogueRecovery S T := by
  intro D E hd he hh
  exact h _ _ hd he (fun a ha => ((hh a ha).mono fun _ hb => hb.shared).frequently)

theorem vacuum_ambiguity (h : ¬ HarmonicSites S) :
    ∃ D E : ℝ → Mat 2, VacuumProfile D ∧ VacuumProfile E ∧
      (∀ t, 4 < |t| → D t = 0 ∧ E t = 0) ∧
      (∀ a, ∀ᶠ b in 𝓝[>] a, Catalogue D E S a b b) ∧
      ∀ (U : ℝ → ℝ) (L : Mat 2 →ₗ[ℝ] Mat 2), ¬ ∀ t, E t = L (D (U t)) := by
  unfold HarmonicSites at h
  push Not at h
  obtain ⟨M,hs,hz,hm,hn⟩ := h
  have hd : VacuumProfile (fun s => samePulse s • M) :=
    vacuum_polarized hs hz ((echo_smooth (-6)).add (echo_smooth 0))
  have he : VacuumProfile (fun s => flippedPulse s • M) :=
    vacuum_polarized hs hz ((echo_smooth (-6)).sub (echo_smooth 0))
  refine ⟨_,_,hd,he,?_,?_,sign_obstruction hn⟩
  · intro t ht
    have h₁ : EchoExterior (-6) t := by
      rcases lt_abs.mp ht with h|h
      · right; linarith
      · left; linarith
    have h₂ : EchoExterior 0 t := by
      rcases lt_abs.mp ht with h|h
      · right; linarith
      · left; linarith
    simp [samePulse,flippedPulse,pulse_far h₁,pulse_far h₂]
  · intro a
    filter_upwards [paired_pulses hs hz hn hm a,
      local_catalogue hd.1.continuous hd.2.1 he.1.continuous he.2.1 S a] with b hb hh
    exact hh.mp hb

theorem VacuumCatalogueRecovery.harmonic (h : VacuumCatalogueRecovery S T) :
    HarmonicSites S := by
  by_contra hn
  obtain ⟨D,E,hd,he,_,hh,hne⟩ := vacuum_ambiguity hn
  have hde := h _ _ hd he fun a _ => hh a
  exact hne id LinearMap.id fun t => (congrFun hde t).symm

theorem VacuumCatalogueRecovery.dense (h : VacuumCatalogueRecovery S T) :
    Dense T := by
  intro x
  by_contra hx
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure T)ᶜ from hx))
  let f : ContDiffBump x := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let M : Mat 2 := !![1,0;0,-1]
  have hs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : M.trace = 0 := by norm_num [M,trace_fin_two]
  let D := fun t => f t • M
  have hd : VacuumProfile D := vacuum_polarized hs hz f.contDiff
  have he : VacuumProfile 0 := (vacuum_profile_iff _).mpr
    ⟨contDiff_const,fun t => by simp [IsSymm],fun _ => by simp⟩
  have hn : D ≠ 0 := by
    intro heq
    have hf : f x = 1 := by
      apply f.one_of_mem_closedBall
      rw [Metric.mem_closedBall,dist_self]
      exact (le_of_lt f.rIn_pos)
    have hm := congrArg (fun N => N 0 0) (congrFun heq x)
    norm_num [D,M,hf] at hm
  apply hn
  apply h _ _ hd he
  intro a ha
  have hu : δ/2 < dist a x := by
    have hl : δ ≤ dist a x := le_of_not_gt fun h' => hi (Metric.mem_ball.mpr h') (subset_closure ha)
    linarith
  obtain ⟨l,r,hr,hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_lt continuous_const (continuous_id.dist (continuous_const (y := x)))).mem_nhds
      (show a ∈ {t : ℝ | δ/2 < dist t x} from hu))
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr.2,Subset.rfl⟩] with b hb
  have hde : EqOn D 0 (Icc a b) := by
    intro t ht
    have h₀ : δ/2 < dist t x := hc (Icc_subset_Ioo hr.1 hb.2 ht)
    show f t • M = 0
    rw [f.zero_of_le_dist h₀.le,zero_smul]
  refine ⟨Equiv.refl _,fun p z _ r => ?_⟩
  exact reach_eq_on (p := co a r z) (q := co b p.2 p.1) hde

theorem vacuum_sampling_iff (S : Set (FieldVec 2)) (T : Set ℝ) :
    (VacuumRecovery S T ↔ HarmonicSites S ∧ Dense T) ∧
    (VacuumCatalogueRecovery S T ↔ HarmonicSites S ∧ Dense T) :=
  ⟨⟨fun h => ⟨h.catalogues.harmonic,h.catalogues.dense⟩,fun h => h.1.recover h.2⟩,
    ⟨fun h => ⟨h.harmonic,h.dense⟩,fun h => (h.1.recover h.2).catalogues⟩⟩

theorem vacuum_optimum (ht : Dense T) :
    fiveSites.encard = 5 ∧ VacuumRecovery fiveSites T ∧
      ∀ S, VacuumCatalogueRecovery S T → 5 ≤ S.encard :=
  ⟨five_count,five_harmonic.recover ht,fun _ h => h.harmonic.minimum⟩

end Gravity.Plane
end

/-!
Independent short reception times. For a trace-free tide the
quadratic part G of a single past threshold recovers the tide
without access to elapsed time. The expression is
−3 (tr G / 2) times the trace-free part of G.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c : ℝ} {M A B : Mat 2} {D E G H : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ}

/-- The coordinates of the receiver are allowed to depend on
both phases. The signal is the full calibrated sender record. -/
def Signal (D : ℝ → Mat 2) (a b : ℝ) (A : Mat 2) : Prop :=
  A.IsSymm ∧ (∀ z, flight (Reach (g D)) a b z 0 = (z ⬝ᵥ (A *ᵥ z)) / 2) ∧
  ∃ P : Receiver 2 ≃ Receiver 2, ∀ (p : Receiver 2) (z : FieldVec 2) (r : ℝ),
    Reach (g D) (co a r z) (co b p.2 p.1) ↔
      r ≤ (P p).2 + z ⬝ᵥ (P p).1 - (z ⬝ᵥ (A *ᵥ z)) / 2

def regularPart (a : ℝ) (G : ℝ → Mat 2) (t : ℝ) :=
  (t-a)⁻¹ • (G t - (t-a)⁻¹ • (1 : Mat 2))

def SignalCurve (D : ℝ → Mat 2) (a : ℝ) (G : ℝ → Mat 2) : Prop :=
  ContinuousOn G (Ioi a) ∧
  Tendsto (regularPart a G) (𝓝[>] a) (𝓝 ((-(1/3):ℝ) • D a)) ∧
  ∀ᶠ t in 𝓝[>] a, Signal D a t (G t)

theorem signal_curve (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (a : ℝ) :
    ∃ G, SignalCurve D a G := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd hs a
  obtain ⟨J,V,C,W,h⟩ := vertex_pair he a
  refine ⟨sourceMatrix J C,h.continuous ha,?_,?_⟩
  · rw [hi ht]
    exact h.source_limit he ha
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩] with b hb
  obtain ⟨P,hP⟩ := receiver_coordinates he hu ha hb.1
  obtain ⟨h₁,h₂⟩ := h.source he hu ha hb.1
  have heq := hi.mono (Icc_subset_Ioo ht.1 hb.2)
  refine ⟨h₁,fun z => ?_,P,fun p z v => ?_⟩
  · rw [flight_replace heq,h₂]
  rw [reach_eq_on (p := co a v z) (q := co b p.2 p.1) heq,latest_iff he hu ha hb.1,hP,h₂]

theorem Signal.gap (h : Signal D a b A) (h' : Signal E a c B)
    (hr : SharedReading D E S a b c) : VanishesModuloAffine S (A - B) := by
  obtain ⟨P,hP⟩ := h.2.2
  obtain ⟨Q,hQ⟩ := h'.2.2
  obtain ⟨x,y,v,w,hh⟩ := hr
  let p := P (x,v)
  let q := Q (y,w)
  refine ⟨2*(p.2-q.2),(2:ℝ) • (p.1-q.1),?_⟩
  intro z hz
  have he (r : ℝ) : r ≤ p.2 + z ⬝ᵥ p.1 - (z ⬝ᵥ (A *ᵥ z))/2 ↔
      r ≤ q.2 + z ⬝ᵥ q.1 - (z ⬝ᵥ (B *ᵥ z))/2 :=
    (hP (x,v) z r).symm.trans ((hh z hz r).trans (hQ (y,w) z r))
  rw [sub_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  linarith [(he _).mp le_rfl,(he _).mpr le_rfl]

theorem Signal.catalogue (h : Signal D a b A) (h' : Signal E a c B)
    (hg : VanishesModuloAffine S (A - B)) : Catalogue D E S a b c := by
  obtain ⟨k,v,hg⟩ := hg
  obtain ⟨P,hP⟩ := h.2.2
  obtain ⟨Q,hQ⟩ := h'.2.2
  let r := ((1/2:ℝ) • v,k/2)
  let τ : Receiver 2 ≃ Receiver 2 :=
    ⟨fun p => p-r,fun p => p+r,fun _ => sub_add_cancel _ _,fun _ => add_sub_cancel_right _ _⟩
  let F := (P.trans τ).trans Q.symm
  have hf (p : Receiver 2) : Q (F p) = P p - r := Q.apply_symm_apply _
  refine ⟨F,fun p z hz t => ?_⟩
  have hs := hg z hz
  rw [sub_mulVec,dotProduct_sub] at hs
  rw [hP p,hQ (F p),hf,Prod.snd_sub,Prod.fst_sub,dotProduct_sub]
  unfold r
  simp only [dotProduct_smul,smul_eq_mul]
  exact iff_of_eq (congrArg (fun s => t ≤ s) (by linarith))

def halfTrace : Mat 2 →ₗ[ℝ] ℝ := (1/2:ℝ) • traceLinearMap (Fin 2) ℝ ℝ

def freePart : Mat 2 →ₗ[ℝ] Mat 2 :=
  LinearMap.id - halfTrace.smulRight (1 : Mat 2)

theorem halfTrace_apply (A : Mat 2) : halfTrace A = A.trace / 2 := by
  simp [halfTrace,div_eq_mul_inv,mul_comm]

theorem freePart_apply (A : Mat 2) : freePart A = A - halfTrace A • (1 : Mat 2) := rfl

@[simp] theorem halfTrace_one : halfTrace 1 = 1 := by
  norm_num [halfTrace_apply,trace_fin_two]

@[simp] theorem freePart_one : freePart 1 = 0 := by
  simp [freePart_apply]

def tidalRead (A : Mat 2) : Mat 2 := (-3 * halfTrace A) • freePart A

theorem regular_decomposition (G : ℝ → Mat 2) (hb : a < b) :
    G b = (b-a)⁻¹ • (1 : Mat 2) + (b-a) • regularPart a G b := by
  rw [regularPart,smul_inv_smul₀ (sub_pos.mpr hb).ne',add_sub_cancel]

theorem tidalRead_formula (G : ℝ → Mat 2) (hb : a < b) :
    tidalRead (G b) =
      (-3 * (1 + (b-a)^2 * halfTrace (regularPart a G b))) • freePart (regularPart a G b) := by
  unfold tidalRead
  conv_lhs => rw [regular_decomposition G hb]
  simp only [map_add,map_smul,halfTrace_one,smul_eq_mul,mul_one,freePart_one,smul_zero,
    zero_add,smul_smul]
  congr 1
  have hh := (sub_pos.mpr hb).ne'
  field_simp

theorem time_right (a : ℝ) : Tendsto (fun b => b-a) (𝓝[>] a) (𝓝 0) := by
  simpa using (show Tendsto id (𝓝[>] a) (𝓝 a) from nhdsWithin_le_nhds).sub_const a

theorem SignalCurve.free_limit (h : SignalCurve D a G) :
    Tendsto (fun b => tidalRead (G b)) (𝓝[>] a) (𝓝 (freePart (D a))) := by
  have h₀ := (halfTrace.continuous_of_finiteDimensional.tendsto _).comp h.2.1
  have h₁ := (freePart.continuous_of_finiteDimensional.tendsto _).comp h.2.1
  have he := ((tendsto_const_nhds (x := (-3:ℝ))).mul
    ((((time_right a).pow 2).mul h₀).const_add 1)).smul h₁
  rw [show (0:ℝ)^2 = 0 by norm_num,zero_mul,add_zero,mul_one,map_smul,smul_smul,
    show (-3:ℝ) * -(1/3) = 1 by norm_num,one_smul] at he
  exact he.congr' (eventually_mem_nhdsWithin.mono fun _ hb => (tidalRead_formula G hb).symm)

theorem SignalCurve.tidal_limit (h : SignalCurve D a G) (ht : (D a).trace = 0) :
    Tendsto (fun b => tidalRead (G b)) (𝓝[>] a) (𝓝 (D a)) := by
  simpa only [freePart_apply,halfTrace_apply,ht,zero_div,zero_smul,sub_zero] using h.free_limit

/-- Both flight times tend to zero independently. Their numerical
values need not be paired or have a prescribed ratio. -/
def Asynchronous (D E : ℝ → Mat 2) (S : Set (FieldVec 2)) (a : ℝ) : Prop :=
  ∃ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), SharedReading D E S a p.1 p.2

theorem Asynchronous.free_eq (h : Asynchronous D E S a) (hq : QuadraticSites S)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : freePart (D a) = freePart (E a) := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  have hi := hG.free_limit.comp
    (tendsto_fst : Tendsto Prod.fst (𝓝[>] a ×ˢ 𝓝[>] a) (𝓝[>] a))
  have hj := hH.free_limit.comp
    (tendsto_snd : Tendsto Prod.snd (𝓝[>] a ×ˢ 𝓝[>] a) (𝓝[>] a))
  apply tendsto_nhds_unique_of_frequently_eq hi hj
  unfold Asynchronous at h
  have hev : ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), Signal D a p.1 (G p.1) ∧ Signal E a p.2 (H p.2) :=
    eventually_prod_iff.mpr ⟨_,hG.2.2,_,hH.2.2,fun {x} hx {y} hy => And.intro hx hy⟩
  apply (h.and_eventually hev).mono
  rintro ⟨x,y⟩ ⟨hr,h₀,h₁⟩
  obtain ⟨k,v,hv⟩ := h₀.gap h₁ hr
  have hh := hq (G x - H y) k v (h₀.1.sub h₁.1) hv
  exact congrArg tidalRead (sub_eq_zero.mp hh.1)

theorem Asynchronous.eq (h : Asynchronous D E S a) (hq : QuadraticSites S)
    (hd : VacuumProfile D) (he : VacuumProfile E) : D a = E a := by
  have hd' := ((vacuum_profile_iff D).mp hd).2.2 a
  have he' := ((vacuum_profile_iff E).mp he).2.2 a
  simpa [freePart_apply,halfTrace_apply,hd',he'] using
    h.free_eq hq hd.1.continuous hd.2.1 he.1.continuous he.2.1

end Gravity.Plane
end

/-!
For a fixed polarization the source Hessian lies in the span of
the identity and that polarization. Any failed quadratic test hides
a line in such a span. Its remaining coordinate acts as a scalar
parameter on a punctured right neighbourhood of the launch time.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c : ℝ} {M A B P : Mat 2} {G H : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {f g' : ℝ → ℝ} {L : Mat 2 →ₗ[ℝ] ℝ}

theorem VanishesModuloAffine.smul (h : VanishesModuloAffine S M) (d : ℝ) :
    VanishesModuloAffine S (d • M) := by
  obtain ⟨k,v,h⟩ := h
  refine ⟨d*k,d • v,?_⟩
  intro z hz
  rw [smul_mulVec,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,h z hz,mul_add]

def PolarSpan (P A : Mat 2) : Prop := ∃ k : ℝ, freePart A = k • P

theorem PolarSpan.sub (h : PolarSpan P A) (h' : PolarSpan P B) : PolarSpan P (A-B) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨k-l,by rw [map_sub,hk,hl,sub_smul]⟩

theorem Signal.aligned (hp : Signal (fun t => f t • P) a b A)
    (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0) : PolarSpan P A := by
  let W := (1/2:ℝ) • A
  have hw : W.IsSymm := by rw [Matrix.IsSymm,transpose_smul,hp.1.eq]
  have hx : ∀ z, flight (Reach (g (fun t => f t • P))) a b z 0 = z ⬝ᵥ (W *ᵥ z) := by
    intro z
    unfold W
    rw [hp.2.1,smul_mulVec,dotProduct_smul,smul_eq_mul]
    ring
  obtain ⟨k,he⟩ := trace_alignment hs hz hn hw (reflection_commutes f hs hz hn hw hx)
  refine ⟨k,?_⟩
  rw [← he,freePart_apply,halfTrace_apply,trace_fin_two]
  have h₀ : A 1 0 = A 0 1 := hp.1.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarter,W,Matrix.mul_apply,Function.swap,Fin.sum_univ_two,h₀] <;> ring

theorem free_split (M : Mat 2) :
    freePart M + halfTrace M • (1 : Mat 2) = M := sub_add_cancel _ _

theorem free_symm (hs : M.IsSymm) : (freePart M).IsSymm := by
  rw [Matrix.IsSymm,freePart_apply,transpose_sub,transpose_smul,transpose_one,hs.eq]

theorem free_trace (M : Mat 2) : (freePart M).trace = 0 := by
  rw [freePart_apply,halfTrace_apply,trace_sub,trace_smul,smul_eq_mul]
  norm_num [trace_fin_two]

def LagScale (P : Mat 2) (L : Mat 2 →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∨ (L 1 = 0 ∧ L P = -1)

def Shadow (S : Set (FieldVec 2)) (P : Mat 2) (L : Mat 2 →ₗ[ℝ] ℝ) : Prop :=
  P.IsSymm ∧ P.trace = 0 ∧ P ≠ 0 ∧ LagScale P L ∧
    ∀ A, PolarSpan P A → L A = 0 → VanishesModuloAffine S A

theorem scalar_shadow (h : VanishesModuloAffine S (1 : Mat 2)) :
    ∃ P L, Shadow S P L := by
  let P : Mat 2 := !![1,0;0,-1]
  have hn : P ≠ 0 := by
    intro he
    have hh := congrArg (fun M => M 0 0) he
    norm_num [P] at hh
  have hs : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : P.trace = 0 := by norm_num [P,trace_fin_two]
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  let L : Mat 2 →ₗ[ℝ] ℝ := -(u.comp freePart)
  have he : freePart P = P := by simp [freePart_apply,halfTrace_apply,hz]
  refine ⟨P,L,hs,hz,hn,Or.inr ⟨by simp [L],by simp [L,he,hu]⟩,?_⟩
  rintro A ⟨k,hk⟩ hl
  have h₀ : k = 0 := by simpa [L,hk,hu] using hl
  have heq := free_split A
  rw [hk,h₀,zero_smul,zero_add] at heq
  rw [← heq]
  exact h.smul _

theorem quadratic_shadow (h : ¬ QuadraticSites S) : ∃ P L, Shadow S P L := by
  obtain ⟨M,k,r,hs,hn,hh⟩ := invisible_quadratic 0 h
  have hm : VanishesModuloAffine S M := ⟨k,r,hh⟩
  by_cases hx : freePart M = 0
  · have heq := free_split M
    rw [hx,zero_add] at heq
    have h₀ : halfTrace M ≠ 0 := fun h' => hn (by rw [← heq,h',zero_smul])
    apply scalar_shadow
    have hv := hm.smul (halfTrace M)⁻¹
    rw [show (halfTrace M)⁻¹ • M = (1:Mat 2) from
      (congrArg (fun N => (halfTrace M)⁻¹ • N) heq.symm).trans (inv_smul_smul₀ h₀ _)] at hv
    exact hv
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℝ hx
  let L : Mat 2 →ₗ[ℝ] ℝ := halfTrace - (halfTrace M) • (u.comp freePart)
  refine ⟨freePart M,L,free_symm hs,free_trace M,hx,Or.inl (by simp [L]),?_⟩
  rintro A ⟨d,hd⟩ hl
  have he : halfTrace A = d * halfTrace M := by
    change halfTrace A - halfTrace M • u (freePart A) = 0 at hl
    rw [hd,map_smul,hu,smul_eq_mul,smul_eq_mul,mul_one,mul_comm] at hl
    exact sub_eq_zero.mp hl
  have heq : A = d • M := by
    calc
      _ = _ := (free_split A).symm
      _ = d • (freePart M + halfTrace M • (1 : Mat 2)) := by rw [hd,he,smul_add,smul_smul]
      _ = _ := by rw [free_split]
  rw [heq]
  exact hm.smul d

end Gravity.Plane
end

/-!
Scalar reparameterization of a hidden polarization. Only a
punctured short-time limit and an intermediate value argument
are needed. Neither a phase derivative nor a selected receiver
worldline is assumed in the observations.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c : ℝ} {M A B P : Mat 2} {D E G H : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {f g' : ℝ → ℝ} {L : Mat 2 →ₗ[ℝ] ℝ}

def ShortScale (a : ℝ) (q : ℝ → ℝ) : Prop :=
  Tendsto q (𝓝[>] a) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] a, 0 < q t ∧ ContinuousAt q t

theorem ShortScale.hit {p q : ℝ → ℝ} (hp : ShortScale a p) (hq : ShortScale a q)
    {U : Set ℝ} (hu : U ∈ 𝓝[>] a) :
    ∀ᶠ b in 𝓝[>] a, ∃ c ∈ U, p b = q c := by
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (inter_mem hu hq.2)
  have hc : ContinuousOn q (Ioo a r) := fun t ht => (hsub ht).2.2.continuousWithinAt
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (show a < r from hr)
  have ht' : 0 < q t := (hsub ht).2.1
  filter_upwards [hp.2,hp.1.eventually (gt_mem_nhds ht')] with b hb hb'
  obtain ⟨s,hs,hs'⟩ := ((show ∀ᶠ s in 𝓝[>] a, s ∈ Ioo a r from
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,Subset.rfl⟩).and
    (hq.1.eventually (gt_mem_nhds hb.1))).exists
  obtain ⟨c,hc',he⟩ := isPreconnected_Ioo.intermediate_value hs ht hc
    (show p b ∈ Icc (q s) (q t) from ⟨le_of_lt hs',le_of_lt hb'⟩)
  exact ⟨c,(hsub hc').1,he.symm⟩

def scaledLag (L : Mat 2 →ₗ[ℝ] ℝ) (G : ℝ → Mat 2) (t : ℝ) :=
  if L 1 = 1 then (L (G t))⁻¹ else L (G t)

theorem scaledLag_equal (h : scaledLag L G b = scaledLag L H c) : L (G b) = L (H c) := by
  unfold scaledLag at h
  split_ifs at h
  · exact inv_injective h
  exact h

theorem SignalCurve.lag (h : SignalCurve (fun t => f t • P) a G)
    (hl : LagScale P L) (hp : 0 < f a) : ShortScale a (scaledLag L G) := by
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
  have h₀ : L ((-(1/3):ℝ) • (f a • P)) = f a / 3 := by
    rw [map_smul,map_smul,hP,smul_eq_mul,smul_eq_mul]
    ring
  rw [h₀] at hi
  have he (t : ℝ) (hs : a < t) : L (G t) = (t-a) * L (regularPart a G t) := by
    conv_lhs => rw [regular_decomposition G hs]
    rw [map_add,map_smul,map_smul,hL,smul_zero,zero_add,smul_eq_mul]
  rw [show scaledLag L G = fun t => L (G t) by funext t; simp [scaledLag,hL]]
  constructor
  · have hq := ht.mul hi
    rw [zero_mul] at hq
    exact hq.congr' (eventually_mem_nhdsWithin.mono fun t hs => (he t hs).symm)
  filter_upwards [self_mem_nhdsWithin,hi.eventually
    (lt_mem_nhds (show 0 < f a / 3 by positivity))] with t hs hv
  refine ⟨?_,ha t hs⟩
  rw [he t hs]
  exact mul_pos (sub_pos.mpr (show a < t from hs)) hv

def CoversShort (D E : ℝ → Mat 2) (S : Set (FieldVec 2)) (a : ℝ) : Prop :=
  ∀ U ∈ 𝓝[>] a, ∀ᶠ b in 𝓝[>] a, ∃ c ∈ U, Catalogue D E S a b c

theorem Shadow.covers (h : Shadow S P L)
    (hf : Continuous f) (hg : Continuous g') (hp : 0 < f a) (hq : 0 < g' a) :
    CoversShort (fun t => f t • P) (fun t => g' t • P) S a := by
  obtain ⟨hs,hz,hn,hl,hh⟩ := h
  obtain ⟨G,hG⟩ := signal_curve (hf.smul continuous_const) (polarized_symm hs f) a
  obtain ⟨H,hH⟩ := signal_curve (hg.smul continuous_const) (polarized_symm hs g') a
  intro U hu
  filter_upwards [hG.2.2,(hG.lag hl hp).hit (hH.lag hl hq) (inter_mem hu hH.2.2)] with b hb hx
  obtain ⟨c,hc,he⟩ := hx
  have hc' : Signal (fun t => g' t • P) a c (H c) := hc.2
  refine ⟨c,hc.1,hb.catalogue hc' (hh _
    ((hb.aligned hs hz hn).sub (hc'.aligned hs hz hn)) ?_)⟩
  rw [map_sub,scaledLag_equal he,sub_self]

theorem CoversShort.asynchronous (h : CoversShort D E S a) : Asynchronous D E S a := by
  intro hh
  obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp hh
  obtain ⟨b,hb,c,hc,hc'⟩ := (hp.and (h {c | q c} hq)).exists
  exact hl hb hc hc'.shared

end Gravity.Plane
end

/-!
Sharp obstruction for arbitrary asynchronous reception. The two
models can be chosen to have nonzero tides everywhere, one constant
and the other nonconstant.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c : ℝ} {D E : ℝ → Mat 2} {S : Set (FieldVec 2)} {T : Set ℝ}

theorem Catalogue.symm (h : Catalogue D E S a b c) : Catalogue E D S a c b := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F.symm,fun p z hz t => ?_⟩
  have hh := hF (F.symm p) z hz t
  rw [F.apply_symm_apply] at hh
  exact hh.symm

def AsyncRecovery (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : ℝ → Mat 2, VacuumProfile D → VacuumProfile E →
    (∀ a ∈ T, Asynchronous D E S a) → D = E

def AsyncCatalogueRecovery (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : ℝ → Mat 2, VacuumProfile D → VacuumProfile E →
    (∀ a ∈ T, CoversShort D E S a ∧ CoversShort E D S a) → D = E

theorem QuadraticSites.async (hq : QuadraticSites S) (ht : Dense T) :
    AsyncRecovery S T := by
  intro D E hd he hh
  have eq : EqOn D E T := fun a ha => (hh a ha).eq hq hd he
  exact funext fun a => (isClosed_eq hd.1.continuous he.1.continuous).closure_subset_iff.mpr
    (show T ⊆ {t | D t = E t} from fun _ h' => eq h') (ht a)

theorem AsyncRecovery.catalogues (h : AsyncRecovery S T) : AsyncCatalogueRecovery S T :=
  fun _ _ hd he hh => h _ _ hd he (fun a ha => (hh a ha).1.asynchronous)

theorem AsyncCatalogueRecovery.labelled (h : AsyncCatalogueRecovery S T) :
    VacuumCatalogueRecovery S T := by
  intro D E hd he hh
  apply h _ _ hd he
  intro a ha
  constructor
  · intro U hu
    filter_upwards [hu,hh a ha] with b hb h'
    exact ⟨b,hb,h'⟩
  intro U hu
  filter_upwards [hu,hh a ha] with b hb h'
  exact ⟨b,hb,h'.symm⟩

theorem asynchronous_ambiguity (h : ¬ QuadraticSites S) :
    ∃ D E : ℝ → Mat 2, VacuumProfile D ∧ VacuumProfile E ∧
      (∀ t, D t ≠ 0 ∧ E t ≠ 0) ∧
      (∀ a, CoversShort D E S a ∧ CoversShort E D S a) ∧
      ∀ (U : ℝ → ℝ) (F : Mat 2 → Mat 2), ¬ ∀ t, E t = F (D (U t)) := by
  obtain ⟨P,L,hp⟩ := quadratic_shadow h
  let f : ℝ → ℝ := fun _ => 1
  let g' : ℝ → ℝ := fun t => 1+t^2
  have hf : ContDiff ℝ ∞ f := contDiff_const
  have hg : ContDiff ℝ ∞ g' := contDiff_const.add (contDiff_id.pow 2)
  have ho : ∀ t, 0 < g' t := fun t => by unfold g'; positivity
  have hi : ∀ t, 0 < f t := fun _ => zero_lt_one
  have hn := hp.2.2.1
  refine ⟨fun t => f t • P,fun t => g' t • P,
    vacuum_polarized hp.1 hp.2.1 hf,vacuum_polarized hp.1 hp.2.1 hg,
    fun t => ⟨smul_ne_zero (hi t).ne' hn,smul_ne_zero (ho t).ne' hn⟩,
    fun a => ⟨hp.covers hf.continuous hg.continuous (hi a) (ho a),
      hp.covers hg.continuous hf.continuous (ho a) (hi a)⟩,?_⟩
  intro U F h'
  have eq : g' 0 • P = g' 1 • P := (h' 0).trans (h' 1).symm
  have hev : (g' 0 - g' 1) • P = 0 := by rw [sub_smul,eq,sub_self]
  exact smul_ne_zero (show g' 0 - g' 1 ≠ 0 by norm_num [g']) hn hev

theorem AsyncCatalogueRecovery.quadratic (h : AsyncCatalogueRecovery S T) : QuadraticSites S := by
  by_contra hn
  obtain ⟨D,E,hd,he,_,hh,hne⟩ := asynchronous_ambiguity hn
  have hde := h _ _ hd he fun a _ => hh a
  exact hne id id fun t => (congrFun hde t).symm

theorem asynchronous_iff (S : Set (FieldVec 2)) (T : Set ℝ) :
    (AsyncRecovery S T ↔ QuadraticSites S ∧ Dense T) ∧
    (AsyncCatalogueRecovery S T ↔ QuadraticSites S ∧ Dense T) :=
  ⟨⟨fun h => ⟨h.catalogues.quadratic,h.catalogues.labelled.dense⟩,
      fun h => h.1.async h.2⟩,
    ⟨fun h => ⟨h.quadratic,h.labelled.dense⟩,fun h => (h.1.async h.2).catalogues⟩⟩

theorem asynchronous_optimum (ht : Dense T) :
    (sumSites 2).encard = 6 ∧ AsyncRecovery (sumSites 2) T ∧
      ∀ S, AsyncCatalogueRecovery S T → 6 ≤ S.encard := by
  refine ⟨?_,(sum_quadratic 2).async ht,fun S h => ?_⟩
  · rw [sum_count]
    norm_num [Nat.choose]
  simpa [Nat.choose] using h.quadratic.minimum

end Gravity.Plane
end
