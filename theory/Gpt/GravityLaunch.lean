import Gpt.GravityLineEllipsoid
import Gpt.GravityAuditStationCard
import Gpt.GravityAuditReach
import Mathlib.Data.Sym.Card
import Gpt.GravityAuditConformalTails
import Gpt.GravityPointFrame
import Gpt.GravityFlightLoad
import Gpt.GravityLineModel
import Gpt.GravityCausalFrame
import Gpt.GravityLineUnknown
import Gpt.GravityCausalAffine
import Gpt.GravityAffineSpectrum
import Gpt.GravityAuditConformalCore
import Gpt.GravityAuditDefectDimension
import Gpt.GravityFlightLocal
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.Module
import Gpt.GravityAuditBound

/-!
# Inverse causal observations from finite arrays in plane waves

Each array element is an entire null generator with a calibrated
longitudinal coordinate. The ambient causal relation uses absolutely
continuous curves. The number of generators is the resource counted.

The main statements are `order_optimum`, `future_sampling_iff`,
`transfer_iff` and `SharedGerm.defect`. The last works without a
restriction on distant conjugate points. The companion vacuum file
handles the additional trace constraint and reception phase ambiguity.
-/

/-!
The receiver's latest allowed sending height at each site.
On a launch phase this function is always quadratic. A determining
array for degree-two polynomials can therefore continue it to all
sites, without being given either the receiver or the wave profile.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b c v w : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {D E : ℝ → Mat n} {S : Set (FieldVec n)}

/-- Unisolvence in the real polynomials of total degree at most two. -/
def QuadraticSites (S : Set (FieldVec n)) : Prop :=
  ∀ (M : Mat n) (k : ℝ) (r : FieldVec n), M.IsSymm →
    (∀ z ∈ S, z ⬝ᵥ (M *ᵥ z) = k + z ⬝ᵥ r) → M = 0 ∧ k = 0 ∧ r = 0

def latest (D : ℝ → Mat n) (a b : ℝ) (x : FieldVec n) (v : ℝ) (z : FieldVec n) : ℝ :=
  v - flight (Reach (g D)) a b z x

def SameLaunch (D E : ℝ → Mat n) (S : Set (FieldVec n)) (a b c : ℝ)
    (x y : FieldVec n) (v w : ℝ) : Prop :=
  ∀ z ∈ S, ∀ h, Reach (g D) (co a h z) (co b v x) ↔
    Reach (g E) (co a h z) (co c w y)

theorem latest_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (z x : FieldVec n) (h v : ℝ) :
    Reach (g D) (co a h z) (co b v x) ↔ h ≤ latest D a b x v z := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  rw [flight_iff hd hb ha hab,latest]
  constructor <;> intro hi <;> linarith

theorem sameLaunch_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hf : ∀ a b, ¬ Conjugate E a b) (hab : a < b) (hac : a < c) :
    SameLaunch D E S a b c x y v w ↔ EqOn (latest D a b x v) (latest E a c y w) S := by
  simp only [SameLaunch,latest_iff hd hs ha hab,latest_iff he ht hf hac]
  constructor
  · intro h z hz
    exact le_antisymm ((h _ hz _).mp le_rfl) ((h _ hz _).mpr le_rfl)
  · intro h z hz r
    rw [h hz]

theorem latest_formula (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (x : FieldVec n) (v : ℝ) :
    ∃ (k : ℝ) (r : FieldVec n), ∀ z,
      latest D a b x v z = k + z ⬝ᵥ r - flight (Reach (g D)) a b z 0 := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) 0 x
  refine ⟨v-flight (Reach (g D)) a b 0 x,deriv Y a,?_⟩
  intro z
  have hh := cross_initial hd hs hb ha hy hab h₀ h₁ z
  unfold crossDelay at hh
  unfold latest
  linarith [common_flight hd hb (Submodule.zero_mem _) hab]

theorem continuation (hq : QuadraticSites S) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hf : ∀ a b, ¬ Conjugate E a b) (hab : a < b) (hac : a < c)
    (h : SameLaunch D E S a b c x y v w) :
    latest D a b x v = latest E a c y w ∧
    ∀ z, flight (Reach (g D)) a b z 0 = flight (Reach (g E)) a c z 0 := by
  obtain ⟨B,hB⟩ := (whole_iff_disconjugate hd hs).mpr ha
  obtain ⟨C,hC⟩ := (whole_iff_disconjugate he ht).mpr hf
  obtain ⟨A,hA,h₁⟩ := arrival_matrix hd hs hB ha hab
  obtain ⟨M,hM,h₂⟩ := arrival_matrix he ht hC hf hac
  obtain ⟨k,r,h₃⟩ := latest_formula hd hs ha hab x v
  obtain ⟨l,s,h₄⟩ := latest_formula he ht hf hac y w
  have heq := (sameLaunch_iff hd hs ha he ht hf hab hac).mp h
  have hh (z : FieldVec n) (hz : z ∈ S) :
      z ⬝ᵥ ((A-M) *ᵥ z) = (k-l) + z ⬝ᵥ (r-s) := by
    have hi := heq hz
    rw [h₃,h₄,h₁,h₂] at hi
    rw [sub_mulVec,dotProduct_sub,dotProduct_sub]
    linarith
  obtain ⟨hm,hk,hr⟩ := hq (A-M) (k-l) (r-s) (hA.sub hM) hh
  rw [sub_eq_zero] at hm hk hr
  constructor
  · funext z
    rw [h₃,h₄,h₁,h₂,hm,hk,hr]
  · intro z
    rw [h₁,h₂,hm]

end Gravity.Plane
end

/-!
For targets to the future of one launch plane the full causal
order is pointwise comparison of the extrapolated height functions.
The strict quadratic gap recognizes the direction of phase change.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b c v w : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {D E : ℝ → Mat n} {S : Set (FieldVec n)}

theorem latest_mono (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hac : a < c)
    (hr : Reach (g D) (co b v x) (co c w y)) :
    latest D a b x v ≤ latest D a c y w := by
  intro z
  exact (latest_iff hd hs ha hac z y _ w).mp
    (((latest_iff hd hs ha hab z x _ v).mpr le_rfl).trans hr)

theorem latest_ordered (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hbc : b < c)
    (hr : latest D a b x v ≤ latest D a c y w) :
    Reach (g D) (co b v x) (co c w y) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hbc (ha _ _) x y
  have hh := hr (Y a)
  unfold latest at hh
  rw [(relay_eq_iff hd hs hb hy hab hbc rfl h₁ x).mpr h₀] at hh
  rw [flight_iff hd hb ha hbc]
  linarith

theorem affine_bounded_above {r : FieldVec n} {k : ℝ}
    (h : ∀ z, z ⬝ᵥ r ≤ k) : r = 0 := by
  by_contra hn
  have hh : r ⬝ᵥ r ≠ 0 := mt dotProduct_self_eq_zero.mp hn
  have hi := h (((k+1)/(r ⬝ᵥ r)) • r)
  rw [smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hh] at hi
  linarith

theorem latest_same (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b)
    (hr : latest D a b x v ≤ latest D a b y w) :
    Reach (g D) (co b v x) (co b w y) := by
  obtain ⟨k,r,h₁⟩ := latest_formula hd hs ha hab x v
  obtain ⟨l,s,h₂⟩ := latest_formula hd hs ha hab y w
  have he : r-s = 0 := by
    apply affine_bounded_above (k := l-k)
    intro z
    have hh := hr z
    rw [h₁,h₂] at hh
    rw [dotProduct_sub]
    linarith
  have ha' := h₂
  rw [← sub_eq_zero.mp he] at ha'
  have h₃ : SameLaunch D D Set.univ a b b x y v (w+k-l) := by
    apply (sameLaunch_iff hd hs ha hd hs ha hab hab).mpr
    intro z _
    rw [h₁,latest]
    have hi := ha' z
    unfold latest at hi
    linarith
  have hl : Reads D (launch a Set.univ) b x y v (w+k-l) := by
    rintro _ ⟨z,hz,rfl⟩
    exact h₃ z hz
  have hf : FullSites (Set.univ : Set (FieldVec n)) := by
    refine ⟨⟨0,trivial⟩,?_⟩
    intro z hz
    exact dotProduct_self_eq_zero.mp (by simpa using hz z trivial 0 trivial)
  have heq := ((resolving_launch_iff hd hs ha hab).mpr hf _ _ _ _ hl).1
  subst y
  have hi := hr 0
  unfold latest at hi
  apply (reach_equal_u_all D (p := co b v x) (q := co b w x) rfl).mpr
  exact ⟨rfl,show v ≤ w by linarith⟩

theorem quadratic_unbounded (i : Fin n) (hp : ∀ z : FieldVec n, z ≠ 0 → 0 < z ⬝ᵥ (M *ᵥ z))
    (k : ℝ) : ∃ z, k < z ⬝ᵥ (M *ᵥ z) := by
  let e := basis i
  have he : e ≠ 0 := fun h => marker_ne_origin i (Subtype.ext h)
  let r := e ⬝ᵥ (M *ᵥ e)
  have hr : 0 < r := hp e he
  let s := k/r + 1
  refine ⟨s • e,?_⟩
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change k < s * (s*r)
  rw [← mul_assoc,← div_lt_iff₀ hr]
  unfold s
  nlinarith [sq_nonneg (k/r + 1/2)]

theorem phase_le_of_latest (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hac : a < c)
    (hr : latest D a b x v ≤ latest D a c y w) : b ≤ c := by
  by_contra! hbc
  obtain ⟨k,r,h₁⟩ := latest_formula hd hs ha hab x v
  obtain ⟨l,s,h₂⟩ := latest_formula hd hs ha hac y w
  obtain ⟨M,_,hp,hm⟩ := delay_gap_matrix hd hs ha hac hbc
  obtain ⟨z,hz⟩ := quadratic_unbounded i hp (l-k)
  have hi := hr z
  have hj := hr (-z)
  rw [h₁,h₂] at hi hj
  rw [neg_dotProduct,neg_dotProduct] at hj
  have hf := hm (-z)
  rw [mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] at hf
  linarith [hm z]

theorem latest_order_iff (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hac : a < c) :
    Reach (g D) (co b v x) (co c w y) ↔ latest D a b x v ≤ latest D a c y w := by
  refine ⟨latest_mono hd hs ha hab hac,fun h => ?_⟩
  rcases (phase_le_of_latest i hd hs ha hab hac h).eq_or_lt with rfl|hbc
  · exact latest_same hd hs ha hab h
  · exact latest_ordered hd hs ha hab hbc h

theorem finite_future_order (i : Fin n) (hq : QuadraticSites S) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : ∀ a b, ¬ Conjugate E a b)
    {b' c' v' w' : ℝ} {x' y' : FieldVec n}
    (hab : a < b) (hac : a < c) (hab' : a < b') (hac' : a < c')
    (h₁ : SameLaunch D E S a b b' x x' v v')
    (h₂ : SameLaunch D E S a c c' y y' w w') :
    Reach (g D) (co b v x) (co c w y) ↔ Reach (g E) (co b' v' x') (co c' w' y') := by
  rw [latest_order_iff i hd hs ha hab hac,latest_order_iff i he ht hf hab' hac',
    (continuation hq hd hs ha he ht hf hab hab' h₁).1,
    (continuation hq hd hs ha he ht hf hac hac' h₂).1]

end Gravity.Plane
end

/-!
A concrete launch on the sums of two ordinary markers. The
number is the dimension of real quadratic polynomials including
constants. No array determining all such polynomials can be smaller.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)}

abbrev PairIndex (n : ℕ) := Sym2 (Option (Fin n))

def markerSum (n : ℕ) : PairIndex n → FieldVec n :=
  Sym2.lift ⟨fun i j => (station_equiv n i).val + (station_equiv n j).val,
    fun _ _ => add_comm _ _⟩

def sumSites (n : ℕ) : Set (FieldVec n) := Set.range (markerSum n)

theorem sum_mem (x y : Station n) : x.val + y.val ∈ sumSites n := by
  obtain ⟨i,rfl⟩ := (station_equiv n).surjective x
  obtain ⟨j,rfl⟩ := (station_equiv n).surjective y
  exact ⟨Sym2.mk i j,rfl⟩

theorem standard_sum (x : Station n) : x.val ∈ sumSites n := by
  have hh : x.val + 0 ∈ sumSites n := sum_mem x (origin n)
  rwa [add_zero] at hh

theorem sum_quadratic (n : ℕ) : QuadraticSites (sumSites n) := by
  intro M k r hs h
  have hz : (0 : FieldVec n) ∈ sumSites n := standard_sum (origin n)
  have hk : k = 0 := by simpa [eq_comm] using h 0 hz
  subst k
  have hh (i : Fin n) : basis i ⬝ᵥ (M *ᵥ basis i) = 0 + basis i ⬝ᵥ r :=
    h (basis i) (standard_sum (marker i))
  have hm : M = 0 := by
    ext i j
    have hu := h (basis i+basis j) (sum_mem (marker i) (marker j))
    rw [Matrix.mulVec_add,add_dotProduct,add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_comm (basis j) (M *ᵥ basis i),← symm_dot hs] at hu
    have he : basis i ⬝ᵥ (M *ᵥ basis j) = 0 := by linarith [hh i,hh j]
    simpa [basis,Matrix.mulVec_single] using he
  refine ⟨hm,rfl,?_⟩
  funext i
  have he := hh i
  rw [hm,zero_mulVec,dotProduct_zero,zero_add,basis_dot] at he
  exact he.symm

def coefficientMatrix (f : PairIndex n → ℝ) : Mat n :=
  Matrix.of fun i j => f (Sym2.mk (some i) (some j))

def coefficientLinear (f : PairIndex n → ℝ) : FieldVec n :=
  fun i => f (Sym2.mk none (some i))

def quadraticEvaluation (S : Set (FieldVec n)) : (PairIndex n → ℝ) →ₗ[ℝ] (↥S → ℝ) where
  toFun f x := x.val ⬝ᵥ (coefficientMatrix f *ᵥ x.val) -
    (f (Sym2.mk none none) + x.val ⬝ᵥ coefficientLinear f)
  map_add' f g := by
    funext x
    rw [show coefficientMatrix (f+g) = coefficientMatrix f + coefficientMatrix g by rfl,
      show coefficientLinear (f+g) = coefficientLinear f + coefficientLinear g by rfl,
      Pi.add_apply,Pi.add_apply,add_mulVec,dotProduct_add,dotProduct_add]
    ring
  map_smul' c f := by
    funext x
    rw [show coefficientMatrix (c • f) = c • coefficientMatrix f by rfl,
      show coefficientLinear (c • f) = c • coefficientLinear f by rfl,
      RingHom.id_apply,Pi.smul_apply,Pi.smul_apply,smul_mulVec,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul]
    ring

theorem QuadraticSites.eval_injective (h : QuadraticSites S) :
    Function.Injective (quadraticEvaluation S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hs : (coefficientMatrix f).IsSymm := by
    ext i j
    exact congrArg f Sym2.eq_swap
  have he (z : FieldVec n) (hz : z ∈ S) :
      z ⬝ᵥ (coefficientMatrix f *ᵥ z) =
        f (Sym2.mk none none) + z ⬝ᵥ coefficientLinear f :=
    sub_eq_zero.mp (congrFun hf ⟨z,hz⟩)
  obtain ⟨hm,hk,hl⟩ := h _ _ _ hs he
  funext p
  refine Sym2.inductionOn p ?_
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact hk
    | some j => exact congrFun hl j
  | some i =>
    cases j with
    | none =>
      rw [Sym2.eq_swap]
      exact congrFun hl i
    | some j => exact congrArg (fun M => M i j) hm

theorem QuadraticSites.minimum (h : QuadraticSites S) :
    ((Nat.choose (n+2) 2 : ℕ) : ENat) ≤ S.encard := by
  classical
  by_cases hf : S.Finite
  · let := hf.fintype
    have hh := LinearMap.finrank_le_finrank_of_injective h.eval_injective
    simp only [Module.finrank_pi,PairIndex,Sym2.card,Fintype.card_option,Fintype.card_fin] at hh
    rw [Set.encard,ENat.card_eq_coe_fintype_card]
    exact_mod_cast hh
  · rw [Infinite.encard_eq hf]
    exact le_top

theorem sum_count (n : ℕ) : (sumSites n).encard = ((Nat.choose (n+2) 2 : ℕ) : ENat) := by
  refine le_antisymm ?_ (sum_quadratic n).minimum
  rw [sumSites,← image_univ]
  apply (encard_image_le _ _).trans
  simp [PairIndex,Sym2.card]

end Gravity.Plane
end

/-!
Prescribing a compact perturbation of the reciprocal of a Jacobi
clock. The perturbation is linear in an amplitude which may have
either sign. The result remains a regular chart with positive
derivative on all of ℝ.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Real Conformal
open scoped Matrix.Norms.Operator Topology ContDiff

def echoPulse (a t : ℝ) : ℝ := smoothTransition (1 - (t-(a+3))^2)

def echoClock (a d t : ℝ) : ℝ := (t-a)/(1+d*((t-a)*echoPulse a t))

def echoRate (a d t : ℝ) : ℝ := √(deriv (echoClock a d) t)

def echoSlope (a d t : ℝ) : ℝ := -deriv (echoRate a d) t / echoRate a d t

def EchoExterior (a t : ℝ) : Prop := t < a+2 ∨ a+4 < t

variable {a d t : ℝ}

theorem echo_smooth (a : ℝ) : ContDiff ℝ ∞ (echoPulse a) :=
  smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))

theorem echo_peak (a : ℝ) : echoPulse a (a+3) = 1 := by
  exact smoothTransition.one_of_one_le (by ring_nf; exact le_rfl)

theorem echo_exterior_open (a : ℝ) : IsOpen {t | EchoExterior a t} :=
  (isOpen_Iio (a := a+2)).union (isOpen_Ioi (a := a+4))

theorem pulse_far (ht : EchoExterior a t) : echoPulse a t = 0 := by
  apply smoothTransition.zero_of_nonpos
  rcases ht with h|h
  · nlinarith [sq_nonneg (t-(a+2))]
  · nlinarith [sq_nonneg (t-(a+4))]

theorem echo_fixed (a d : ℝ) {t : ℝ} (ht : EchoExterior a t) :
    echoClock a d t = t-a ∧ echoRate a d t = 1 ∧ echoSlope a d t = 0 ∧
    isoR 1 (echoSlope a d) t = 0 := by
  have far : ∀ᶠ s in 𝓝 t, EchoExterior a s := (echo_exterior_open a).mem_nhds ht
  have he : echoClock a d =ᶠ[𝓝 t] (fun s => s-a) := by
    filter_upwards [far] with s hs
    simp [echoClock,pulse_far hs]
  have hr : echoRate a d =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [he.deriv] with s hs
    rw [echoRate,hs,((hasDerivAt_id' s).sub_const a).deriv,Real.sqrt_one]
  have hq : echoSlope a d =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [hr.deriv] with s hs
    rw [echoSlope,hs,(hasDerivAt_const s (1:ℝ)).deriv,neg_zero,zero_div]
  refine ⟨he.eq_of_nhds,hr.eq_of_nhds,hq.eq_of_nhds,?_⟩
  simp [isoR,isoQ,hq.eq_of_nhds,hq.deriv_eq,(hasDerivAt_const t (0:ℝ)).deriv]

theorem echo_bound (a : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t,
      |(t-a)*echoPulse a t| ≤ M ∧ |(t-a)^2*deriv (echoPulse a) t| ≤ M := by
  have hc := (echo_smooth a).continuous
  have hd := (contDiff_infty_iff_deriv.mp (echo_smooth a)).2.continuous
  have he : Continuous (fun t => |(t-a)*echoPulse a t| + |(t-a)^2*deriv (echoPulse a) t|) :=
    ((continuous_id'.sub continuous_const).mul hc).abs.add
      (((continuous_id'.sub continuous_const).pow 2).mul hd).abs
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a+2) (b := a+4)).exists_bound_of_continuousOn
    he.continuousOn
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro t
  by_cases ht : EchoExterior a t
  · have hh : echoPulse a =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [(echo_exterior_open a).mem_nhds ht] with r hr
      exact pulse_far hr
    rw [hh.eq_of_nhds,hh.deriv_eq,(hasDerivAt_const t (0:ℝ)).deriv,mul_zero,mul_zero,abs_zero]
    exact ⟨zero_le_one.trans (le_max_right _ _),zero_le_one.trans (le_max_right _ _)⟩
  · have hi : t ∈ Icc (a+2) (a+4) := ⟨le_of_not_gt (fun h => ht (Or.inl h)),
      le_of_not_gt (fun h => ht (Or.inr h))⟩
    have hh := (hM t hi).trans (le_max_left M 1)
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hh
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hh,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hh⟩

theorem echo_chart
    (hn : ∀ t, 0 < 1+d*((t-a)*echoPulse a t))
    (hm : ∀ t, 0 < 1-d*((t-a)^2*deriv (echoPulse a) t)) :
    Chart (echoClock a d) (echoRate a d) (echoSlope a d) := by
  have hc : ContDiff ℝ ∞ (echoClock a d) :=
    (contDiff_id.sub contDiff_const).div
      (contDiff_const.add (contDiff_const.mul
        ((contDiff_id.sub contDiff_const).mul (echo_smooth a)))) (fun t => (hn t).ne')
  have hp (t : ℝ) : 0 < deriv (echoClock a d) t := by
    have hh := (hasDerivAt_id' t).sub_const a
    have hu := (echo_smooth a).differentiable (by simp) t
    have hv := (((hh.fun_mul hu.hasDerivAt).const_mul d).const_add 1)
    have he : HasDerivAt (echoClock a d)
        ((1-d*((t-a)^2*deriv (echoPulse a) t))/(1+d*((t-a)*echoPulse a t))^2) t := by
      apply (hh.div hv (hn t).ne').congr_deriv
      ring
    rw [he.deriv]
    exact div_pos (hm t) (sq_pos_of_pos (hn t))
  have hr : ContDiff ℝ ∞ (echoRate a d) :=
    (contDiff_infty_iff_deriv.mp hc).2.sqrt (fun t => (hp t).ne')
  have hs (t : ℝ) : 0 < echoRate a d t := Real.sqrt_pos.mpr (hp t)
  have he : ContDiff ℝ ∞ (echoSlope a d) :=
    (contDiff_infty_iff_deriv.mp hr).2.neg.div hr (fun t => (hs t).ne')
  refine ⟨hc,hr,he,hs,?_,?_⟩
  · intro t
    rw [echoRate,Real.sq_sqrt (hp t).le]
    exact (hc.differentiable (by simp) t).hasDerivAt
  · intro t
    rw [echoSlope,div_mul_cancel₀ _ (hs t).ne',neg_neg]
    exact (hr.differentiable (by simp) t).hasDerivAt

theorem echo_many {n : ℕ} (a : ℝ) (r : FieldVec n) :
    ∃ k : ℝ, 0 < k ∧ ∀ i, Chart (echoClock a (k * r i))
      (echoRate a (k * r i)) (echoSlope a (k * r i)) := by
  obtain ⟨M,hM,he⟩ := echo_bound a
  let k := (1/2:ℝ) / ((1+‖r‖)*M)
  have hk : 0 < k := by unfold k; positivity
  have hb (i : Fin n) (x : ℝ) (hx : |x| ≤ M) : |k * r i * x| ≤ 1/2 := by
    have hi : |r i| ≤ 1+‖r‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm r i).trans (le_add_of_nonneg_left zero_le_one)
    rw [abs_mul,abs_mul,abs_of_pos hk,mul_assoc]
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul hi hx (abs_nonneg _) (by positivity)) hk.le
    rwa [show k * ((1+‖r‖)*M) = 1/2 from div_mul_cancel₀ _ (by positivity)] at hh
  refine ⟨k,hk,?_⟩
  intro i
  apply echo_chart
  · intro t
    linarith [(abs_le.mp (hb i _ (he t).1)).1]
  · intro t
    linarith [(abs_le.mp (hb i _ (he t).2)).2]

theorem echo_reciprocal {b : ℝ} (hab : a < b) (d : ℝ) :
    (echoClock a d b)⁻¹ = (b-a)⁻¹ + d * echoPulse a b := by
  rw [echoClock,inv_div]
  have hh := (sub_pos.mpr hab).ne'
  field_simp

end Gravity.Plane
end

/-!
Independent scalar clocks are assembled into a single smooth
diagonal screen. The Riccati representation certifies absence of
all conjugate pairs. Wronskians then evaluate the exact source
quadratic at all receiving phases in one computation.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Real Conformal
open scoped Matrix.Norms.Operator Topology ContDiff

abbrev EchoScales (n : ℕ) := Fin n → ℝ → ℝ

variable {n : ℕ} {a b : ℝ} {M Q : Mat n} {d x : FieldVec n}
  {D B : ℝ → Mat n} {U P R : EchoScales n}

def scaleTide (R : EchoScales n) (t : ℝ) : Mat n :=
  diagonal (fun i => isoR 1 (R i) t)

def scaleBeam (R : EchoScales n) (t : ℝ) : Mat n :=
  diagonal (fun i => R i t)

theorem scale_regular (h : ∀ i, ContDiff ℝ ∞ (R i)) :
    ContDiff ℝ ∞ (scaleTide R) ∧ (∀ t, (scaleTide R t).IsSymm) ∧
    WholeBeam (scaleBeam R) (scaleTide R) := by
  let L : (Fin n → ℝ) →L[ℝ] Mat n :=
    (diagonalLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
  have hc : ContDiff ℝ ∞ (fun t i => isoR 1 (R i) t) := by
    apply contDiff_pi.mpr
    intro i
    unfold isoR isoQ
    exact ((contDiff_infty_iff_deriv.mp (h i)).2.add (((h i).pow 2).div_const _)).neg
  refine ⟨L.contDiff.comp hc,fun _ => Matrix.isSymm_diagonal _,?_⟩
  intro t
  refine ⟨Matrix.isSymm_diagonal _,?_⟩
  have hh : HasDerivAt (fun s i => R i s) (fun i => deriv (R i) t) t :=
    hasDerivAt_pi.mpr fun i => ((h i).differentiable (by simp) t).hasDerivAt
  apply (L.hasFDerivAt.comp_hasDerivAt t hh).congr_deriv
  change diagonal (fun i => deriv (R i) t) = _
  rw [scaleBeam,scaleTide,diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [isoR,isoQ,pow_two]
  · simp [hij]

theorem scale_observed (h : ∀ i, ContDiff ℝ ∞ (R i)) : Observed (scaleTide R) := by
  obtain ⟨hc,hs,hb⟩ := scale_regular h
  exact (observed_iff _).mpr ⟨hc,hs,(whole_iff_disconjugate hc.continuous hs).mp ⟨_,hb⟩⟩

theorem inFrame_beam (hQ : Qᵀ * Q = 1) (hb : WholeBeam B D) :
    WholeBeam (inFrame Q B) (inFrame Q D) := by
  intro t
  refine ⟨inFrame_symm (fun s => (hb s).1) Q t,?_⟩
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  apply ((((hb t).2).const_mul Qᵀ).mul_const Q).congr_deriv
  have hu : (Qᵀ * B t * Q) * (Qᵀ * B t * Q) = Qᵀ * (B t * B t) * Q := by
    calc
      _ = Qᵀ * (B t * (Q * Qᵀ) * B t) * Q := by noncomm_ring
      _ = _ := by rw [hh,mul_one]
  rw [inFrame,inFrame,hu]
  noncomm_ring

theorem Observed.inFrame (h : Observed D) (hQ : Qᵀ * Q = 1) :
    Observed (Plane.inFrame Q D) := by
  have hc : ContDiff ℝ ∞ (Plane.inFrame Q D) := (contDiff_const.mul h.smooth).mul contDiff_const
  have hs := inFrame_symm h.symm Q
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate h.smooth.continuous h.symm).mpr h.no_pair
  exact (observed_iff _).mpr ⟨hc,hs,(whole_iff_disconjugate hc.continuous hs).mp
    ⟨_,inFrame_beam hQ hb⟩⟩

theorem scale_axis_field (h : ∀ i, Chart (U i) (P i) (R i))
    (h₀ : ∀ i, U i a = 0) (h₁ : ∀ i, P i a = 1) (h₂ : ∀ i, R i a = 0)
    (hab : a < b) (i : Fin n) :
    ∃ Y, GlobalField (scaleTide R) Y ∧ Y a = basis i ∧ Y b = 0 ∧
      deriv Y a = (-(U i b)⁻¹) • basis i := by
  let z := (-(U i b)⁻¹) • basis i
  let Y := solution (U i) (P i) (basis i) z
  have hh : 0 < U i b := (h₀ i) ▸ (h i).strict hab
  have hy : GlobalField (tide n (R i)) Y := (h i).solution_field _ _
  have hx : Y a = basis i := by simp [Y,solution,line,h₀,h₁]
  refine ⟨Y,⟨hy.1,?_⟩,hx,?_,?_⟩
  · intro t
    apply (hy.2 t).congr_deriv
    have hc : scaleTide R t *ᵥ basis i = isoR 1 (R i) t • basis i := by
      funext j
      rw [scaleTide,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
      by_cases hj : j=i
      · rw [hj]
      · simp [basis,hj]
    rw [tide,smul_mulVec,one_mulVec]
    have hu : ∃ c : ℝ, Y t = c • basis i := by
      refine ⟨(P i t)⁻¹ * (1+U i t * (-(U i b)⁻¹)),?_⟩
      unfold Y solution line z
      rw [mul_smul (P i t)⁻¹,add_smul,one_smul,mul_smul]
    obtain ⟨c,hc'⟩ := hu
    rw [hc',mulVec_smul,hc,smul_comm c]
  · simp [Y,z,solution,line,smul_smul,hh.ne']
  · have hh' : deriv Y a = R i a • Y a + P i a • z := ((h i).solution_deriv _ _ a).deriv
    rw [hh',h₂,h₁,zero_smul,zero_add,one_smul]

theorem scale_flight (h : ∀ i, Chart (U i) (P i) (R i))
    (h₀ : ∀ i, U i a = 0) (h₁ : ∀ i, P i a = 1) (h₂ : ∀ i, R i a = 0)
    (hab : a < b) (x : FieldVec n) :
    flight (Reach (g (scaleTide R))) a b x 0 =
      (x ⬝ᵥ (diagonal (fun i => (U i b)⁻¹) *ᵥ x)) / 2 := by
  have hn := scale_observed (fun i => (h i).smoothb)
  have hc := hn.smooth.continuous
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hc hn.symm).mpr hn.no_pair
  obtain ⟨Z,hZ,hx,he⟩ := field_endpoints hc hab (hn.no_pair _ _) x 0
  have hw : deriv Z a = -(diagonal (fun i => (U i b)⁻¹) *ᵥ x) := by
    funext i
    obtain ⟨Y,hy,h₃,h₄,h₅⟩ := scale_axis_field h h₀ h₁ h₂ hab i
    have hh := flight_wronskian hn.symm hy hZ a b
    rw [h₃,h₄,h₅,hx,he,basis_dot,zero_dotProduct,zero_dotProduct,
      dotProduct_smul,dotProduct_comm x,basis_dot,smul_eq_mul] at hh
    rw [Pi.neg_apply,mulVec_diagonal]
    linarith
  rw [flight_action hc hb hZ hab hx he,hw,zero_dotProduct,dotProduct_neg,zero_sub,neg_neg]

end Gravity.Plane
end

/-!
Arbitrary hidden source quadratic. Any real symmetric matrix,
including an indefinite one, can perturb the source quadratic
with a common compactly supported time factor. The background
and the new wave agree before and after the chosen slab.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Real Conformal
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {a b : ℝ} {M Q : Mat n} {d x : FieldVec n}
  {D B : ℝ → Mat n} {U P R : EchoScales n}

theorem flat_arrival (hab : a < b) (x : FieldVec n) :
    flight (Reach (g 0)) a b x 0 = (b-a)⁻¹ * (x ⬝ᵥ x) / 2 := by
  obtain ⟨c,z,h₁,h₂⟩ := line_through hab x 0
  have he : z = (b-a)⁻¹ • (-x) := by
    have hh : (b-a) • z = -x := by
      rw [sub_smul,show b • z - a • z = line c z b - line c z a by
        unfold line; abel,h₁,h₂,zero_sub]
    rw [← hh,inv_smul_smul₀ (sub_pos.mpr hab).ne']
  rw [flight_action (D := 0) continuous_const (flat_beam n)
    (line_field c z) hab h₁ h₂,zero_dotProduct,(line_deriv c z a).deriv,
    he,dotProduct_smul,dotProduct_neg,smul_eq_mul]
  ring

theorem pulse_arrival
    (h : ∀ i, Chart (echoClock a (d i)) (echoRate a (d i)) (echoSlope a (d i)))
    (hab : a < b) (x : FieldVec n) :
    flight (Reach (g (scaleTide (fun i => echoSlope a (d i))))) a b x 0 =
      ((b-a)⁻¹ * (x ⬝ᵥ x) + echoPulse a b * (x ⬝ᵥ (diagonal d *ᵥ x))) / 2 := by
  have ha : EchoExterior a a := Or.inl (by linarith)
  have he (i : Fin n) : echoClock a (d i) a = 0 :=
    (echo_fixed a (d i) ha).1.trans (sub_self _)
  rw [scale_flight h he (fun i => (echo_fixed a (d i) ha).2.1)
    (fun i => (echo_fixed a (d i) ha).2.2.1) hab]
  have hi : diagonal (fun i => (echoClock a (d i) b)⁻¹) *ᵥ x =
      (b-a)⁻¹ • x + echoPulse a b • (diagonal d *ᵥ x) := by
    funext i
    rw [mulVec_diagonal,echo_reciprocal hab,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      mulVec_diagonal,smul_eq_mul,smul_eq_mul]
    ring
  rw [hi,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]

theorem prescribe_curve (hs : M.IsSymm) (a : ℝ) :
    ∃ (D : ℝ → Mat n) (k : ℝ), Observed D ∧ 0 < k ∧
      (∀ t, EchoExterior a t → D t = 0) ∧
      ∀ b > a, ∀ x : FieldVec n, flight (Reach (g D)) a b x 0 -
        flight (Reach (g 0)) a b x 0 = (k * echoPulse a b) * (x ⬝ᵥ (M *ᵥ x)) := by
  obtain ⟨Q,r,hQ,hM⟩ := real_diagonalization hs
  obtain ⟨k,hk,h⟩ := echo_many a r
  let R : EchoScales n := fun i => echoSlope a (k * r i)
  have hc : Observed (scaleTide R) := scale_observed (fun i => (h i).smoothb)
  refine ⟨inFrame Q (scaleTide R),k/2,hc.inFrame hQ,by positivity,?_,?_⟩
  · intro t ht
    have hv : scaleTide R t = 0 := by
      have hh : (fun i => isoR 1 (R i) t) = 0 :=
        funext fun i => (echo_fixed a (k*r i) ht).2.2.2
      rw [scaleTide,hh]
      exact diagonal_zero
    rw [inFrame,hv,mul_zero,zero_mul]
  · intro b hab x
    have he : diagonal (fun i => k * r i) *ᵥ (Q *ᵥ x) = k • (diagonal r *ᵥ (Q *ᵥ x)) := by
      funext i
      rw [mulVec_diagonal,Pi.smul_apply,mulVec_diagonal,smul_eq_mul,mul_assoc]
    rw [rotated_flight hc.symm hQ,show scaleTide R =
        scaleTide (fun i => echoSlope a (k * r i)) by rfl,
      pulse_arrival (d := fun i => k * r i) h hab,flat_arrival hab,
      hM,inFrame_dot,he,frame_dot hQ,dotProduct_smul,smul_eq_mul]
    ring

end Gravity.Plane
end

/-!
Sharpness of quadratic interpolation for predicting the order
between two receivers. Failure is tested already against flat
space and a compact smooth tide. Two fixed receiving phases
suffice for the necessity, without testing the whole future.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Conformal
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {a b c v w : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {D E : ℝ → Mat n} {S : Set (FieldVec n)}

theorem exact_relay (h : Observed D) (hab : a < b) (hbc : b < c)
    (x z : FieldVec n) (v w : ℝ) :
    Reach (g D) (co a v x) (co c w z) ↔
      ∃ (y : FieldVec n) (r : ℝ), Reach (g D) (co a v x) (co b r y) ∧
        Reach (g D) (co b r y) (co c w z) := by
  refine ⟨?_,fun ⟨_,_,h₁,h₂⟩ => h₁.trans h₂⟩
  have hd := h.smooth.continuous
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd h.symm).mpr h.no_pair
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd (hab.trans hbc) (h.no_pair _ _) x z
  intro hr
  rw [flight_iff hd hb h.no_pair (hab.trans hbc),
    (relay_eq_iff hd h.symm hb hy hab hbc h₀ h₁ (Y b)).mpr rfl] at hr
  refine ⟨Y b,v+flight (Reach (g D)) a b x (Y b),?_,?_⟩
  · rw [flight_iff hd hb h.no_pair hab]
    linarith
  · rw [flight_iff hd hb h.no_pair hbc]
    linarith

def FixedTransfer (S : Set (FieldVec n)) (a b c : ℝ) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E → ∀ x x' y y' v v' w w',
    SameLaunch D E S a b b x x' v v' → SameLaunch D E S a c c y y' w w' →
      (Reach (g D) (co b v x) (co c w y) ↔ Reach (g E) (co b v' x') (co c w' y'))

def FutureTransfer (S : Set (FieldVec n)) (a : ℝ) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E →
    ∀ b c b' c', a < b → a < c → a < b' → a < c' → ∀ x x' y y' v v' w w',
    SameLaunch D E S a b b' x x' v v' → SameLaunch D E S a c c' y y' w w' →
      (Reach (g D) (co b v x) (co c w y) ↔ Reach (g E) (co b' v' x') (co c' w' y'))

theorem FutureTransfer.fixed (h : FutureTransfer S a) (hab : a < b) (hac : a < c) :
    FixedTransfer S a b c :=
  fun D E hd he => h D E hd he b c b c hab hac hab hac

theorem FixedTransfer.extrapolates (h : FixedTransfer S a b c) (hd : Observed D) (he : Observed E)
    (hab : a < b) (hbc : b < c) (hi : EqOn D E (Icc a b))
    (hr : SameLaunch D E S a c c x y v w) : SameLaunch D E univ a c c x y v w := by
  have h₀ (s : FieldVec n) (u : ℝ) : SameLaunch D E S a b b s s u u := by
    intro z _ r
    exact reach_eq_on (p := co a r z) (q := co b u s) hi
  intro z _ r
  rw [exact_relay hd hab hbc,exact_relay he hab hbc]
  refine exists_congr fun s => exists_congr fun t => and_congr ?_ ?_
  · exact reach_eq_on (p := co a r z) (q := co b t s) hi
  · exact h _ _ hd he _ _ _ _ _ _ _ _ (h₀ s t) hr

theorem latest_prescribe_regular (hc : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ s t, ¬ Conjugate D s t) (hab : a < b)
    (k : ℝ) (r : FieldVec n) :
    ∃ (x : FieldVec n) (v : ℝ), ∀ z, latest D a b x v z =
      k + z ⬝ᵥ r - flight (Reach (g D)) a b z 0 := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hc hs).mpr ha
  obtain ⟨Y,hy,h₁,h₂⟩ := field_initial hc a 0 r
  refine ⟨Y b,k+flight (Reach (g D)) a b 0 (Y b),?_⟩
  intro z
  have hh := cross_initial hc hs hb ha hy hab h₁ rfl z
  unfold crossDelay at hh
  rw [h₂] at hh
  unfold latest
  linarith [common_flight hc hb (Submodule.zero_mem _) hab]

theorem latest_prescribe (hd : Observed D) (hab : a < b)
    (k : ℝ) (r : FieldVec n) :
    ∃ (x : FieldVec n) (v : ℝ), ∀ z, latest D a b x v z =
      k + z ⬝ᵥ r - flight (Reach (g D)) a b z 0 :=
  latest_prescribe_regular hd.smooth.continuous hd.symm hd.no_pair hab k r


/-- Only one later event in the unknown compact wave is queried.
In the flat comparator its transverse location and height are
unknown. The earlier test event is identical on both sides. -/
def FlatTrial (S : Set (FieldVec n)) (a : ℝ) : Prop :=
  ∀ D : ℝ → Mat n, Observed D → (∀ t, EchoExterior a t → D t = 0) →
    ∀ (y : FieldVec n) (w : ℝ), SameLaunch D 0 S a (a+3) (a+3) 0 y 0 w →
    ∀ (s : FieldVec n) (r : ℝ),
      (Reach (g D) (co (a+1) r s) (co (a+3) 0 0) ↔
        Reach (g 0) (co (a+1) r s) (co (a+3) w y))

theorem echo_initial (hfar : ∀ t, EchoExterior a t → D t = 0) :
    EqOn D 0 (Icc a (a+1)) := by
  intro t ht
  exact hfar _ (Or.inl (by linarith [ht.2]))

theorem FixedTransfer.flat (h : FixedTransfer S a (a+1) (a+3)) : FlatTrial S a := by
  intro D hd hfar y w hsame s r
  apply h _ _ hd (observed_flat n) _ _ _ _ _ _ _ _ _ hsame
  intro z _ t
  exact reach_eq_on (p := co a t z) (q := co (a+1) r s) (echo_initial hfar)

theorem FlatTrial.extrapolates (h : FlatTrial S a) (hd : Observed D)
    (hfar : ∀ t, EchoExterior a t → D t = 0)
    (hr : SameLaunch D 0 S a (a+3) (a+3) 0 y 0 w) :
    SameLaunch D 0 univ a (a+3) (a+3) 0 y 0 w := by
  have h₁ : a < a+1 := by linarith
  have h₂ : a+1 < a+3 := by linarith
  intro z _ r
  rw [exact_relay hd h₁ h₂,exact_relay (observed_flat n) h₁ h₂]
  refine exists_congr fun s => exists_congr fun t => and_congr ?_ (h D hd hfar y w hr s t)
  exact reach_eq_on (p := co a r z) (q := co (a+1) t s) (echo_initial hfar)

theorem FlatTrial.quadratic (h : FlatTrial S a) : QuadraticSites S := by
  intro M k r hM hp
  obtain ⟨D,s,hd,hs,hfar,hgap⟩ := prescribe_curve hM a
  have he := observed_flat n
  have ht : a < a+3 := by linarith
  obtain ⟨y,w,hw⟩ := latest_prescribe he ht (-(s*k)) ((-s) • r)
  have heq (z : FieldVec n) :
      latest D a (a+3) 0 0 z = latest 0 a (a+3) y w z ↔
        z ⬝ᵥ (M *ᵥ z) = k + z ⬝ᵥ r := by
    have hg := hgap _ ht z
    rw [echo_peak,mul_one] at hg
    rw [hw,dotProduct_smul,smul_eq_mul,latest]
    constructor
    · intro hi
      apply mul_left_cancel₀ hs.ne'
      rw [mul_add]
      linarith
    · intro hi
      rw [hi,mul_add] at hg
      linarith
  have hsamp : SameLaunch D 0 S a (a+3) (a+3) 0 y 0 w := by
    apply (sameLaunch_iff hd.smooth.continuous hd.symm hd.no_pair
      he.smooth.continuous he.symm he.no_pair ht ht).mpr
    exact fun z hz => (heq z).mpr (hp z hz)
  have hall := (sameLaunch_iff hd.smooth.continuous hd.symm hd.no_pair
    he.smooth.continuous he.symm he.no_pair ht ht).mp (h.extrapolates hd hfar hsamp)
  exact sum_quadratic n M k r hM (fun z _ => (heq z).mp (hall (mem_univ z)))

theorem QuadraticSites.transfer (h : QuadraticSites S) (i : Fin n) (a : ℝ) :
    FutureTransfer S a := by
  intro D E hd he b c b' c' hab hac hab' hac' x x' y y' v v' w w' h₁ h₂
  exact finite_future_order i h hd.smooth.continuous hd.symm hd.no_pair
    he.smooth.continuous he.symm he.no_pair hab hac hab' hac' h₁ h₂

theorem transfer_iff (i : Fin n) (S : Set (FieldVec n)) (a : ℝ) :
    (FutureTransfer S a ↔ QuadraticSites S) ∧
    (FixedTransfer S a (a+1) (a+3) ↔ QuadraticSites S) ∧
    (FlatTrial S a ↔ QuadraticSites S) := by
  have hh (h : QuadraticSites S) := (h.transfer i a).fixed
    (show a < a+1 by linarith) (show a < a+3 by linarith)
  refine ⟨⟨fun h => ?_,fun h => h.transfer i a⟩,⟨fun h => h.flat.quadratic,hh⟩,
    ⟨FlatTrial.quadratic,fun h => (hh h).flat⟩⟩
  exact (h.fixed (show a < a+1 by linarith) (show a < a+3 by linarith)).flat.quadratic

theorem transfer_optimum (i : Fin n) (a : ℝ) :
    (sumSites n).encard = ((Nat.choose (n+2) 2 : ℕ) : ENat) ∧
    FutureTransfer (sumSites n) a ∧
    ∀ S : Set (FieldVec n), FlatTrial S a →
      ((Nat.choose (n+2) 2 : ℕ) : ENat) ≤ S.encard :=
  ⟨sum_count n,(sum_quadratic n).transfer i a,fun _ h => h.quadratic.minimum⟩

end Gravity.Plane
end

/-!
Two Jacobi matrices normalized on a single launch plane.
The source quadratic comes from the quotient of the second
fundamental solution by the one vanishing at the launch plane.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b t : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {D E J V C W : ℝ → Mat n}

def MatrixField (D J V : ℝ → Mat n) : Prop :=
  ∀ t, HasDerivAt J (V t) t ∧ HasDerivAt V (-(D t * J t)) t

theorem matrix_initial (hd : Continuous D) (a : ℝ) (M Q : Mat n) :
    ∃ J V, MatrixField D J V ∧ J a = M ∧ V a = Q := by
  choose Y hy h₀ h₁ using
    (fun j : Fin n => field_initial hd a (fun i => M i j) (fun i => Q i j))
  let J (s : ℝ) := columns n (fun j => Y j s)
  let V (s : ℝ) := columns n (fun j => deriv (Y j) s)
  refine ⟨J,V,?_,?_,?_⟩
  · intro s
    have d₁ : HasDerivAt (fun t j => Y j t) (fun j => deriv (Y j) s) s :=
      hasDerivAt_pi.mpr fun j => ((hy j).1.differentiable (by norm_num) s).hasDerivAt
    have d₂ : HasDerivAt (fun t j => deriv (Y j) t) (fun j => -(D s *ᵥ Y j s)) s :=
      hasDerivAt_pi.mpr fun j => (hy j).2 s
    exact ⟨(columns n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s d₁,
      (columns n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s d₂⟩
  · ext i j
    exact congrFun (h₀ j) i
  · ext i j
    exact congrFun (h₁ j) i

theorem MatrixField.applied (h : MatrixField D J V) (hd : Continuous D) (x : FieldVec n) :
    GlobalField D (fun s => J s *ᵥ x) ∧ deriv (fun s => J s *ᵥ x) = fun s => V s *ᵥ x := by
  have hh (s : ℝ) : HasDerivAt (fun t => J t *ᵥ x) (V s *ᵥ x) s :=
    hasDerivAt_pi.mpr (action_deriv (h s).1 x)
  refine ⟨globalField_of_state (z := fun s => (J s *ᵥ x,V s *ᵥ x)) hd ?_,
    funext fun s => (hh s).deriv⟩
  intro s
  have he : HasDerivAt (fun t => V t *ᵥ x) (-(D s * J s) *ᵥ x) s :=
    hasDerivAt_pi.mpr (action_deriv (h s).2 x)
  rw [neg_mulVec,← mulVec_mulVec] at he
  exact (hh s).prodMk he

theorem MatrixField.minus (h : MatrixField D C W) (hJ : MatrixField D J V) (Q : Mat n) :
    MatrixField D (fun s => C s - J s * Q) (fun s => W s - V s * Q) := by
  intro t
  refine ⟨(h t).1.sub ((hJ t).1.mul_const Q),?_⟩
  apply ((h t).2.sub ((hJ t).2.mul_const Q)).congr_deriv
  noncomm_ring

theorem MatrixField.wronskian (h : MatrixField D J V) (hC : MatrixField D C W)
    (hs : ∀ t, (D t).IsSymm) (a b : ℝ) :
    (J b)ᵀ * W b - (V b)ᵀ * C b = (J a)ᵀ * W a - (V a)ᵀ * C a := by
  let F (s : ℝ) := (J s)ᵀ * W s - (V s)ᵀ * C s
  have hd : ∀ s ∈ uIcc a b, HasDerivAt F 0 s := by
    intro s _
    have hh := ((flip_deriv (h s).1).fun_mul (hC s).2).sub
      ((flip_deriv (h s).2).fun_mul (hC s).1)
    apply hh.congr_deriv
    rw [transpose_neg,transpose_mul,show (D s)ᵀ = D s from hs s]
    noncomm_ring
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun _ => 0)
    hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hz
  exact sub_eq_zero.mp hz.symm

def VertexPair (D : ℝ → Mat n) (a : ℝ) (J V C W : ℝ → Mat n) : Prop :=
  MatrixField D J V ∧ J a = 0 ∧ V a = 1 ∧ MatrixField D C W ∧ C a = 1 ∧ W a = 0

def sourceMatrix (J C : ℝ → Mat n) (s : ℝ) := (J s)⁻¹ * C s

theorem vertex_pair (hd : Continuous D) (a : ℝ) : ∃ J V C W, VertexPair D a J V C W := by
  obtain ⟨J,V,hJ,h₀,h₁⟩ := matrix_initial hd a 0 1
  obtain ⟨C,W,hC,h₂,h₃⟩ := matrix_initial hd a 1 0
  exact ⟨J,V,C,W,hJ,h₀,h₁,hC,h₂,h₃⟩

theorem VertexPair.vertex (h : VertexPair D a J V C W) (b : ℝ) : FromVertex D J V a b :=
  ⟨h.2.1,h.2.2.1,fun t _ => h.1 t⟩

theorem VertexPair.regular (h : VertexPair D a J V C W)
    (ha : ∀ s t, ¬ Conjugate D s t) (ht : a < t) : IsUnit (J t).det :=
  isUnit_iff_ne_zero.mpr fun he => ha _ _ ((h.vertex t).conjugate ht le_rfl he)

theorem VertexPair.source (h : VertexPair D a J V C W) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ s t, ¬ Conjugate D s t) (ht : a < t) :
    (sourceMatrix J C t).IsSymm ∧ ∀ z : FieldVec n,
      flight (Reach (g D)) a t z 0 = (z ⬝ᵥ (sourceMatrix J C t *ᵥ z)) / 2 := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  let A := sourceMatrix J C t
  let H (s : ℝ) := C s - J s * A
  let P (s : ℝ) := W s - V s * A
  have hH : MatrixField D H P := h.2.2.2.1.minus h.1 A
  have h₀ : H a = 1 := by unfold H; rw [h.2.1,h.2.2.2.2.1,zero_mul,sub_zero]
  have h₁ : P a = -A := by unfold P; rw [h.2.2.1,h.2.2.2.2.2,one_mul,zero_sub]
  have h₂ : H t = 0 := by
    unfold H A sourceMatrix
    rw [mul_nonsing_inv_cancel_left _ _ (h.regular ha ht),sub_self]
  constructor
  · have hh := hH.wronskian hH hs a t
    rw [h₂,transpose_zero,zero_mul,mul_zero,sub_zero,h₀,h₁,transpose_one,
      one_mul,transpose_neg,mul_one] at hh
    exact neg_injective (sub_eq_zero.mp hh.symm).symm
  intro z
  obtain ⟨hy,hv⟩ := hH.applied hd z
  have hz : H a *ᵥ z = z := by rw [h₀,one_mulVec]
  have he : H t *ᵥ z = 0 := by rw [h₂,zero_mulVec]
  rw [flight_action hd hb hy ht hz he,zero_dotProduct,hv]
  change (0 - z ⬝ᵥ (P a *ᵥ z)) / 2 = _
  rw [h₁,neg_mulVec,dotProduct_neg,
    zero_sub,neg_neg]

end Gravity.Plane
end

/-!
The derivative of the observable source matrix determines the
Gram matrix of the Jacobi map. The Lagrangian condition then
fixes its first derivative and kills every time-dependent rotation.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b t : ℝ} {M Q : Mat n}
  {D E J V C W K Z L U : ℝ → Mat n}

theorem symmetric_ext (hM : M.IsSymm) (hQ : Q.IsSymm)
    (h : ∀ z : FieldVec n, z ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ (Q *ᵥ z)) : M = Q := by
  apply sub_eq_zero.mp
  refine (sum_quadratic n (M-Q) 0 0 (hM.sub hQ) ?_).1
  intro z _
  rw [sub_mulVec,dotProduct_sub,h,sub_self,dotProduct_zero,add_zero]

theorem source_ext (h : VertexPair D a J V C W) (h' : VertexPair E a K Z L U)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ s t, ¬ Conjugate D s t)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : ∀ s t, ¬ Conjugate E s t)
    (hb : a < b) (hx : ∀ z : FieldVec n,
      flight (Reach (g D)) a b z 0 = flight (Reach (g E)) a b z 0) :
    sourceMatrix J C b = sourceMatrix K L b := by
  obtain ⟨h₁,h₂⟩ := h.source hd hs ha hb
  obtain ⟨h₃,h₄⟩ := h'.source he ht hf hb
  apply symmetric_ext h₁ h₃
  intro z
  have hh := hx z
  rw [h₂,h₄] at hh
  linarith

theorem VertexPair.source_deriv (h : VertexPair D a J V C W)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ s t, ¬ Conjugate D s t) (ht : a < t) :
    ((J t)ᵀ * J t) * deriv (sourceMatrix J C) t = -1 := by
  have hu := h.regular ha ht
  have hi := inv_deriv (h.1 t).1 ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  have he : deriv (sourceMatrix J C) t =
      -((J t)⁻¹ * V t * (J t)⁻¹) * C t + (J t)⁻¹ * W t :=
    (hi.fun_mul (h.2.2.2.1 t).1).deriv
  have hw := h.1.wronskian h.2.2.2.1 hs a t
  rw [h.2.1,h.2.2.1,transpose_zero,transpose_one,zero_mul,one_mul,h.2.2.2.2.1,zero_sub] at hw
  have hj := (h.vertex t).wronskian hs t (right_mem_Icc.mpr ht.le)
  calc
    _ = (J t)ᵀ * W t - ((J t)ᵀ * V t) * ((J t)⁻¹ * C t) := by
      rw [he]
      calc
        _ = ((J t)ᵀ * J t * (J t)⁻¹) * W t -
            (((J t)ᵀ * J t * (J t)⁻¹) * V t) * ((J t)⁻¹ * C t) := by noncomm_ring
        _ = _ := by rw [mul_nonsing_inv_cancel_right _ _ hu]
    _ = _ := by
      rw [hj,← Matrix.mul_assoc ((V t)ᵀ * J t),mul_nonsing_inv_cancel_right _ _ hu]
      exact hw

theorem common_inverse {A B H : Mat n} (h : A * H = -1) (k : B * H = -1) : A = B := by
  have hi : H * (-A) = 1 := mul_eq_one_comm.mp (by rw [neg_mul,h,neg_neg])
  have hh := congrArg (fun M => M * (-A)) (h.trans k.symm)
  simpa only [Matrix.mul_assoc,hi,mul_one] using hh

theorem gram_ext (h : VertexPair D a J V C W) (h' : VertexPair E a K Z L U)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ s t, ¬ Conjugate D s t)
    (ht : ∀ t, (E t).IsSymm) (hf : ∀ s t, ¬ Conjugate E s t)
    (he : EqOn (sourceMatrix J C) (sourceMatrix K L) (Ioi a)) (hb : a < b) :
    (J b)ᵀ * J b = (K b)ᵀ * K b := by
  have hh : sourceMatrix J C =ᶠ[𝓝 b] sourceMatrix K L := by
    filter_upwards [(isOpen_Ioi (a := a)).mem_nhds hb] with r hr
    exact he hr
  have hv := h.source_deriv hs ha hb
  have hx : deriv (sourceMatrix J C) b = deriv (sourceMatrix K L) b := hh.deriv_eq
  rw [hx] at hv
  exact common_inverse hv (h'.source_deriv ht hf hb)

theorem gram_velocity (h : VertexPair D a J V C W) (h' : VertexPair E a K Z L U)
    (hs : ∀ t, (D t).IsSymm) (ht : ∀ t, (E t).IsSymm)
    (he : ∀ t > a, (J t)ᵀ * J t = (K t)ᵀ * K t) (hb : a < b) :
    (J b)ᵀ * V b = (K b)ᵀ * Z b := by
  have hh : (fun t => (J t)ᵀ * J t) =ᶠ[𝓝 b] (fun t => (K t)ᵀ * K t) := by
    filter_upwards [(isOpen_Ioi (a := a)).mem_nhds hb] with r hr
    exact he r hr
  have hu := hh.deriv_eq
  rw [((flip_deriv (h.1 b).1).fun_mul (h.1 b).1).deriv,
    ((flip_deriv (h'.1 b).1).fun_mul (h'.1 b).1).deriv,
    ← (h.vertex b).wronskian hs b (right_mem_Icc.mpr hb.le),
    ← (h'.vertex b).wronskian ht b (right_mem_Icc.mpr hb.le)] at hu
  ext i j
  have hv := congrArg (fun A => A i j) hu
  simp only [Matrix.add_apply] at hv
  linarith

end Gravity.Plane
end

/-!
The matrix ratio K J^{-1} cannot rotate once the Gram matrix
is fixed. The normalized launch derivative removes the last
constant orthogonal freedom. Only continuity is used for the tide.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b t : ℝ} {M Q : Mat n}
  {D E J V C W K Z L U : ℝ → Mat n}

theorem ratio_constant (h : VertexPair D a J V C W) (h' : VertexPair E a K Z L U)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ s t, ¬ Conjugate D s t)
    (ht : ∀ t, (E t).IsSymm) (hf : ∀ s t, ¬ Conjugate E s t)
    (he : ∀ t > a, (J t)ᵀ * J t = (K t)ᵀ * K t) (hb : a < b) :
    HasDerivAt (fun t => K t * (J t)⁻¹) 0 b := by
  have hu := h.regular ha hb
  have hv := isUnit_det_transpose _ (h'.regular hf hb)
  have hi := inv_deriv (h.1 b).1 ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  apply ((h'.1 b).1.fun_mul hi).congr_deriv
  let R := Z b * (J b)⁻¹ + K b * -((J b)⁻¹ * V b * (J b)⁻¹)
  have hz : (K b)ᵀ * R = 0 := by
    calc
      _ = ((K b)ᵀ * Z b) * (J b)⁻¹ -
          ((K b)ᵀ * K b * (J b)⁻¹) * V b * (J b)⁻¹ := by unfold R; noncomm_ring
      _ = 0 := by
        rw [← he b hb,← gram_velocity h h' hs ht he hb,
          mul_nonsing_inv_cancel_right _ _ hu,sub_self]
  have hh := congrArg (fun M => (K b)ᵀ⁻¹ * M) hz
  change (K b)ᵀ⁻¹ * ((K b)ᵀ * R) = (K b)ᵀ⁻¹ * 0 at hh
  rw [nonsing_inv_mul_cancel_left _ _ hv,mul_zero] at hh
  exact hh

theorem vertex_ext (h : VertexPair D a J V C W) (h' : VertexPair E a K Z L U)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ s t, ¬ Conjugate D s t)
    (ht : ∀ t, (E t).IsSymm) (hf : ∀ s t, ¬ Conjugate E s t)
    (he : ∀ t > a, (J t)ᵀ * J t = (K t)ᵀ * K t) : EqOn J K (Ici a) := by
  let R (t : ℝ) := K t * (J t)⁻¹
  have hR : ∀ t ∈ Ioi a, HasDerivAt R 0 t :=
    fun _ hb => ratio_constant h h' hs ha ht hf he hb
  obtain ⟨b,hb⟩ := exists_gt a
  have hc : EqOn K (fun t => R b * J t) (Ici a) := by
    intro t hta
    change K t = R b * J t
    rcases (show a ≤ t from hta).eq_or_lt with rfl|hl
    · rw [h'.2.1,h.2.1,mul_zero]
    have hr : R b = R t := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (show DifferentiableOn ℝ R (Ioi a) from fun s hr =>
        (hR s hr).differentiableAt.differentiableWithinAt)
      (fun s hr => (hR s hr).deriv) hb hl
    rw [hr]
    unfold R
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (h.regular ha hl),mul_one]
  have hu := uniqueDiffOn_Ici a a (self_mem_Ici)
  have hd : HasDerivWithinAt (fun t => R b * J t) (Z a) (Ici a) a :=
    (h'.1 a).1.hasDerivWithinAt.congr_of_mem (fun t ht => (hc ht).symm) self_mem_Ici
  have hh := (hd.derivWithin hu).symm.trans
    (((h.1 a).1.const_mul (R b)).hasDerivWithinAt.derivWithin hu)
  rw [h'.2.2.1,h.2.2.1,mul_one] at hh
  intro t ht
  simpa only [← hh,one_mul] using (hc ht).symm

theorem tide_ext (h : VertexPair D a J V C W) (h' : VertexPair E a K Z L U)
    (ha : ∀ s t, ¬ Conjugate D s t) (he : EqOn J K (Ici a)) (hb : a < b) : D b = E b := by
  have hh : J =ᶠ[𝓝 b] K := by
    filter_upwards [(isOpen_Ioi (a := a)).mem_nhds hb] with t ht
    exact he (Ioi_subset_Ici_self ht)
  have hv : V =ᶠ[𝓝 b] Z := by
    filter_upwards [hh.deriv] with t ht
    rw [← (h.1 t).1.deriv,← (h'.1 t).1.deriv]
    exact ht
  have hu := ((h.1 b).2.congr_of_eventuallyEq hv.symm).unique (h'.1 b).2
  rw [← hh.eq_of_nhds,neg_inj] at hu
  have hr := congrArg (fun M => M * (J b)⁻¹) hu
  simpa only [mul_nonsing_inv_cancel_right _ _ (h.regular ha hb)] using hr

theorem profile_of_source (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ s t, ¬ Conjugate D s t) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hf : ∀ s t, ¬ Conjugate E s t)
    (hx : ∀ b > a, ∀ z : FieldVec n, flight (Reach (g D)) a b z 0 =
      flight (Reach (g E)) a b z 0) : EqOn D E (Ici a) := by
  obtain ⟨J,V,C,W,h⟩ := vertex_pair hd a
  obtain ⟨K,Z,L,U,h'⟩ := vertex_pair he a
  have hg : EqOn (sourceMatrix J C) (sourceMatrix K L) (Ioi a) :=
    fun t ht' => source_ext h h' hd hs ha he ht hf ht' (hx t ht')
  have hh := vertex_ext h h' hs ha ht hf (fun _ hb => gram_ext h h' hs ha ht hf hg hb)
  have hv : EqOn D E (Ioi a) := fun _ hb => tide_ext h h' ha hh hb
  exact hv.of_subset_closure hd.continuousOn he.continuousOn Ioi_subset_Ici_self
    (by rw [closure_Ioi])

end Gravity.Plane
end

/-!
One matching receiver reading at a fixed phase forces equality
of the full catalogue of readings at that phase, with multiplicities.
This is the affine-coset structure of the real threshold functions.
The comparison bijection need not preserve reception-to-reception order.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Receiver (n : ℕ) := FieldVec n × ℝ

variable {n : ℕ} {a b c v w : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {D E : ℝ → Mat n} {S : Set (FieldVec n)}

theorem full_universe (n : ℕ) : FullSites (Set.univ : Set (FieldVec n)) := by
  refine ⟨⟨0,trivial⟩,?_⟩
  intro z hz
  exact dotProduct_self_eq_zero.mp (by simpa using hz z trivial 0 trivial)

def ReceiverCoordinates (D : ℝ → Mat n) (a b : ℝ) (P : Receiver n ≃ Receiver n) : Prop :=
  ∀ p : Receiver n, ∀ z, latest D a b p.1 p.2 z =
    (P p).2 + z ⬝ᵥ (P p).1 - flight (Reach (g D)) a b z 0

theorem receiver_coordinates (hc : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ s t, ¬ Conjugate D s t) (hab : a < b) :
    ∃ P, ReceiverCoordinates D a b P := by
  choose k r h using fun p : Receiver n => latest_formula hc hs ha hab p.1 p.2
  let f (p : Receiver n) : Receiver n := (r p,k p)
  have he (p : Receiver n) (z : FieldVec n) :
      latest D a b p.1 p.2 z =
        (f p).2 + z ⬝ᵥ (f p).1 - flight (Reach (g D)) a b z 0 := h p z
  have hi : Function.Injective f := by
    intro p q hh
    have hu : SameLaunch D D univ a b b p.1 q.1 p.2 q.2 := by
      apply (sameLaunch_iff hc hs ha hc hs ha hab hab).mpr
      intro z _
      rw [he,he q,hh]
    have hr : Reads D (launch a univ) b p.1 q.1 p.2 q.2 := by
      rintro _ ⟨z,hz,rfl⟩
      exact hu z hz
    obtain ⟨h₁,h₂⟩ := (resolving_launch_iff hc hs ha hab).mpr
      (full_universe n) _ _ _ _ hr
    exact Prod.ext h₁ h₂
  have hj : Function.Surjective f := by
    intro p
    obtain ⟨x,v,hv⟩ := latest_prescribe_regular hc hs ha hab p.2 p.1
    refine ⟨(x,v),(full_universe n).eval_injective ?_⟩
    funext z
    have hw := he (x,v) z.val
    rw [hv] at hw
    exact (sub_left_inj.mp hw).symm
  exact ⟨Equiv.ofBijective f ⟨hi,hj⟩,he⟩

def ReceiverMatch (D E : ℝ → Mat n) (S : Set (FieldVec n)) (a b c : ℝ)
    (F : Receiver n ≃ Receiver n) : Prop :=
  ∀ p, SameLaunch D E S a b c p.1 (F p).1 p.2 (F p).2

def Catalogue (D E : ℝ → Mat n) (S : Set (FieldVec n)) (a b c : ℝ) : Prop :=
  ∃ F, ReceiverMatch D E S a b c F

def SharedReading (D E : ℝ → Mat n) (S : Set (FieldVec n)) (a b c : ℝ) : Prop :=
  ∃ x y v w, SameLaunch D E S a b c x y v w

def AffineGap (D E : ℝ → Mat n) (S : Set (FieldVec n)) (a b c : ℝ) : Prop :=
  ∃ (k : ℝ) (r : FieldVec n), ∀ z ∈ S,
    flight (Reach (g D)) a b z 0 - flight (Reach (g E)) a c z 0 = k + z ⬝ᵥ r

theorem AffineGap.regular (h : AffineGap D E S a b c)
    (hc : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ s t, ¬ Conjugate D s t) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hf : ∀ s t, ¬ Conjugate E s t) (hab : a < b) (hac : a < c) :
    Catalogue D E S a b c := by
  obtain ⟨k,r,hg⟩ := h
  obtain ⟨P,hP⟩ := receiver_coordinates hc hs ha hab
  obtain ⟨Q,hQ⟩ := receiver_coordinates he ht hf hac
  let τ : Receiver n ≃ Receiver n :=
    ⟨fun p => p-(r,k),fun p => p+(r,k),fun _ => sub_add_cancel _ _,fun _ => add_sub_cancel_right _ _⟩
  let F := (P.trans τ).trans Q.symm
  have hfg (p : Receiver n) : Q (F p) = P p - (r,k) := Q.apply_symm_apply _
  refine ⟨F,fun p => (sameLaunch_iff hc hs ha
    he ht hf hab hac).mpr ?_⟩
  intro z hz
  rw [hP,hQ,hfg,Prod.snd_sub,Prod.fst_sub,dotProduct_sub]
  linarith [hg z hz]

theorem AffineGap.catalogue (h : AffineGap D E S a b c)
    (hd : Observed D) (he : Observed E) (hab : a < b) (hac : a < c) :
    Catalogue D E S a b c :=
  h.regular hd.smooth.continuous hd.symm hd.no_pair he.smooth.continuous he.symm he.no_pair hab hac

theorem Catalogue.shared (h : Catalogue D E S a b c) : SharedReading D E S a b c := by
  obtain ⟨F,hF⟩ := h
  exact ⟨_,_,_,_,hF (0,0)⟩

theorem SharedReading.regular (h : SharedReading D E S a b c)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ s t, ¬ Conjugate D s t)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hn : ∀ s t, ¬ Conjugate E s t)
    (hab : a < b) (hac : a < c) :
    AffineGap D E S a b c := by
  obtain ⟨x,y,v,w,hh⟩ := h
  have hf := (sameLaunch_iff hd hs ha
    he ht hn hab hac).mp hh
  obtain ⟨k,r,h₁⟩ := latest_formula hd hs ha hab x v
  obtain ⟨l,s,h₂⟩ := latest_formula he ht hn hac y w
  refine ⟨k-l,r-s,?_⟩
  intro z hz
  have hi := hf hz
  rw [h₁,h₂] at hi
  rw [dotProduct_sub]
  linarith

theorem SharedReading.affineGap (h : SharedReading D E S a b c)
    (hd : Observed D) (he : Observed E) (hab : a < b) (hac : a < c) :
    AffineGap D E S a b c :=
  h.regular hd.smooth.continuous hd.symm hd.no_pair he.smooth.continuous he.symm he.no_pair hab hac

theorem catalogue_iff (hd : Observed D) (he : Observed E) (hab : a < b) (hac : a < c) :
    (SharedReading D E S a b c ↔ Catalogue D E S a b c) ∧
    (Catalogue D E S a b c ↔ AffineGap D E S a b c) :=
  ⟨⟨fun h => (h.affineGap hd he hab hac).catalogue hd he hab hac,Catalogue.shared⟩,
    ⟨fun h => h.shared.affineGap hd he hab hac,fun h => h.catalogue hd he hab hac⟩⟩

end Gravity.Plane
end

/-!
Sharp geometric inference. If the quadratic condition fails, one
nonflat compact smooth wave and flat space produce identical whole
catalogues of future readings at every labelled phase. If it holds,
one shared reading per phase already forces the full future tide.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Conformal
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b c v w : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {D E : ℝ → Mat n} {S : Set (FieldVec n)}

theorem invisible_quadratic (i : Fin n) (h : ¬ QuadraticSites S) :
    ∃ (M : Mat n) (k : ℝ) (r : FieldVec n), M.IsSymm ∧ M ≠ 0 ∧
      ∀ z ∈ S, z ⬝ᵥ (M *ᵥ z) = k + z ⬝ᵥ r := by
  by_contra hn
  have hm (M : Mat n) (k : ℝ) (r : FieldVec n) (hs : M.IsSymm)
      (hp : ∀ z ∈ S, z ⬝ᵥ (M *ᵥ z) = k + z ⬝ᵥ r) : M = 0 := by
    by_contra he
    exact hn ⟨M,k,r,hs,he,hp⟩
  have he : S.Nonempty := by
    by_contra hi
    have hh := hm 1 0 0 (by simp [Matrix.IsSymm])
      (fun z hz => (hi ⟨z,hz⟩).elim)
    have h₀ : (1 : Mat n) i i = (0 : Mat n) i i := congrArg (fun M => M i i) hh
    simp at h₀
  apply h
  intro M k r hs hp
  obtain ⟨z,hz⟩ := he
  have h₀ := hm M k r hs hp
  have h₁ (x : FieldVec n) (hx : x ∈ S) : x ⬝ᵥ r = -k := by
    have hh := hp x hx
    rw [h₀,zero_mulVec,dotProduct_zero] at hh
    linarith
  have h₂ : vecMulVec r r = 0 := by
    refine hm _ (k^2) 0 (transpose_vecMulVec _ _) ?_
    intro x hx
    have hh : vecMulVec r r *ᵥ x = (r ⬝ᵥ x) • r := by
      funext j
      simp [mulVec,dotProduct,vecMulVec,Finset.mul_sum,mul_comm,mul_left_comm]
    rw [hh,dotProduct_smul,smul_eq_mul,dotProduct_comm r,h₁ x hx,dotProduct_zero]
    ring
  have hr : r = 0 := or_self_iff.mp (vecMulVec_eq_zero.mp h₂)
  have hk := h₁ z hz
  rw [hr,dotProduct_zero] at hk
  exact ⟨h₀,by linarith,hr⟩

theorem catalogue_ambiguity (i : Fin n) (h : ¬ QuadraticSites S) (a : ℝ) :
    ∃ (D : ℝ → Mat n), Observed D ∧ (∀ t, EchoExterior a t → D t = 0) ∧
      (¬ EqOn D 0 (Ici a)) ∧ ∀ b > a, Catalogue D 0 S a b b := by
  obtain ⟨M,k,r,hs,hn,hp⟩ := invisible_quadratic i h
  obtain ⟨D,s,hd,hs',hfar,hg⟩ := prescribe_curve hs a
  refine ⟨D,hd,hfar,?_,?_⟩
  · intro he
    have hz : D = 0 := by
      funext t
      rcases lt_or_ge t a with ht|ht
      · exact hfar _ (Or.inl (by linarith))
      · exact he ht
    apply hn
    refine (sum_quadratic n M 0 0 hs ?_).1
    intro z _
    have hh := hg (a+3) (by linarith) z
    rw [hz,sub_self,echo_peak,mul_one] at hh
    rw [dotProduct_zero,add_zero]
    exact (mul_eq_zero.mp hh.symm).resolve_left hs'.ne'
  intro b hb
  apply AffineGap.catalogue _ hd (observed_flat n) hb hb
  refine ⟨(s*echoPulse a b)*k,(s*echoPulse a b) • r,?_⟩
  intro z hz
  rw [hg b hb,hp z hz,dotProduct_smul,smul_eq_mul,mul_add]

def DeterminesFuture (S : Set (FieldVec n)) (a : ℝ) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E →
    (∀ b > a, SharedReading D E S a b b) → EqOn D E (Ici a)

def DetectsCompact (S : Set (FieldVec n)) (a : ℝ) : Prop :=
  ∀ D : ℝ → Mat n, Observed D → (∀ t, EchoExterior a t → D t = 0) →
    (∀ b > a, Catalogue D 0 S a b b) → EqOn D 0 (Ici a)

theorem QuadraticSites.determines (h : QuadraticSites S) (a : ℝ) : DeterminesFuture S a := by
  intro D E hd he hr
  apply profile_of_source hd.smooth.continuous hd.symm hd.no_pair
    he.smooth.continuous he.symm he.no_pair
  intro b hb
  obtain ⟨_,_,_,_,hh⟩ := hr b hb
  exact (continuation h hd.smooth.continuous hd.symm hd.no_pair
    he.smooth.continuous he.symm he.no_pair hb hb hh).2

theorem DeterminesFuture.detects (h : DeterminesFuture S a) : DetectsCompact S a :=
  fun _ hd _ hs => h _ _ hd (observed_flat n) (fun b hb => (hs b hb).shared)

theorem DetectsCompact.quadratic (h : DetectsCompact S a) (i : Fin n) :
    QuadraticSites S := by
  by_contra hq
  obtain ⟨D,hd,hfar,hn,hc⟩ := catalogue_ambiguity i hq a
  exact hn (h D hd hfar hc)

theorem launch_classification (i : Fin n) (S : Set (FieldVec n)) (a : ℝ) :
    (DeterminesFuture S a ↔ QuadraticSites S) ∧
    (DetectsCompact S a ↔ QuadraticSites S) ∧
    (FutureTransfer S a ↔ QuadraticSites S) ∧
    (FixedTransfer S a (a+1) (a+3) ↔ QuadraticSites S) ∧
    (FlatTrial S a ↔ QuadraticSites S) :=
  ⟨⟨fun h => h.detects.quadratic i,fun h => h.determines a⟩,
    ⟨fun h => h.quadratic i,fun h => (h.determines a).detects⟩,transfer_iff i S a⟩

end Gravity.Plane
end

/-!
A gap in observed phase cannot be bridged even from the exact
causal order on the whole exterior. The lost wave may have
arbitrarily small nonzero integrated curvature in every direction.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Conformal
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {a b c d l r ε : ℝ} {D E : ℝ → Mat n} {T : Set ℝ}

theorem Observed.reclock (h : Observed D) (c d : ℝ) : Observed (changeClock c d D) := by
  obtain ⟨P,V,hP,hV,hg⟩ := full_geodesic (h.smooth.of_le (by simp)) h.symm 0
    (co d 0 0) (co c 0 0)
  obtain ⟨hh,_⟩ := ray_values h hg
  rw [ray_clock (h.smooth.differentiable (by simp)) h.symm hg,hV,hP] at hh
  exact hh

theorem exterior_reach (hc : 0 < c) (h : ExteriorEquivalent D 0)
    {p q : Point n} (hp : 1 < |c * p u + d|) (hq : 1 < |c * q u + d|) :
    Reach (g (changeClock c d D)) p q ↔ Reach (g 0) p q := by
  obtain ⟨Φ,_,_,hfix,hr,_⟩ := h
  have he : (0 : ℝ → Mat n) = changeClock c d 0 := by
    funext t
    simp [changeClock]
  rw [clockEvent_reach hc (show changeClock c d D = changeClock c d D from rfl) 0,
    hr,(hfix _ (show 1 < |clockEvent c d 0 p u| from hp)).1,
    (hfix _ (show 1 < |clockEvent c d 0 q u| from hq)).1]
  exact (clockEvent_reach hc he 0 p q).symm

theorem clock_gap (hl : l < r) :
    ∃ c d : ℝ, 0 < c ∧ c*l+d = -2 ∧ c*r+d = 2 ∧
      ∀ t ∉ Ioo l r, 1 < |c*t+d| := by
  let c := 4 / (r-l)
  let d := -2-c*l
  have hc : 0 < c := div_pos (by norm_num) (sub_pos.mpr hl)
  have he : c*l+d = -2 := by unfold d; ring
  have hh : c*r+d = 2 := by
    have hu : c*(r-l) = 4 := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
    linarith
  refine ⟨c,d,hc,he,hh,?_⟩
  intro t ht
  by_cases h : l < t
  · have h₀ : r ≤ t := le_of_not_gt fun h' => ht ⟨h,h'⟩
    exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_left h₀ hc.le])
      (le_abs_self (c*t+d))
  · have h₀ := mul_le_mul_of_nonneg_left (le_of_not_gt h) hc.le
    exact lt_of_lt_of_le (by linarith) (neg_le_abs (c*t+d))

theorem hidden_window (i : Fin n) (hl : l < r) (he : 0 < ε) :
    ∃ (E : ℝ → Mat n) (x : ℝ), Observed E ∧ -ε < x ∧ x < 0 ∧ E ≠ 0 ∧
      (∀ t ∉ Ioo l r, E t = 0) ∧
      (∀ p q : Point n, p u ∉ Ioo l r → q u ∉ Ioo l r →
        (Reach (g E) p q ↔ Reach (g 0) p q)) ∧
      ∀ s t : ℝ, -s ≤ l → r ≤ t → mCut E s t = x • (1 : Mat n) := by
  obtain ⟨c,d,hc,h₀,h₁,hf⟩ := clock_gap hl
  obtain ⟨D,h,e,ha,hb,hx,hz,_,hm,_⟩ :=
    altered_data (Nat.zero_lt_of_lt i.isLt) (div_pos he hc)
  let E := changeClock c d D
  have hm' (s t : ℝ) (hs : -s ≤ l) (ht : r ≤ t) : mCut E s t = (c*e) • (1 : Mat n) := by
    unfold E
    rw [changeClock_cut D hc.ne',changeEnds,ite_eq_left hc,abs_of_pos hc]
    have hu : 2 ≤ c*s + -d := by linarith [mul_le_mul_of_nonneg_left hs hc.le]
    have hv : 2 ≤ c*t + d := by linarith [mul_le_mul_of_nonneg_left ht hc.le]
    rw [hm _ _ hu hv,smul_smul]
  have hneg : c*e < 0 := mul_neg_of_pos_of_neg hc hb
  refine ⟨E,c*e,h.reclock c d,?_,hneg,?_,?_,?_,hm'⟩
  · rw [← neg_div] at ha
    linarith [(div_lt_iff₀ hc).mp ha]
  · intro hn
    have hcut := hm' (-l) r (by linarith) le_rfl
    rw [hn] at hcut
    have hh := congrArg (fun M => M i i) hcut
    simp [mCut] at hh
    exact hneg.ne (mul_eq_zero.mpr hh)
  · intro t ht
    unfold E
    rw [changeClock,hz _ (hf t ht),smul_zero]
  · exact fun _ _ hp hq => exterior_reach hc hx (hf _ hp) (hf _ hq)

theorem missing_window (h : ¬ Ioi a ⊆ closure T) :
    ∃ l r, a < l ∧ l < r ∧ ∀ t ∈ T, t ∉ Ioo l r := by
  obtain ⟨x,hx,h₀⟩ := Set.not_subset.mp h
  have hu : Ioi a ∩ (closure T)ᶜ ∈ 𝓝 x :=
    (isOpen_Ioi.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hx,h₀⟩
  obtain ⟨p,q,hx',hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨l,hpl,hlx⟩ := exists_between hx'.1
  refine ⟨l,q,(hi ⟨hpl,hlx.trans hx'.2⟩).1,hlx.trans hx'.2,?_⟩
  intro t ht hu'
  exact (hi ⟨hpl.trans hu'.1,hu'.2⟩).2 (subset_closure ht)

end Gravity.Plane
end

/-!
Sharp joint spatial and temporal sampling for the future tide.
A dense set of labelled target phases suffices. If an open window
is missed, even the causal order on the whole exterior can fail
to distinguish a compact wave from flat space.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Conformal
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {D E J V C W : ℝ → Mat n} {S : Set (FieldVec n)} {T : Set ℝ}

theorem VertexPair.continuous (h : VertexPair D a J V C W)
    (ha : ∀ s t, ¬ Conjugate D s t) : ContinuousOn (sourceMatrix J C) (Ioi a) := by
  intro t ht
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (h.regular ha ht)
  exact ((inv_deriv (h.1 t).1 hu).fun_mul (h.2.2.2.1 t).1).continuousAt.continuousWithinAt

def DeterminesFrom (S : Set (FieldVec n)) (a : ℝ) (T : Set ℝ) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E →
    (∀ b ∈ T, SharedReading D E S a b b) → EqOn D E (Ici a)

def DetectsFrom (S : Set (FieldVec n)) (a : ℝ) (T : Set ℝ) : Prop :=
  ∀ D : ℝ → Mat n, Observed D → (∃ l r, a < l ∧ l < r ∧ ∀ t ∉ Ioo l r, D t = 0) →
    (∀ b ∈ T, Catalogue D 0 S a b b) → EqOn D 0 (Ici a)

theorem QuadraticSites.dense (h : QuadraticSites S) (ht : T ⊆ Ioi a)
    (hd : Ioi a ⊆ closure T) : DeterminesFrom S a T := by
  intro D E hD hE hr
  have h₁ := hD.smooth.continuous
  have h₂ := hE.smooth.continuous
  obtain ⟨J,V,C,W,hJ⟩ := vertex_pair h₁ a
  obtain ⟨K,Z,L,U,hK⟩ := vertex_pair h₂ a
  have he : EqOn (sourceMatrix J C) (sourceMatrix K L) T := by
    intro b hb
    obtain ⟨_,_,_,_,hs⟩ := hr b hb
    apply source_ext hJ hK h₁ hD.symm hD.no_pair h₂ hE.symm hE.no_pair (ht hb)
    exact (continuation h h₁ hD.symm hD.no_pair h₂ hE.symm hE.no_pair
      (ht hb) (ht hb) hs).2
  have hc := he.of_subset_closure (hJ.continuous hD.no_pair) (hK.continuous hE.no_pair) ht hd
  have hv := vertex_ext hJ hK hD.symm hD.no_pair hE.symm hE.no_pair
    (fun _ hb => gram_ext hJ hK hD.symm hD.no_pair hE.symm hE.no_pair hc hb)
  have he' : EqOn D E (Ioi a) := fun _ hb => tide_ext hJ hK hD.no_pair hv hb
  exact he'.of_subset_closure h₁.continuousOn h₂.continuousOn Ioi_subset_Ici_self
    (by rw [closure_Ioi])

theorem DeterminesFrom.detects (h : DeterminesFrom S a T) : DetectsFrom S a T :=
  fun _ hd _ hs => h _ _ hd (observed_flat n) (fun b hb => (hs b hb).shared)

theorem DetectsFrom.quadratic (h : DetectsFrom S a T) (ht : T ⊆ Ioi a) (i : Fin n) :
    QuadraticSites S := by
  apply DetectsCompact.quadratic (a := a) _ i
  intro D hd hz hc
  refine h D hd ⟨a+1,a+5,by linarith,by linarith,?_⟩ (fun b hb => hc b (ht hb))
  intro t ht
  apply hz
  by_contra hh
  have h₁ : a+2 ≤ t := le_of_not_gt fun h' => hh (Or.inl h')
  have h₂ : t ≤ a+4 := le_of_not_gt fun h' => hh (Or.inr h')
  exact ht ⟨by linarith,by linarith⟩

theorem DetectsFrom.dense (h : DetectsFrom S a T) (i : Fin n) : Ioi a ⊆ closure T := by
  by_contra hn
  obtain ⟨l,r,hl,hr,ht⟩ := missing_window hn
  obtain ⟨D,_,hd,_,_,hz,hf,he,_⟩ := hidden_window i hr zero_lt_one
  have ha : a ∉ Ioo l r := fun h' => hl.not_gt h'.1
  have hc (b : ℝ) (hb : b ∈ T) : Catalogue D 0 S a b b := by
    refine ⟨Equiv.refl _,?_⟩
    intro p z _ t
    exact he (co a t z) (co b p.2 p.1) ha (ht b hb)
  have hh := h _ hd ⟨l,r,hl,hr,hf⟩ hc
  apply hz
  funext t
  rcases lt_or_ge t a with h₁|h₁
  · exact hf _ (fun h₂ => (h₁.trans hl).not_gt h₂.1)
  exact hh h₁

theorem future_sampling_iff (i : Fin n) (S : Set (FieldVec n)) (ht : T ⊆ Ioi a) :
    (DeterminesFrom S a T ↔ QuadraticSites S ∧ Ioi a ⊆ closure T) ∧
    (DetectsFrom S a T ↔ QuadraticSites S ∧ Ioi a ⊆ closure T) :=
  ⟨⟨fun h => ⟨h.detects.quadratic ht i,h.detects.dense i⟩,
      fun h => h.1.dense ht h.2⟩,
    ⟨fun h => ⟨h.quadratic ht i,h.dense i⟩,
      fun h => (h.1.dense ht h.2).detects⟩⟩

end Gravity.Plane
end

/-!
For a fixed receiver phase a+3, a whole open set of quadratic
source functions occurs. All the underlying waves can be taken
to vanish before a+2 and after a+4. No smooth choice of an
eigenbasis or of a receiver is required.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev LaunchCode (n : ℕ) := PairIndex n → ℝ

variable {n : ℕ} {a b c d t : ℝ} {M Q : Mat n} {r : FieldVec n}
  {p q : LaunchCode n} {D E : ℝ → Mat n} {S : Set (FieldVec n)}

def codeMatrix (p : LaunchCode n) : Mat n :=
  (1/3 : ℝ) • (1 : Mat n) + (2 : ℝ) • coefficientMatrix p

def codeForm (p : LaunchCode n) (z : FieldVec n) : ℝ :=
  p (Sym2.mk none none) + z ⬝ᵥ coefficientLinear p - (z ⬝ᵥ (codeMatrix p *ᵥ z)) / 2

def codeDomain (n : ℕ) (d : ℝ) : Set (LaunchCode n) :=
  {p | amplitude (coefficientMatrix p) < d}

theorem codeDomain_open (n : ℕ) (d : ℝ) : IsOpen (codeDomain n d) := by
  apply isOpen_lt _ continuous_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply (Sym2.mk (some i) (some j))).abs

theorem codeDomain_nonempty (n : ℕ) (hd : 0 < d) : (codeDomain n d).Nonempty := by
  refine ⟨0,?_⟩
  simpa [codeDomain,amplitude,coefficientMatrix] using hd

theorem coefficient_symm (p : LaunchCode n) : (coefficientMatrix p).IsSymm := by
  ext i j
  exact congrArg p Sym2.eq_swap

theorem codeMatrix_symm (p : LaunchCode n) : (codeMatrix p).IsSymm := by
  unfold Matrix.IsSymm codeMatrix
  rw [transpose_add,transpose_smul,transpose_one,transpose_smul,coefficient_symm p]

theorem codeMatrix_nonneg (hd : d ≤ 1/6) (hp : p ∈ codeDomain n d) (x : FieldVec n) :
    0 ≤ x ⬝ᵥ (codeMatrix p *ᵥ x) := by
  have hh := (abs_le.mp (form_bound (coefficientMatrix p) x)).1
  have he := mul_le_mul_of_nonneg_right
    ((show amplitude (coefficientMatrix p) < d from hp).le.trans hd) (self_nonneg x)
  rw [codeMatrix,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  linarith

theorem codeForm_injective (n : ℕ) : Function.Injective (codeForm (n := n)) := by
  have he (f : LaunchCode n) (z : ↥(sumSites n)) :
      quadraticEvaluation (sumSites n) f z = -codeForm f z.val - (z.val ⬝ᵥ z.val) / 6 := by
    change z.val ⬝ᵥ (coefficientMatrix f *ᵥ z.val) -
      (f (Sym2.mk none none) + z.val ⬝ᵥ coefficientLinear f) = _
    rw [codeForm,codeMatrix,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  intro p q hh
  apply (sum_quadratic n).eval_injective
  funext z
  rw [he,he,hh]

theorem diag_small (hQ : Qᵀ * Q = 1) (hm : M = Qᵀ * diagonal r * Q) (i : Fin n) :
    |r i| ≤ amplitude M := by
  have he : Q *ᵥ (Qᵀ *ᵥ basis i) = basis i := by
    rw [mulVec_mulVec,mul_eq_one_comm.mp hQ,one_mulVec]
  have hv := form_bound M (Qᵀ *ᵥ basis i)
  have hc : Qᵀᵀ * Qᵀ = 1 := by rw [transpose_transpose,mul_eq_one_comm.mp hQ]
  rw [frame_dot hc] at hv
  conv_lhs at hv => rw [hm,inFrame_dot,he,basis_dot,mulVec_diagonal]
  simpa [basis,basis_dot] using hv

theorem echo_interval (a : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/6 ∧ ∀ x : ℝ, |x| < d →
      Conformal.Chart (echoClock a (2*x)) (echoRate a (2*x)) (echoSlope a (2*x)) := by
  obtain ⟨M,hM,he⟩ := echo_bound a
  refine ⟨min (1/6) ((1/4)/M),by positivity,min_le_left _ _,?_⟩
  intro x hx
  have hu := (lt_div_iff₀ hM).mp (lt_min_iff.mp hx).2
  have hv (r : ℝ) (hr : |r| ≤ M) : |2*x*r| < 1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left hr (abs_nonneg x)]
  apply echo_chart
  · intro t
    linarith [(abs_lt.mp (hv _ (he t).1)).1]
  · intro t
    linarith [(abs_lt.mp (hv _ (he t).2)).2]

theorem code_realization (a : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/6 ∧ ∀ p ∈ codeDomain n d,
      ∃ (D : ℝ → Mat n) (x : FieldVec n) (v : ℝ), Observed D ∧
        (∀ t, EchoExterior a t → D t = 0) ∧
          latest D a (a+3) x v = codeForm p := by
  obtain ⟨d,h₀,h₁,h⟩ := echo_interval a
  refine ⟨d,h₀,h₁,?_⟩
  intro p hp
  obtain ⟨Q,r,hQ,hM⟩ := real_diagonalization (coefficient_symm p)
  let R : EchoScales n := fun i => echoSlope a (2 * r i)
  have hc (i : Fin n) := h (r i) (lt_of_le_of_lt (diag_small hQ hM i) hp)
  have hr : Observed (scaleTide R) := scale_observed (fun i => (hc i).smoothb)
  let D := inFrame Q (scaleTide R)
  have hd : Observed D := hr.inFrame hQ
  have ht : a < a+3 := by linarith
  obtain ⟨x,v,hv⟩ := latest_prescribe hd ht (p (Sym2.mk none none)) (coefficientLinear p)
  refine ⟨D,x,v,hd,?_,?_⟩
  · intro t hfar
    have hu : scaleTide R t = 0 := by
      have hh : (fun i => isoR 1 (R i) t) = 0 :=
        funext fun i => (echo_fixed a (2*r i) hfar).2.2.2
      rw [scaleTide,hh]
      exact diagonal_zero
    unfold D
    rw [inFrame,hu,mul_zero,zero_mul]
  · funext z
    have he : diagonal (fun i => 2 * r i) *ᵥ (Q *ᵥ z) =
        (2:ℝ) • (diagonal r *ᵥ (Q *ᵥ z)) := by
      funext i
      rw [mulVec_diagonal,Pi.smul_apply,mulVec_diagonal,smul_eq_mul,mul_assoc]
    rw [hv,codeForm,codeMatrix,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    unfold D
    rw [rotated_flight hr.symm hQ,show scaleTide R =
        scaleTide (fun i => echoSlope a (2 * r i)) by rfl,
      pulse_arrival (d := fun i => 2 * r i) hc ht,echo_peak,add_sub_cancel_left,
      hM,inFrame_dot,he,frame_dot hQ,dotProduct_smul,smul_eq_mul]
    ring

end Gravity.Plane
end

/-!
Earlier emission times do not require new free parameters.
Before the compact tide starts, the measured threshold is the
maximum of a quadratic function minus a Euclidean travel cost.
Its explicit maximizer is regular on an open parameter domain.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b c d t h : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {p q : LaunchCode n} {D E : ℝ → Mat n} {S : Set (FieldVec n)}

def flatCost (h : ℝ) (z y : FieldVec n) : ℝ :=
  ((y-z) ⬝ᵥ (y-z)) / (2*h)

theorem flat_cost (ht : t < a) (z y : FieldVec n) :
    flight (Reach (g 0)) t a z y = flatCost (a-t) z y := by
  obtain ⟨l,r,h₀,h₁⟩ := Conformal.line_through ht z y
  have he : r = (a-t)⁻¹ • (y-z) := by
    have hh : (a-t) • r = y-z := by
      rw [sub_smul,show a • r - t • r = Conformal.line l r a - Conformal.line l r t by
        unfold Conformal.line; abel,h₁,h₀]
    rw [← hh,inv_smul_smul₀ (sub_pos.mpr ht).ne']
  rw [flight_action (D := 0) continuous_const (Conformal.flat_beam n)
    (Conformal.line_field l r) ht h₀ h₁,(Conformal.line_deriv l r a).deriv,
    (Conformal.line_deriv l r t).deriv,← sub_dotProduct,he,dotProduct_smul,
    smul_eq_mul,flatCost]
  have hh := sub_pos.mpr ht
  field_simp

def travelMatrix (p : LaunchCode n) (h : ℝ) : Mat n := 1 + h • codeMatrix p

def maximizingPoint (p : LaunchCode n) (h : ℝ) (z : FieldVec n) :=
  (travelMatrix p h)⁻¹ *ᵥ (z + h • coefficientLinear p)

def earlierRead (p : LaunchCode n) (h : ℝ) (z : FieldVec n) :=
  codeForm p (maximizingPoint p h z) - flatCost h z (maximizingPoint p h z)

theorem travelUnit (hd : d ≤ 1/6) (hp : p ∈ codeDomain n d) (hh : 0 ≤ h) :
    IsUnit (travelMatrix p h).det := by
  apply isUnit_iff_ne_zero.mpr
  intro he
  obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hi := congrArg (fun y => x ⬝ᵥ y) hz
  change x ⬝ᵥ (travelMatrix p h *ᵥ x) = x ⬝ᵥ 0 at hi
  rw [travelMatrix,add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_zero,smul_eq_mul] at hi
  linarith [self_pos hx,mul_nonneg hh (codeMatrix_nonneg hd hp x)]

theorem maximizing_eq (hd : d ≤ 1/6) (hp : p ∈ codeDomain n d)
    (hh : 0 ≤ h) (z : FieldVec n) :
    maximizingPoint p h z - z =
      h • (coefficientLinear p - codeMatrix p *ᵥ maximizingPoint p h z) := by
  have he : travelMatrix p h *ᵥ maximizingPoint p h z = z + h • coefficientLinear p := by
    rw [maximizingPoint,mulVec_mulVec,mul_nonsing_inv _ (travelUnit hd hp hh),one_mulVec]
  rw [travelMatrix,add_mulVec,one_mulVec,smul_mulVec] at he
  rw [smul_sub]
  rw [sub_eq_sub_iff_add_eq_add,add_comm (h • coefficientLinear p)]
  exact he

theorem travel_difference (hh : 0 < h)
    (he : y - z = h • (coefficientLinear p - codeMatrix p *ᵥ y)) (w : FieldVec n) :
    codeForm p (y+w) - flatCost h z (y+w) =
      codeForm p y - flatCost h z y - (w ⬝ᵥ (codeMatrix p *ᵥ w))/2 -
        (w ⬝ᵥ w)/(2*h) := by
  have hs : y ⬝ᵥ (codeMatrix p *ᵥ w) = w ⬝ᵥ (codeMatrix p *ᵥ y) := by
    rw [symm_dot (codeMatrix_symm p),dotProduct_comm]
  have hc : w ⬝ᵥ (y-z) = h * (w ⬝ᵥ coefficientLinear p - w ⬝ᵥ (codeMatrix p *ᵥ y)) := by
    rw [he,dotProduct_smul,smul_eq_mul,dotProduct_sub]
  unfold codeForm flatCost
  rw [show y+w-z = y-z+w by abel]
  simp only [mulVec_add,add_dotProduct,dotProduct_add,hs,dotProduct_comm (y-z) w,hc]
  field_simp
  ring

theorem travel_maximum (hd : d ≤ 1/6) (hp : p ∈ codeDomain n d)
    (hh : 0 < h) (z y : FieldVec n) :
    codeForm p y - flatCost h z y ≤ earlierRead p h z := by
  let m := maximizingPoint p h z
  let w := y-m
  have he : m+w = y := by unfold w; abel
  have hx := travel_difference hh (maximizing_eq hd hp hh.le z) w
  change codeForm p (m+w) - flatCost h z (m+w) =
    earlierRead p h z - _ - _ at hx
  rw [he] at hx
  exact hx.le.trans ((sub_le_self _ (div_nonneg (self_nonneg w) (by positivity))).trans
    (sub_le_self _ (div_nonneg (codeMatrix_nonneg hd hp w) (by positivity))))

end Gravity.Plane
end

/-!
Regularity of the algebraic family of source thresholds. The map
from the quadratic coefficients to earlier readings is smooth on
a neighbourhood of zero, including any number of phased launches.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b d t h : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {p q : LaunchCode n} {D E : ℝ → Mat n} {L : Set (Sender n)}

def codeLinearMap (n : ℕ) : LaunchCode n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := coefficientMatrix
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem codeMatrix_smooth (n : ℕ) : ContDiff ℝ 1 (codeMatrix (n := n)) :=
  contDiff_const.add ((contDiff_const (c := (2 : ℝ))).smul (codeLinearMap n).contDiff)

theorem codeVector_smooth (n : ℕ) : ContDiff ℝ 1 (coefficientLinear (n := n)) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_apply ℝ (fun _ : PairIndex n => ℝ) (Sym2.mk none (some i))

theorem matrix_apply_smooth {A : LaunchCode n → Mat n} {f : LaunchCode n → FieldVec n}
    (hA : ContDiffAt ℝ 1 A p) (hf : ContDiffAt ℝ 1 f p) :
    ContDiffAt ℝ 1 (fun q => A q *ᵥ f q) p := by
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ 1 (fun q => ∑ j, A q i j * f q j) p
  apply ContDiffAt.sum
  intro j _
  exact (((Parallel.eval i j).toContinuousLinearMap.contDiff.contDiffAt).comp p hA).mul
    (contDiffAt_pi.mp hf j)

theorem dot_smooth {f g : LaunchCode n → FieldVec n}
    (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 g p) :
    ContDiffAt ℝ 1 (fun q => f q ⬝ᵥ g q) p := by
  change ContDiffAt ℝ 1 (fun q => ∑ j, f q j * g q j) p
  apply ContDiffAt.sum
  intro j _
  exact (contDiffAt_pi.mp hf j).mul (contDiffAt_pi.mp hg j)

theorem maximizing_smooth (hd : d ≤ 1/6) (hp : p ∈ codeDomain n d)
    (hh : 0 ≤ h) (z : FieldVec n) :
    ContDiffAt ℝ 1 (fun q => maximizingPoint q h z) p := by
  have ha : ContDiff ℝ 1 (fun q : LaunchCode n => travelMatrix q h) :=
    contDiff_const.add ((contDiff_const (c := h)).smul (codeMatrix_smooth n))
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (travelUnit hd hp hh)
  have he : ContDiffAt ℝ 1 Ring.inverse (travelMatrix p h) := by
    exact (hu.unit_spec ▸ (contDiffAt_ringInverse ℝ (n := 1) hu.unit) :
      ContDiffAt ℝ 1 Ring.inverse (travelMatrix p h))
  have hi : ContDiffAt ℝ 1 (fun q : LaunchCode n => (travelMatrix q h)⁻¹) p := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact he.comp p ha.contDiffAt
  exact matrix_apply_smooth hi (contDiffAt_const.add
    ((contDiffAt_const (c := h)).smul (codeVector_smooth n).contDiffAt))

theorem earlier_smooth (hd : d ≤ 1/6) (hp : p ∈ codeDomain n d)
    (hh : 0 ≤ h) (z : FieldVec n) : ContDiffAt ℝ 1 (fun q => earlierRead q h z) p := by
  have hm := maximizing_smooth hd hp hh z
  have hk : ContDiffAt ℝ 1 (fun q : LaunchCode n => q (Sym2.mk none none)) p :=
    (contDiff_apply ℝ (fun _ : PairIndex n => ℝ) _).contDiffAt
  exact ((hk.add (dot_smooth hm (codeVector_smooth n).contDiffAt)).sub
    ((dot_smooth hm (matrix_apply_smooth (codeMatrix_smooth n).contDiffAt hm)).div_const _)).sub
    ((dot_smooth (hm.sub contDiffAt_const) (hm.sub contDiffAt_const)).div_const _)

def earlierReadings (L : Set (Sender n)) (a : ℝ) (p : LaunchCode n) (l : ↥L) : ℝ :=
  earlierRead p (a-l.val.1) l.val.2

theorem earlierReadings_smooth [Fintype L] (hd : d ≤ 1/6) (hl : ∀ l ∈ L, l.1 ≤ a) :
    ContDiffOn ℝ 1 (earlierReadings L a) (codeDomain n d) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  exact contDiffAt_pi.mpr fun l =>
    earlier_smooth hd hp (sub_nonneg.mpr (hl _ l.property)) l.val.2

end Gravity.Plane
end

/-!
The algebraic threshold is exactly the actual AC reachable set.
For an earlier source the maximum is attained on the launch plane.
The equal-time case follows directly from the vertical generators.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b d t h v w : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {p q : LaunchCode n} {D E : ℝ → Mat n} {L : Set (Sender n)}

theorem before_flat (hd : ∀ s, EchoExterior a s → D s = 0)
    (ht : t < a) (z y : FieldVec n) (h r : ℝ) :
    Reach (g D) (co t h z) (co a r y) ↔ flatCost (a-t) z y ≤ r-h := by
  have he : EqOn D 0 (Icc t a) := fun s hs => hd _ (Or.inl (by linarith [hs.2]))
  have h₀ := Conformal.observed_flat n
  rw [reach_eq_on (p := co t h z) (q := co a r y) he,
    flight_iff h₀.smooth.continuous (Conformal.flat_beam n) h₀.no_pair ht,flat_cost ht]

theorem reads_before (hd : Observed D) (hf : ∀ s, EchoExterior a s → D s = 0)
    (hv : latest D a (a+3) x v = codeForm p)
    (hs : d ≤ 1/6) (hp : p ∈ codeDomain n d) (ht : t < a) (z : FieldVec n) (h : ℝ) :
    Reach (g D) (co t h z) (co (a+3) v x) ↔ h ≤ earlierRead p (a-t) z := by
  have hu : a < a+3 := by linarith
  rw [exact_relay hd ht hu]
  simp only [before_flat hf ht,latest_iff hd.smooth.continuous hd.symm hd.no_pair hu,hv]
  constructor
  · rintro ⟨y,r,h₀,h₁⟩
    exact (show h ≤ codeForm p y - flatCost (a-t) z y by linarith).trans
      (travel_maximum hs hp (sub_pos.mpr ht) z y)
  intro he
  unfold earlierRead at he
  exact ⟨maximizingPoint p (a-t) z,codeForm p (maximizingPoint p (a-t) z),by linarith,le_rfl⟩

theorem read_equal_time (p : LaunchCode n) (z : FieldVec n) :
    earlierRead p 0 z = codeForm p z := by
  have hh : maximizingPoint p 0 z = z := by simp [maximizingPoint,travelMatrix]
  rw [earlierRead,hh]
  simp [flatCost]

theorem reads_earlier (hd : Observed D) (hf : ∀ s, EchoExterior a s → D s = 0)
    (hv : latest D a (a+3) x v = codeForm p)
    (hs : d ≤ 1/6) (hp : p ∈ codeDomain n d) (ht : t ≤ a) (z : FieldVec n) (h : ℝ) :
    Reach (g D) (co t h z) (co (a+3) v x) ↔ h ≤ earlierRead p (a-t) z := by
  rcases ht.eq_or_lt with rfl|hl
  · rw [latest_iff hd.smooth.continuous hd.symm hd.no_pair (by linarith),hv,
      sub_self,read_equal_time]
  exact reads_before hd hf hv hs hp hl z h

end Gravity.Plane
end

/-!
Sharp sender count for inferring an order comparison between
receivers in an unknown background. Earlier launch phases and
locations need not be the same, nor be independent.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b d t h v w : ℝ} {M Q : Mat n} {x y z : FieldVec n}
  {p q : LaunchCode n} {D E : ℝ → Mat n} {L : Set (Sender n)} {S : Set (FieldVec n)}

def CrossReads (D E : ℝ → Mat n) (L : Set (Sender n)) (b c : ℝ)
    (x y : FieldVec n) (v w : ℝ) : Prop :=
  ∀ l ∈ L, ∀ h, Reach (g D) (co l.1 h l.2) (co b v x) ↔
    Reach (g E) (co l.1 h l.2) (co c w y)

def PairedTest (L : Set (Sender n)) (a : ℝ) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E →
    (∀ s, EchoExterior a s → D s = 0) → (∀ s, EchoExterior a s → E s = 0) →
    ∀ x y v w, CrossReads D E L (a+3) (a+3) x y v w →
      ∀ z r, Reach (g D) (co (a+1) r z) (co (a+3) v x) ↔
        Reach (g E) (co (a+1) r z) (co (a+3) w y)

def OrderFrom (L : Set (Sender n)) (a : ℝ) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E →
    ∀ b c b' c', a < b → a < c → a < b' → a < c' → ∀ x x' y y' v v' w w',
    CrossReads D E L b b' x x' v v' → CrossReads D E L c c' y y' w w' →
      (Reach (g D) (co b v x) (co c w y) ↔ Reach (g E) (co b' v' x') (co c' w' y'))

theorem OrderFrom.paired (h : OrderFrom L a) : PairedTest L a := by
  intro D E hd he hf hg x y v w hr z r
  have heq : CrossReads D E L (a+1) (a+1) z z r r := by
    intro l _ t
    have hu : EqOn D E (Icc l.1 (a+1)) := by
      intro s hs
      have hh : EchoExterior a s := Or.inl (by linarith [hs.2])
      exact (hf s hh).trans (hg s hh).symm
    exact reach_eq_on (p := co l.1 t l.2) (q := co (a+1) r z) hu
  exact h _ _ hd he _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
    _ _ _ _ _ _ _ _ heq hr

theorem PairedTest.implies (h : PairedTest L a) (hd : Observed D) (he : Observed E)
    (hf : ∀ s, EchoExterior a s → D s = 0) (hg : ∀ s, EchoExterior a s → E s = 0)
    (hr : CrossReads D E L (a+3) (a+3) x y v w) :
    latest D a (a+3) x v = latest E a (a+3) y w := by
  have hu : a < a+3 := by linarith
  have hs : SameLaunch D E univ a (a+3) (a+3) x y v w := by
    intro z _ r
    have h₁ : a < a+1 := by linarith
    have h₂ : a+1 < a+3 := by linarith
    rw [exact_relay hd h₁ h₂,exact_relay he h₁ h₂]
    refine exists_congr fun s => exists_congr fun t =>
      and_congr ?_ (h D E hd he hf hg _ _ _ _ hr s t)
    have hi := (echo_initial hf).trans (echo_initial hg).symm
    exact reach_eq_on (p := co a r z) (q := co (a+1) t s) hi
  exact funext fun z => (sameLaunch_iff hd.smooth.continuous hd.symm hd.no_pair
    he.smooth.continuous he.symm he.no_pair hu hu).mp hs (mem_univ z)

theorem PairedTest.smooth_encoding (h : PairedTest L a) [Fintype L]
    (hl : ∀ l ∈ L, l.1 ≤ a) :
    ∃ U : Set (LaunchCode n), IsOpen U ∧ U.Nonempty ∧
      ContDiffOn ℝ 1 (earlierReadings L a) U ∧ Set.InjOn (earlierReadings L a) U := by
  obtain ⟨d,h₀,h₁,hf⟩ := code_realization (n := n) a
  refine ⟨codeDomain n d,codeDomain_open n d,codeDomain_nonempty n h₀,
    earlierReadings_smooth h₁ hl,?_⟩
  intro p hp q hq heq
  obtain ⟨D,x,v,hd,hD,hv⟩ := hf p hp
  obtain ⟨E,y,w,he,hE,hw⟩ := hf q hq
  have hr : CrossReads D E L (a+3) (a+3) x y v w := by
    intro l hh t
    rw [reads_earlier hd hD hv h₁ hp (hl _ hh),reads_earlier he hE hw h₁ hq (hl _ hh)]
    have he' : earlierRead p (a-l.1) l.2 = earlierRead q (a-l.1) l.2 := congrFun heq ⟨l,hh⟩
    rw [he']
  apply codeForm_injective n
  rw [← hv,← hw]
  exact h.implies hd he hD hE hr

theorem PairedTest.minimum (h : PairedTest L a) (hl : ∀ l ∈ L, l.1 ≤ a) :
    ((Nat.choose (n+2) 2 : ℕ) : ENat) ≤ L.encard := by
  classical
  by_cases hf : L.Finite
  · let := hf.fintype
    obtain ⟨U,ho,hne,hc,hi⟩ := h.smooth_encoding hl
    have hh := smooth_injection_dim ho hne hc hi
    simp only [LaunchCode,Module.finrank_pi,PairIndex,Sym2.card,Fintype.card_option,
      Fintype.card_fin] at hh
    rw [Set.encard,ENat.card_eq_coe_fintype_card]
    exact_mod_cast hh
  · rw [Infinite.encard_eq hf]
    exact le_top

theorem crossReads_launch {c : ℝ} :
    CrossReads D E (launch a S) b c x y v w ↔ SameLaunch D E S a b c x y v w := by
  constructor
  · exact fun h z hz => h _ ⟨z,hz,rfl⟩
  · rintro h _ ⟨z,hz,rfl⟩
    exact h z hz

theorem orderFrom_launch : OrderFrom (launch a S) a ↔ FutureTransfer S a := by
  simp only [OrderFrom,FutureTransfer,crossReads_launch]

theorem paired_launch_iff (i : Fin n) : PairedTest (launch a S) a ↔ QuadraticSites S := by
  refine ⟨fun h => ?_,fun h => (orderFrom_launch.mpr (h.transfer i a)).paired⟩
  apply FlatTrial.quadratic (a := a)
  intro D hd hz y w hr
  exact h D 0 hd (Conformal.observed_flat n) hz (fun _ _ => rfl)
    0 y 0 w (crossReads_launch.mpr hr)

theorem order_optimum (i : Fin n) (a : ℝ) :
    (launch a (sumSites n)).encard = ((Nat.choose (n+2) 2 : ℕ) : ENat) ∧
    OrderFrom (launch a (sumSites n)) a ∧
    ∀ K : Set (Sender n), (∀ l ∈ K, l.1 ≤ a) → PairedTest K a →
      ((Nat.choose (n+2) 2 : ℕ) : ENat) ≤ K.encard := by
  have he : Function.Injective (fun x : FieldVec n => (a,x)) := fun _ _ h => congrArg Prod.snd h
  refine ⟨?_,orderFrom_launch.mpr ((sum_quadratic n).transfer i a),fun _ hK h => h.minimum hK⟩
  rw [launch,he.encard_image,sum_count]

end Gravity.Plane
end

/-!
The local limit of the synchronized source quadratic needs only
continuity of the tide. Distant conjugate points are irrelevant.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b t : ℝ} {M Q : Mat n}
  {D E J V C W K Z L U : ℝ → Mat n}

theorem matrix_rate (hj : HasDerivAt J M a) (hz : J a = 0) :
    Tendsto (fun t => (t-a)⁻¹ • J t) (𝓝[>] a) (𝓝 M) := by
  apply (hasDerivAt_iff_tendsto_slope_left_right.mp hj).2.congr'
  exact Eventually.of_forall fun t => by rw [slope_def_module,hz,sub_zero]

theorem matrix_lhopital {f f' : ℝ → Mat n} {g g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hu : ∀ t > a, g' t ≠ 0) (hz : f a = 0) (hh : g a = 0)
    (hd : Tendsto (fun t => (g' t)⁻¹ • f' t) (𝓝[>] a) (𝓝 M)) :
    Tendsto (fun t => (g t)⁻¹ • f t) (𝓝[>] a) (𝓝 M) := by
  have he (i j : Fin n) : Tendsto (fun t => (g t)⁻¹ * f t i j) (𝓝[>] a) (𝓝 (M i j)) := by
    let m := (Parallel.eval i j).toContinuousLinearMap
    have hu' : ∀ᶠ t in 𝓝[>] a, g' t ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hu t ht
    have hf' (t : ℝ) : HasDerivAt (fun s => f s i j) (f' t i j) t :=
      m.hasFDerivAt.comp_hasDerivAt t (hf t)
    have h₀ : Tendsto (fun t => f t i j) (𝓝[>] a) (𝓝 0) := by
      simpa only [hz,Matrix.zero_apply] using (hf' a).continuousAt.continuousWithinAt
        (s := Ioi a) |>.tendsto
    have h₁ : Tendsto g (𝓝[>] a) (𝓝 0) := by
      simpa only [hh] using (hg a).continuousAt.continuousWithinAt (s := Ioi a) |>.tendsto
    have h₂ : Tendsto (fun t => f' t i j / g' t) (𝓝[>] a) (𝓝 (M i j)) := by
      simp only [div_eq_inv_mul]
      exact (m.continuous.tendsto M).comp hd
    simpa only [div_eq_inv_mul] using HasDerivAt.lhopital_zero_nhdsGT
      (Eventually.of_forall hf') (Eventually.of_forall hg) hu' h₀ h₁ h₂
  have hv : Tendsto (fun t j i => (g t)⁻¹ * f t i j) (𝓝[>] a)
      (𝓝 (fun j i => M i j)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => he i j
  exact ((columns n).toContinuousLinearMap.continuous.tendsto _).comp hv

theorem VertexPair.remainder (h : VertexPair D a J V C W) (hd : Continuous D) :
    Tendsto (fun t => ((t-a)^3)⁻¹ • ((t-a) • C t - J t))
      (𝓝[>] a) (𝓝 ((-(1/3):ℝ) • D a)) := by
  let f (t : ℝ) := (t-a) • C t - J t
  let f' (t : ℝ) := C t + (t-a) • W t - V t
  let f'' (t : ℝ) := W t + W t + (t-a) • (-(D t * C t)) + D t * J t
  have h₀ (t : ℝ) : HasDerivAt f (f' t) t := by
    apply ((((hasDerivAt_id' t).sub_const a).smul (h.2.2.2.1 t).1).sub (h.1 t).1).congr_deriv
    simp [f',add_comm]
  have h₁ (t : ℝ) : HasDerivAt f' (f'' t) t := by
    apply (((h.2.2.2.1 t).1.add (((hasDerivAt_id' t).sub_const a).smul
      (h.2.2.2.1 t).2)).sub (h.1 t).2).congr_deriv
    simp only [f'',one_smul,sub_neg_eq_add]
    abel
  have h₂ (t : ℝ) : HasDerivAt (fun s => (s-a)^3) (3*(t-a)^2) t := by
    apply (((hasDerivAt_id' t).sub_const a).pow 3).congr_deriv
    ring
  have h₃ (t : ℝ) : HasDerivAt (fun s => 3*(s-a)^2) (6*(t-a)) t := by
    apply ((((hasDerivAt_id' t).sub_const a).pow 2).const_mul 3).congr_deriv
    ring
  apply matrix_lhopital h₀ h₂ (fun t ht => by have := sub_pos.mpr ht; positivity)
    (by simp [f,h.2.1]) (by simp)
  apply matrix_lhopital h₁ h₃ (fun t ht => by have := sub_pos.mpr ht; positivity)
    (by simp [f',h.2.2.2.2.1,h.2.2.1]) (by simp)
  have hw := matrix_rate (h.2.2.2.1 a).2 h.2.2.2.2.2
  have hj := matrix_rate (h.1 a).1 h.2.1
  rw [h.2.2.2.2.1,mul_one] at hw
  rw [h.2.2.1] at hj
  have hc : Tendsto C (𝓝[>] a) (𝓝 1) := by
    rw [← h.2.2.2.2.1]
    exact (h.2.2.2.1 a).1.continuousAt.continuousWithinAt
  have hm : Tendsto D (𝓝[>] a) (𝓝 (D a)) := hd.continuousWithinAt
  have hh := (tendsto_const_nhds (x := (6:ℝ)⁻¹)).smul
    (((hw.add hw).add (hm.mul hc).neg).add (hm.mul hj))
  rw [mul_one,show (6:ℝ)⁻¹ • (-D a + -D a + -D a + D a) = (-(1/3):ℝ) • D a by module] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hu : t-a ≠ 0 := (sub_pos.mpr ht).ne'
  unfold f''
  rw [mul_inv,mul_smul]
  simp only [smul_add,inv_smul_smul₀ hu,Matrix.mul_smul]

end Gravity.Plane
end

/-!
Normalize the source threshold by subtracting its Euclidean pole.
The limit reads the actual tide at the emission point. For launch
and reception in the same short interval, the unrestricted causal
order is unchanged by replacing the exterior.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b t : ℝ} {M Q : Mat n}
  {D E J V C W K Z L U : ℝ → Mat n} {S : Set (FieldVec n)}

theorem inv_rescale {x : ℝ} (hx : x ≠ 0) (hm : IsUnit M.det) :
    (x⁻¹ • M)⁻¹ = x • M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_nonsing_inv _ hm,inv_smul_smul₀ hx]

theorem VertexPair.source_limit (h : VertexPair D a J V C W) (hd : Continuous D)
    (ha : ∀ s t, ¬ Conjugate D s t) :
    Tendsto (fun t => (t-a)⁻¹ • (sourceMatrix J C t - (t-a)⁻¹ • (1 : Mat n)))
      (𝓝[>] a) (𝓝 ((-(1/3):ℝ) • D a)) := by
  have hj := matrix_rate (h.1 a).1 h.2.1
  rw [h.2.2.1] at hj
  have hi : ContinuousAt (fun m : Mat n => m⁻¹) 1 := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ (n := 1) (1 : (Mat n)ˣ)).continuousAt
  have hv := (hi.tendsto.comp hj).mul (h.remainder hd)
  simp only [inv_one,one_mul] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t-a ≠ 0 := (sub_pos.mpr ht).ne'
  have hu := h.regular ha ht
  change (((t-a)⁻¹ • J t)⁻¹) * (((t-a)^3)⁻¹ • ((t-a) • C t - J t)) = _
  rw [inv_rescale hn hu,Matrix.smul_mul,Matrix.mul_smul,mul_sub,Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ hu,sourceMatrix]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  field_simp

def shortRead (D : ℝ → Mat n) (a b : ℝ) (z : FieldVec n) :=
  (-6 / (b-a)) * (flight (Reach (g D)) a b z 0 - (b-a)⁻¹ * (z ⬝ᵥ z) / 2)

theorem shortRead_regular (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ s t, ¬ Conjugate D s t) (a : ℝ) (z : FieldVec n) :
    Tendsto (fun t => shortRead D a t z) (𝓝[>] a) (𝓝 (z ⬝ᵥ (D a *ᵥ z))) := by
  obtain ⟨J,V,C,W,h⟩ := vertex_pair hd a
  let L := (quadLinear z).toContinuousLinearMap
  have hi : -3 * L ((-(1/3):ℝ) • D a) = z ⬝ᵥ (D a *ᵥ z) := by
    change -3 * (z ⬝ᵥ (((-(1/3):ℝ) • D a) *ᵥ z)) = _
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    ring
  rw [← hi]
  apply ((tendsto_const_nhds (x := (-3:ℝ))).mul
    ((L.continuous.tendsto _).comp (h.source_limit hd ha))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change -3 * (z ⬝ᵥ (((t-a)⁻¹ • (sourceMatrix J C t - (t-a)⁻¹ • (1 : Mat n))) *ᵥ z)) = _
  rw [shortRead,(h.source hd hs ha ht).2,smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,
    dotProduct_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem shortRead_limit (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (a : ℝ) (z : FieldVec n) :
    Tendsto (fun t => shortRead D a t z) (𝓝[>] a) (𝓝 (z ⬝ᵥ (D a *ᵥ z))) := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd hs a
  rw [hi ht]
  apply (shortRead_regular he hu ha a z).congr'
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩] with b hb
  rw [shortRead,shortRead,flight_replace (hi.mono (Icc_subset_Ioo ht.1 hb.2))]

end Gravity.Plane
end

/-!
Shared readings along arbitrarily short windows need no assumptions
on long-range focusing. Passing to the quotient by affine functions
recovers the tide up to the exact quadratic ambiguity of the array.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {a b t : ℝ} {M Q : Mat n}
  {D E J V C W K Z L U : ℝ → Mat n} {S : Set (FieldVec n)}

theorem reading_affine_regular (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ s t, ¬ Conjugate D s t) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hf : ∀ s t, ¬ Conjugate E s t) (hab : a < b) :
    SharedReading D E S a b b ↔ AffineGap D E S a b b :=
  ⟨fun h => h.regular hd hs ha he ht hf hab hab,
    fun h => (h.regular hd hs ha he ht hf hab hab).shared⟩

theorem shared_replace {c : ℝ} {D' E' : ℝ → Mat n}
    (hd : EqOn D D' (Icc a b)) (he : EqOn E E' (Icc a c)) :
    SharedReading D E S a b c ↔ SharedReading D' E' S a b c := by
  unfold SharedReading SameLaunch
  refine exists_congr fun x => exists_congr fun y => exists_congr fun v =>
    exists_congr fun w => forall_congr' fun z => forall_congr' fun _ => forall_congr' fun r => ?_
  exact iff_congr (reach_eq_on (p := co a r z) (q := co b v x) hd)
    (reach_eq_on (p := co a r z) (q := co c w y) he)

theorem catalogue_replace {c : ℝ} {D' E' : ℝ → Mat n}
    (hd : EqOn D D' (Icc a b)) (he : EqOn E E' (Icc a c)) :
    Catalogue D E S a b c ↔ Catalogue D' E' S a b c := by
  unfold Catalogue ReceiverMatch SameLaunch
  refine exists_congr fun F => forall_congr' fun p => forall_congr' fun z =>
    forall_congr' fun _ => forall_congr' fun r => ?_
  exact iff_congr (reach_eq_on (p := co a r z) (q := co b p.2 p.1) hd)
    (reach_eq_on (p := co a r z) (q := co c (F p).2 (F p).1) he)

theorem local_catalogue (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (S : Set (FieldVec n)) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, SharedReading D E S a b b ↔ Catalogue D E S a b b := by
  obtain ⟨l,r,D',hu,h₁,h₂,h₃,h₄⟩ := patch_model hd hs a
  obtain ⟨m,s,E',hv,k₁,k₂,k₃,k₄⟩ := patch_model he ht a
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr
    ⟨min r s,lt_min hu.2 hv.2,Subset.rfl⟩] with b hb
  have hD := h₄.mono (Icc_subset_Ioo hu.1 (lt_min_iff.mp hb.2).1)
  have hE := k₄.mono (Icc_subset_Ioo hv.1 (lt_min_iff.mp hb.2).2)
  rw [shared_replace hD hE,catalogue_replace hD hE]
  exact ⟨fun h => ((reading_affine_regular h₁ h₂ h₃ k₁ k₂ k₃ hb.1).mp h).regular
    h₁ h₂ h₃ k₁ k₂ k₃ hb.1 hb.1, Catalogue.shared⟩

theorem reading_affine_near (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (S : Set (FieldVec n)) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, SharedReading D E S a b b ↔ AffineGap D E S a b b := by
  obtain ⟨l,r,D',hu,h₁,h₂,h₃,h₄⟩ := patch_model hd hs a
  obtain ⟨m,s,E',hv,k₁,k₂,k₃,k₄⟩ := patch_model he ht a
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr
    ⟨min r s,lt_min hu.2 hv.2,Subset.rfl⟩] with b hb
  have hD := h₄.mono (Icc_subset_Ioo hu.1 (lt_min_iff.mp hb.2).1)
  have hE := k₄.mono (Icc_subset_Ioo hv.1 (lt_min_iff.mp hb.2).2)
  rw [shared_replace hD hE,reading_affine_regular h₁ h₂ h₃ k₁ k₂ k₃ hb.1]
  unfold AffineGap
  rw [flight_replace hD,flight_replace hE]

def VanishesModuloAffine (S : Set (FieldVec n)) (M : Mat n) : Prop :=
  ∃ (k : ℝ) (r : FieldVec n), ∀ z ∈ S, z ⬝ᵥ (M *ᵥ z) = k + z ⬝ᵥ r

def SharedGerm (D E : ℝ → Mat n) (S : Set (FieldVec n)) (a : ℝ) : Prop :=
  ∃ᶠ b in 𝓝[>] a, SharedReading D E S a b b

theorem SharedGerm.defect (h : SharedGerm D E S a)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E)
    (ht : ∀ t, (E t).IsSymm) : VanishesModuloAffine S (D a - E a) := by
  let m (z : ↥S) : ℝ := z.val ⬝ᵥ ((D a - E a) *ᵥ z.val)
  let f (b : ℝ) (z : ↥S) := shortRead D a b z.val - shortRead E a b z.val
  have hf : Tendsto f (𝓝[>] a) (𝓝 m) := by
    refine tendsto_pi_nhds.mpr fun z => ?_
    unfold m
    rw [sub_mulVec,dotProduct_sub]
    exact (shortRead_limit hd hs a z.val).sub (shortRead_limit he ht a z.val)
  have hv : ∃ᶠ b in 𝓝[>] a, f b ∈ LinearMap.range (siteEvaluation S) := by
    have hi := (show ∃ᶠ b in 𝓝[>] a, SharedReading D E S a b b from h).and_eventually
      (reading_affine_near hd hs he ht S a)
    apply hi.mono
    rintro b ⟨hh,hb⟩
    obtain ⟨k,r,hr⟩ := hb.mp hh
    refine ⟨((-6/(b-a)) • r,(-6/(b-a))*k),?_⟩
    funext z
    change (-6/(b-a))*k + z.val ⬝ᵥ ((-6/(b-a)) • r) = _
    rw [dotProduct_smul,smul_eq_mul,← mul_add,← hr z.val z.property]
    unfold f shortRead
    ring
  obtain ⟨p,hp⟩ := (LinearMap.range (siteEvaluation S)).isClosed_of_finiteDimensional
    |>.mem_of_frequently_of_tendsto hv hf
  exact ⟨p.2,p.1,fun z hz => (congrFun hp ⟨z,hz⟩).symm⟩

theorem SharedGerm.eq (h : SharedGerm D E S a) (hq : QuadraticSites S)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E)
    (ht : ∀ t, (E t).IsSymm) : D a = E a := by
  obtain ⟨k,r,hr⟩ := h.defect hd hs he ht
  exact sub_eq_zero.mp (hq _ k r ((hs a).sub (ht a)) hr).1

end Gravity.Plane
end
