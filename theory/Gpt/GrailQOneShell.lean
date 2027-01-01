import Gpt.GrailQOneMoment
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp

/-! No pointwise growth assumption. Every transferred rim remains away
from the origin for large dilations. Apply conservation in annuli. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

variable {χ ψ : ℝ → Vel → ℝ} {e : ℝ}

def Hole (χ : ℝ → Vel → ℝ) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in atTop, ∀ z, χ r⁻¹ z ≠ 0 → 1 ≤ K * norm3 z

lemma rim_hole (hv : a2 v < 1) : Hole (fun _ => rim v) :=
  ⟨1,le_rfl,Eventually.of_forall fun _ _ h => by simpa using (rim_bounds hv h).1⟩

lemma Hole.pass (h : Hole χ) (hk : Kernel χ) (w : Vel) : Hole (transfer χ w) := by
  obtain ⟨K,hK,he⟩ := h
  have hp := zero_lt_one.trans_le hK
  refine ⟨2*K,by linarith,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2*K*norm3 w)] with r hr hr' hw
  have hz := zero_lt_one.trans_le hr'
  intro z hn
  by_contra! h
  have ha : χ r⁻¹ z = 0 := by
    by_contra hy
    linarith only [h,hr z hy]
  have hb : χ r⁻¹ (z + r⁻¹ • (-w)) = 0 := by
    by_contra hy
    have hu := hr _ hy
    have ht := norm3_add z (r⁻¹ • (-w))
    rw [norm3_mul,norm3_neg,abs_inv,abs_of_pos hz] at ht
    have hd : 2*K * (r⁻¹ * norm3 w) ≤ 1 := by
      rw [← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ hz,one_mul]
      exact hw
    linarith only [hu,h,hd,mul_le_mul_of_nonneg_left ht hp.le]
  have ht := hk.step r⁻¹ z w
  rw [ha,hb,sub_zero] at ht
  exact mul_ne_zero (inv_ne_zero hz.ne') hn ht.symm

lemma transfer_shell (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (a : Vel)
    (ht : Move S m T) (hk : Kernel χ) (hs : Hole χ) :
    ∃ ψ, Kernel ψ ∧ Hole ψ ∧ ∀ r : ℝ, 1 ≤ r →
      r^m * weighted T n v a χ r = weighted S n v a ψ r := by
  induction ht generalizing χ with
  | start => exact ⟨χ,hk,hs,fun r _ => by simp⟩
  | @step j U hu w ih =>
    obtain ⟨ψ,hψ,hψ',he⟩ := ih (hk.pass w) (hs.pass hk w)
    refine ⟨ψ,hψ,hψ',fun r hr => ?_⟩
    rw [pow_succ,mul_assoc,transfer_one (hu.reg h) (hu.stable hv) n a w hk hr,he r hr]

def Slow (S : Tensor) (m : ℕ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∀ U : ℝ,
    ∃ R : ℝ, U ≤ R ∧ window S A R < ε * R^m

lemma Slow.close (hw : Slow S m) (hA : 1 < A) {C T P : ℝ}
    (hu : ∀ R : ℝ, T ≤ R → R^m * P ≤ C * window S A R) : P ≤ 0 := by
  by_contra! hh
  have he : 0 < |C|+1 := by positivity
  obtain ⟨R,hR,hr⟩ := hw A hA (P/(|C|+1)) (div_pos hh he) (max T 1)
  obtain ⟨ht,hg⟩ := max_le_iff.mp hR
  have hm := mul_le_mul_of_nonneg_right (show C ≤ |C|+1 from by linarith [le_abs_self C])
    (window_nonneg S A R)
  rw [div_mul_eq_mul_div,lt_div_iff₀ he] at hr
  linarith only [hu R ht,hm,hr]

lemma shell_bound (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hv : v ∈ Stable S) (a : Vel) (n : ℕ) (hk : Kernel χ) (hs : Hole χ) :
    ∃ A B C U : ℝ, 1 < A ∧ 1 ≤ B ∧ ∀ R : ℝ, U ≤ R →
      1 ≤ R ∧ (B*R)^3 * |weighted S n v a χ (B*R)| ≤ C * R^n * window S A R := by
  obtain ⟨K,hK,hh⟩ := hs
  obtain ⟨T,ht⟩ := eventually_atTop.mp hh
  obtain ⟨D,hD,hd⟩ := hk.bound
  have hc := isCompact_closedBall (0:Vel) D
  obtain ⟨J,hJ⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hc).exists_bound_of_continuousOn
    hk.smooth.continuous.continuousOn
  obtain ⟨B,A,hB,hA,hw⟩ := shell_times hv ho hp hl (le_max_left 1 (K*D))
  have ha := zero_lt_one.trans hA
  have hkb := one_le_mul_of_one_le_of_one_le hK hB
  have hK' := zero_lt_one.trans_le hK
  refine ⟨A,K*B,|J| * 16*A^n,max 1 (max T (norm3 a)),hA,hkb,?_⟩
  intro R hr
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hr' := zero_lt_one.trans_le h₁
  have hx := le_mul_of_one_le_left hr'.le hkb
  let r := K*B*R
  have hr₀ : 1 ≤ r := h₁.trans hx
  refine ⟨h₁,charged (v := v) (a := a) h ho hp (zero_lt_one.trans_le hr₀) ?_⟩
  intro z
  rw [abs_mul]
  by_cases hz : χ r⁻¹ z = 0
  · rw [hz,abs_zero,zero_mul]
    exact mul_nonneg (by positivity) (ledger_nonneg ..)
  have hu : norm3 z ≤ D := not_lt.mp fun hh => hz (hd _ (in_unit hr₀) z hh)
  have hg : |χ r⁻¹ z| ≤ |J| := by
    rw [← Real.norm_eq_abs]
    exact (hJ (r⁻¹,z) ⟨in_unit hr₀,mem_closedBall.mpr <| by
      rw [dist_zero_right]; exact (norm3_sup z).trans hu⟩).trans (le_abs_self _)
  have hz' : norm3 (K • z) = K * norm3 z := by rw [norm3_mul,abs_of_pos hK']
  have he := hw R a (K • z) h₁ h₄ (by rw [hz']; exact ht r (h₃.trans hx) z hz)
    (by rw [hz']; exact (mul_le_mul_of_nonneg_left hu hK'.le).trans (le_max_right _ _))
  rw [show stretch a (B*R) (K • z) = stretch a (K*B*R) z by
    unfold stretch; rw [smul_smul]; congr 2; ring] at he
  refine (mul_le_mul hg (he.scalar h hv.1 hA h₁ n) (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
  rw [mul_pow]; ring

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

variable {χ ψ : ℝ → Vel → ℝ} {e : ℝ}

lemma Slow.kill (hw : Slow S m) (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hv : v ∈ Stable S) (ht : Move S l T) (hk : n+m ≤ 3+l) (a : Vel)
    (he : ∀ r, mean T n v a r = (∫ z, rim v z) * rayMoment T n v a) :
    rayMoment T n v a = 0 := by
  obtain ⟨ψ,hψ,hψ',hu⟩ :=
    transfer_shell h hv n a ht (rim_kernel hv.1) (rim_hole hv.1)
  obtain ⟨A,B,C,U,hA,hB,hb⟩ := shell_bound h ho hp hl hv a n hψ hψ'
  let P := (∫ z, rim v z) * rayMoment T n v a
  have hh : |P| ≤ 0 := by
    apply hw.close hA (C := C) (T := U)
    intro R hr
    obtain ⟨h₁,h₂⟩ := hb R hr
    have hr' := zero_lt_one.trans_le h₁
    have hx := le_mul_of_one_le_left hr'.le hB
    have hz := hr'.trans_le hx
    rw [← hu (B*R) (h₁.trans hx)] at h₂
    change (B*R)^3 * |(B*R)^l * mean T n v a (B*R)| ≤ _ at h₂
    rw [he,abs_mul,abs_of_pos (pow_pos hz _),← mul_assoc,← pow_add] at h₂
    apply le_of_mul_le_mul_left _ (pow_pos hr' n)
    rw [← mul_assoc,← pow_add]
    refine (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ h₁ hk).trans (pow_le_pow_left₀ hr'.le hx _)) (abs_nonneg _)).trans
        (h₂.trans_eq (by ring))
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp hh)).resolve_left (rim_total hv.1).ne'

lemma Slow.full_loss (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : IsOpen Ω) (hu : Ω ⊆ Stable S) (hout : Outer S c L)
    (hp' : 0 ≤ c) (hl' : 0 ≤ L) (hw : Slow S m)
    (hf : ZeroOn Ω S 0) (n : ℕ) :
    ∀ l, n+m < l → ∀ T, Move S l T → ZeroOn Ω T n ∧ SpentOn Ω T n := by
  induction n with
  | zero =>
    intro l hl T ht
    clear hl
    refine ⟨?_,fun _ _ _ => by simp⟩
    induction ht with
    | start => exact hf
    | step ht w ih =>
      intro v hv b
      rw [delta_ray (ht.reg h) (ht.stable (hu hv)),ih v hv,ih v hv,sub_zero]
  | succ n ih =>
    intro l hl T ht
    obtain ⟨hz,hp⟩ := ih l (by omega) T ht
    have hu' : Ω ⊆ Stable T := fun _ hv => ht.stable (hu hv)
    have hh : ZeroOn Ω T (n+1) := by
      intro v hv a
      exact hw.kill h hout hp' hl' (hu hv) ht (by omega) a
        (mean_value ho hu' hz hp (ht.reg h) (ht.symmetry hs) (ht.conserved h hc) hv a)
    exact ⟨hh,ZeroOn.spent ho hu' hz hh (ht.reg h) (ht.symmetry hs)⟩

end Gravity.QEI.Forward

/-! A polynomial cutoff of exponentially small error on fixed bands.
The tensor may grow arbitrarily fast in the intervals between
the shells used for moment recovery. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

open Real (exp cosh arcosh)
variable {α q a δ L x y : ℝ} {d j : ℕ}

def beta (j : ℕ) (x : ℝ) := (1-x^2)^j

lemma beta_tail (j : ℕ) (hx : x ≤ y) (hu : y-x ≤ 1) (ha : 0 < α) (ha' : α < 1)
    (ht : ∀ t ∈ Icc x y, α ≤ |t| ∧ |t| ≤ 1) :
    |∫ t in x..y, beta j t| ≤ (1-α^2)^j := by
  have hn : 0 ≤ 1-α^2 := by nlinarith
  have hh : ∀ t ∈ Set.uIoc x y, ‖beta j t‖ ≤ (1-α^2)^j := by
    rw [Set.uIoc_of_le hx]
    intro t hu'
    obtain ⟨hl,hr⟩ := ht t (Ioc_subset_Icc_self hu')
    have he : α^2 ≤ t^2 := (pow_le_pow_left₀ ha.le hl 2).trans_eq (sq_abs t)
    have hg : 0 ≤ 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
    rw [beta, Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hg _)]
    exact pow_le_pow_left₀ hg (by linarith) _
  have hx' := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx)] at hx'
  exact hx'.trans (mul_le_of_le_one_right (pow_nonneg hn _) hu)

lemma beta_lower (j : ℕ) (ha : 0 < α) (ha' : α < 1) :
    α * (1-(α/2)^2)^j ≤ ∫ t in (-1:ℝ)..1, beta j t := by
  have hc : Continuous (beta j) := (continuous_const.sub (continuous_id.pow 2)).pow j
  have hn : 0 ≤ 1-(α/2)^2 := by nlinarith
  have nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] beta j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg (by nlinarith [ht.1,ht.2] : 0 ≤ 1-t^2) _
  have hm := intervalIntegral.integral_mono_interval (show -1 ≤ -(α/2) by linarith)
    (show -(α/2) ≤ α/2 by linarith) (by linarith) nn (hc.intervalIntegrable _ _)
  have ht := intervalIntegral.integral_mono_on (μ := volume) (show -(α/2) ≤ α/2 by linarith)
    (intervalIntegrable_const (c := (1-(α/2)^2)^j)) (hc.intervalIntegrable _ _) (by
      intro t ht
      exact pow_le_pow_left₀ hn (by nlinarith [ht.1,ht.2]) j)
  rw [intervalIntegral.integral_const,smul_eq_mul,show α/2- -(α/2) = α by ring] at ht
  exact ht.trans hm

lemma gate (ha : 0 < α) (ha' : α < 1) :
    ∃ q L : ℝ, 0 < q ∧ q < 1 ∧ 0 < L ∧ ∀ j : ℕ, ∃ P : ℝ[X], P.natDegree ≤ 2*j+1 ∧
      ∀ x ∈ Icc α 1, |P.eval x| ≤ L*q^j ∧ |P.eval (-x)-1| ≤ L*q^j := by
  let U := 1-α^2
  let V := 1-(α/2)^2
  have hu : 0 < U := by unfold U; nlinarith
  have huv : U < V := by unfold U V; nlinarith
  have hv := hu.trans huv
  refine ⟨U/V,α⁻¹,by positivity,(div_lt_one hv).mpr huv,by positivity,?_⟩
  intro j
  let Q : ℝ[X] := (1-X^2)^j
  have hq : Q.natDegree ≤ 2*j := by
    unfold Q
    rw [natDegree_pow]
    have hx : (1-X^2:ℝ[X]).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left j hx).trans_eq (Nat.mul_comm _ _)
  obtain ⟨P,hp,he⟩ := primitive (Q := Q) (d := 2*j+1)
    ((degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast Nat.lt_succ_self (2*j)))
  have ht (x y : ℝ) : P.eval y - P.eval x = ∫ t in x..y, beta j t := by
    symm
    have hc : Continuous (beta j) := (continuous_const.sub (continuous_id.pow 2)).pow j
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => P.eval t) ?_ (hc.intervalIntegrable _ _)
    intro t _
    simpa [he,Q,beta] using P.hasDerivAt t
  let D := P.eval 1 - P.eval (-1)
  have hd : α * V^j ≤ D := by rw [show D = _ from ht (-1) 1]; exact beta_lower _ ha ha'
  have hd' : 0 < D := (show 0 < α*V^j by positivity).trans_le hd
  refine ⟨C D⁻¹ * (C (P.eval 1) - P), (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le (by simp) hp)), ?_⟩
  intro x hx
  have bound (z : ℝ) (hz : |z| ≤ U^j) : |D⁻¹*z| ≤ α⁻¹ * (U/V)^j := by
    rw [abs_mul,abs_inv,abs_of_pos hd',inv_mul_le_iff₀ hd']
    refine hz.trans ((show U^j = (α*V^j) * (α⁻¹*(U/V)^j) from by
      rw [div_pow]; field_simp).le.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
  simp only [eval_mul,eval_C,eval_sub]
  constructor
  · apply bound
    rw [ht]
    apply beta_tail j hx.2 (by linarith [hx.1]) ha ha'
    intro t ht'
    rw [abs_of_pos (ha.trans_le (hx.1.trans ht'.1))]
    exact ⟨hx.1.trans ht'.1,ht'.2⟩
  · rw [show D⁻¹*(P.eval 1 - P.eval (-x)) - 1 = D⁻¹ * -(P.eval (-x) - P.eval (-1)) by
      rw [show -(P.eval (-x) - P.eval (-1)) = P.eval 1 - P.eval (-x) - D by unfold D; ring,
        mul_sub D⁻¹ _ D,inv_mul_cancel₀ hd'.ne']]
    apply bound
    rw [abs_neg,ht]
    apply beta_tail j (by linarith [hx.2]) (by linarith [hx.1]) ha ha'
    intro t ht'
    rw [abs_of_neg (by linarith [ht'.2,hx.1] : t < 0)]
    constructor <;> linarith [ht'.1,ht'.2,hx.1]

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

open Real (exp cosh arcosh)
variable {α q a δ L x y : ℝ} {d j : ℕ}

lemma ratio_room (hq' : q < 1) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ δ < 1 ∧ q * exp (2*a) < 1 ∧
      (1+3*δ)/(1-δ) ≤ cosh a := by
  have hh : Continuous (fun x : ℝ => q * exp (2*x)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hz : ∀ᶠ a : ℝ in 𝓝 (0:ℝ), q * exp (2*a) < 1 :=
    hh.continuousAt.eventually (gt_mem_nhds (by simpa using hq' :
      q * exp (2*(0:ℝ)) < 1))
  have ht : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,hp,ha'⟩ := (ht.and (hz.filter_mono nhdsWithin_le_nhds)).exists
  have hw : 1 < cosh a := Real.one_lt_cosh.mpr hp.ne'
  let δ := (cosh a - 1)/(3 + cosh a)
  have hc : 0 < 3 + cosh a := by linarith
  have hd : 0 < δ := div_pos (by linarith) hc
  have hd' : δ < 1 := (div_lt_one hc).mpr (by linarith)
  refine ⟨a,δ,hp,hd,hd',ha',?_⟩
  rw [div_le_iff₀ (by linarith : 0 < 1-δ)]
  linarith [show δ * (3+cosh a) = cosh a - 1 from div_mul_cancel₀ _ hc.ne']

lemma point_extension (hd : P.natDegree ≤ d) (hm : 0 < M) (ha : 0 < a)
    (hx : 1 ≤ x) (hx' : x ≤ cosh a)
    (hb : ∀ t ∈ Icc (-1:ℝ) 1, |P.eval t| ≤ M) :
    |P.eval x| ≤ M * exp (d*a) := by
  have hu : (Chebyshev.T ℝ d).eval x ≤ exp (d*a) := by
    have hc : |arcosh x| ≤ |a| := Real.cosh_le_cosh.mp (by
      rwa [Real.cosh_arcosh hx])
    rw [abs_of_nonneg (Real.arcosh_nonneg hx),abs_of_pos ha] at hc
    have hz : (d:ℝ) * arcosh x ≤ d*a := mul_le_mul_of_nonneg_left hc (by positivity)
    have h₀ : 0 ≤ (d:ℝ) * arcosh x := mul_nonneg (by positivity) (Real.arcosh_nonneg hx)
    conv_lhs => arg 1; rw [← Real.cosh_arcosh hx]
    rw [Chebyshev.T_real_cosh,Real.cosh_eq]
    push_cast
    linarith [Real.exp_le_exp.mpr hz,Real.exp_le_exp.mpr
      (show -((d:ℝ) * arcosh x) ≤ d*a by linarith)]
  have he (Q : ℝ[X]) (hq : Q.natDegree ≤ d) (h : ∀ t ∈ Icc (-1:ℝ) 1, |Q.eval t| ≤ M) :
      Q.eval x ≤ M * exp (d*a) := by
    have ht := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := 0) (n := d) (P := C M⁻¹ * Q) hx
      (degree_le_of_natDegree_le (natDegree_C_mul_le _ _ |>.trans hq)) (by
        intro t ht
        rw [eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hm,inv_mul_le_iff₀ hm,mul_one]
        exact h t ht)
    simp only [Function.iterate_zero_apply,eval_mul,eval_C] at ht
    exact (inv_mul_le_iff₀ hm).mp <| ht.trans hu
  have hn := he (-P) (by simpa using hd) (fun t ht => by simpa using hb _ ht)
  rw [eval_neg] at hn
  exact abs_le.mpr ⟨neg_le.mp hn,he _ hd hb⟩

lemma extension (hd : P.natDegree ≤ d) (hm : 0 < M) (ha : 0 < a)
    (hδ : 0 < δ) (hδ' : δ < 1) (hw : (1+3*δ)/(1-δ) ≤ cosh a)
    (hx : -δ ≤ x) (hx' : x < 0)
    (hb : ∀ t ∈ Icc δ 1, |P.eval t| ≤ M) :
    |P.eval x| ≤ M * exp (d*a) := by
  let L : ℝ[X] := C ((1+δ)/2) - C ((1-δ)/2) * X
  have hl (t : ℝ) : L.eval t = (1+δ)/2 - (1-δ)/2*t := by simp [L]
  have hl' : (P.comp L).natDegree ≤ d := by
    apply natDegree_comp_le.trans
    have hn : L.natDegree ≤ 1 := (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left _ hn).trans (by simpa using hd)
  let y := (1+δ-2*x)/(1-δ)
  have hp := sub_pos.mpr hδ'
  have hy : 1 ≤ y := (one_le_div hp).mpr (by linarith)
  have hy' : y ≤ cosh a :=
    (div_le_div_of_nonneg_right (by linarith) hp.le).trans hw
  have hh := point_extension hl' hm ha hy hy' (by
    intro t ht
    rw [eval_comp,hl]
    apply hb
    constructor <;> nlinarith [ht.1,ht.2])
  have he : L.eval y = x := by rw [hl]; unfold y; field_simp; ring
  rwa [eval_comp,he] at hh

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

open Real (exp cosh arcosh)
variable {α q a δ L x y : ℝ} {d j : ℕ}

theorem two_intervals (hq : 0 < q) (hq' : q < 1)
    {E : ℝ → ℝ} (hb : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Icc δ 1, E r ≤ M)
    (ht : ∀ j : ℕ, ∃ Q : ℝ[X], Q.natDegree ≤ m+(2*j+1) ∧
      (∀ r ∈ Ioc (0:ℝ) 1, |Q.eval r| ≤ E r * q^j) ∧
      (∀ r ∈ Ico (-1:ℝ) 0, |Q.eval r - P.eval r| ≤ E r * q^j)) :
    P = 0 := by
  obtain ⟨a,δ,ha,hδ,hδ',hr,hw⟩ := ratio_room hq'
  obtain ⟨M,hm,hM⟩ := hb δ hδ hδ'
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ q * exp (2*a) by positivity) hr
  apply P.eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (show -δ < 0 by linarith)).mono ?_
  intro r h
  have hx : r ∈ Ico (-1:ℝ) 0 := ⟨by linarith [h.1],h.2⟩
  have hh : |P.eval r| ≤ 0 := by
    have hl := (hu.const_mul (E r)).add (hv.const_mul (M * exp (((m:ℝ)+1)*a)))
    simp only [mul_zero,add_zero] at hl
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
    filter_upwards with j
    obtain ⟨Q,hQ,hQ₁,hQ₂⟩ := ht j
    have he := extension hQ (mul_pos hm (pow_pos hq j)) ha hδ hδ' hw h.1.le h.2
      (fun t hy => (hQ₁ t ⟨hδ.trans_le hy.1,hy.2⟩).trans
        (mul_le_mul_of_nonneg_right (hM t hy) (by positivity)))
    have hh : M*q^j*exp (((m+(2*j+1):ℕ):ℝ)*a) =
        M * exp (((m:ℝ)+1)*a) * (q * exp (2*a))^j := by
      push_cast
      rw [mul_pow,← Real.exp_natCast_mul,show ((m:ℝ)+(2*j+1))*a =
        (m+1)*a+j*(2*a) by ring,Real.exp_add]
      ring
    rw [hh] at he
    have ha' := abs_sub (Q.eval r - P.eval r) (Q.eval r)
    rw [sub_right_comm,sub_self,zero_sub,abs_neg] at ha'
    exact ha'.trans (add_le_add (hQ₂ _ hx) he)
  exact (abs_nonpos_iff.mp hh).trans eval_zero.symm

end Gravity.QEI.Forward

/-! Compact rays at positive times for both signs of a large linear
intercept. Polynomiality of all intercept moments forces their
constant terms to vanish. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

/-- A tested pencil of lines. On both tails the active times are
future pointing and comparable with the absolute intercept. -/
structure Screen (f : ℝ → ℝ → ℝ) (B : ℝ) (m : ℕ) : Prop where
  width : 1 < B
  cont : Continuous f.uncurry
  compact : ∀ s, HasCompactSupport (f s)
  time : ∀ s, 1 ≤ |s| → ∀ t, f s t ≠ 0 → |s| ≤ t ∧ t ≤ B * |s|
  poly : ∀ n : ℕ, ∃ P : ℝ[X], P.natDegree ≤ n + m ∧
    ∀ s : ℝ, P.eval s = ∫ t, t^n * f s t

lemma Screen.slice (h : Screen f B m) (s : ℝ) : Continuous (f s) :=
  h.cont.comp (continuous_const.prodMk continuous_id)

lemma Screen.integrable (h : Screen f B m) (n : ℕ) (Q : ℝ[X]) (r : ℝ) :
    Integrable (fun t => t^n * Q.eval (r*t/B) * f r⁻¹ t) := by
  apply Continuous.integrable_of_hasCompactSupport _ (h.compact r⁻¹).mul_left
  exact ((continuous_id.pow n).mul (Q.continuous.comp
    ((continuous_const.mul continuous_id).div_const B))).mul (h.slice _)

lemma Screen.polynomial (h : Screen f B m) (n : ℕ) (hq : Q.natDegree ≤ k) :
    ∃ P : ℝ[X], P.natDegree ≤ n + m + k ∧ ∀ r : ℝ, r ≠ 0 →
      P.eval r = compress f B m n Q r := by
  refine induction_with_natDegree_le (fun Q => ∃ P : ℝ[X], P.natDegree ≤ n+m+k ∧
    ∀ r : ℝ, r ≠ 0 → P.eval r = compress f B m n Q r) k ?_ ?_ ?_ Q hq
  · exact ⟨0, by simp, fun r _ => by simp [compress]⟩
  · intro j c _ hj
    obtain ⟨R,hr,he⟩ := h.poly (n+j)
    refine ⟨C (c/B^j) * R.reflect (n+j+m), (natDegree_C_mul_le _ _).trans
      (natDegree_reflect_le.trans (max_le (by omega) (by omega))), ?_⟩
    intro r hr'
    rw [eval_mul, eval_C, swap hr' hr, he, compress]
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    have hi (t : ℝ) : t^n * (c * (r*t/B)^j) * f r⁻¹ t =
        (c/B^j * r^j) * (t^(n+j) * f r⁻¹ t) := by
      rw [div_pow,mul_pow,pow_add]; ring
    simp_rw [hi]
    rw [integral_const_mul,pow_add,pow_add,pow_add]; ring
  · intro Q R _ _ hq hr
    obtain ⟨P,hp,hp'⟩ := hq
    obtain ⟨T,ht,ht'⟩ := hr
    refine ⟨P+T,(natDegree_add_le _ _).trans (max_le hp ht),?_⟩
    intro r hne
    rw [eval_add,hp' r hne,ht' r hne,compress,compress,compress]
    simp only [eval_add,mul_add,add_mul]
    rw [integral_add (h.integrable n Q r) (h.integrable n R r),mul_add]

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

lemma Screen.band (h : Screen f B m) (hr : r ≠ 0) (hr' : |r| ≤ 1)
    (ht : f r⁻¹ t ≠ 0) : B⁻¹ ≤ |r| * t/B ∧ |r| * t/B ≤ 1 := by
  obtain ⟨hl,hu⟩ := h.time _ (above_scale hr hr') _ ht
  have hp := abs_pos.mpr hr
  have he : |r| * |r⁻¹| = 1 := by rw [abs_inv,mul_inv_cancel₀ hp.ne']
  have hb : 0 < B := zero_lt_one.trans h.width
  rw [le_div_iff₀ hb, inv_mul_cancel₀ hb.ne',div_le_iff₀ hb,one_mul]
  constructor
  · exact he.symm.le.trans (mul_le_mul_of_nonneg_left hl hp.le)
  · exact (mul_le_mul_of_nonneg_left hu hp.le).trans (by rw [mul_left_comm,he,mul_one])

lemma Screen.cost (h : Screen f B m) (n : ℕ) {E : ℝ} (he : 0 ≤ E)
    (hr : r ≠ 0) (hr' : |r| ≤ 1)
    (hq : ∀ t, f r⁻¹ t ≠ 0 → |Q.eval (r*t/B)| ≤ E) :
    |compress f B m n Q r| ≤ B^n * (∫ t, |f r⁻¹ t|) * E := by
  have hs := above_scale hr hr'
  have hb : 0 < B := zero_lt_one.trans h.width
  have hi := ((h.slice r⁻¹).integrable_of_hasCompactSupport (μ := volume)
    (h.compact r⁻¹)).abs
  let A := (B * |r⁻¹|)^n * E
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : ‖∫ t, t^n * Q.eval (r*t/B) * f r⁻¹ t‖ ≤ ∫ t, A * |f r⁻¹ t| := by
    refine norm_integral_le_of_norm_le (hi.const_mul A) ?_
    filter_upwards with t
    by_cases hz : f r⁻¹ t = 0
    · simp [hz]
    obtain ⟨hl,hu⟩ := h.time _ hs _ hz
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg
      ((abs_nonneg _).trans hl)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ ((abs_nonneg _).trans hl) hu _) (hq _ hz)
        (abs_nonneg _) (by positivity)) (abs_nonneg _)
  rw [Real.norm_eq_abs,integral_const_mul] at ht
  rw [compress,abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  have hi' : 0 ≤ ∫ t, |f r⁻¹ t| := integral_nonneg fun _ => abs_nonneg _
  calc
    _ ≤ |r|^n * (A * ∫ t, |f r⁻¹ t|) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
        (by positivity) (pow_le_one₀ (abs_nonneg _) hr')) (by positivity)
    _ = (|r|^n * |r⁻¹|^n) * (B^n * (∫ t, |f r⁻¹ t|) * E) := by
      unfold A; rw [mul_pow]; ring
    _ = _ := by rw [← mul_pow,abs_inv,mul_inv_cancel₀ (abs_pos.mpr hr).ne',one_pow,one_mul]

lemma Screen.minus (h : Screen f B m) (hr : r ≠ 0) (hp : P.natDegree ≤ n + m)
    (he : ∀ s : ℝ, P.eval s = ∫ t, t^n * f s t) (Q : ℝ[X]) :
    compress f B m n (Q-1) r =
      compress f B m n Q r - (P.reflect (n+m)).eval r := by
  rw [compress,compress,swap hr hp,he,← mul_sub]
  have hi : Integrable (fun t => t^n * f r⁻¹ t) :=
    ((continuous_id.pow n).mul (h.slice _)).integrable_of_hasCompactSupport
      (h.compact _).mul_left
  rw [← integral_sub (h.integrable n Q r) hi]
  simp only [eval_sub,eval_one,mul_sub,mul_one,sub_mul]

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Polynomial
open scoped Topology
variable {f : ℝ → ℝ → ℝ} {M B r s t : ℝ} {n m k : ℕ} {P Q : ℝ[X]}

open Real (exp cosh arcosh)
variable {α q a δ L x y : ℝ} {d j : ℕ}

lemma Screen.local_cost (h : Screen f B m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc δ 1, (∫ t, |f r⁻¹ t|) ≤ C := by
  let Z := Icc (0:ℝ) (B*δ⁻¹)
  have hc : IsCompact Z := isCompact_Icc
  obtain ⟨J,hJ⟩ := ((isCompact_Icc (a := (1:ℝ)) (b := δ⁻¹)).prod hc).exists_bound_of_continuousOn
    h.cont.continuousOn
  refine ⟨1 + |J| * volume.real Z,by positivity,?_⟩
  intro r hr
  have hr' := hδ.trans_le hr.1
  have hs : r⁻¹ ∈ Icc (1:ℝ) δ⁻¹ :=
    ⟨one_le_inv₀ hr' |>.mpr hr.2,by simpa using one_div_le_one_div_of_le hδ hr.1⟩
  have hk : (∫ t, |f r⁻¹ t|) = ∫ t in Z, |f r⁻¹ t| := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [abs_eq_zero]
    by_contra hn
    obtain ⟨hu,hv⟩ := h.time _ (hs.1.trans (le_abs_self _)) t hn
    rw [abs_of_pos (inv_pos.mpr hr')] at hv
    exact ht ⟨(abs_nonneg _).trans hu,hv.trans (mul_le_mul_of_nonneg_left hs.2
      (zero_le_one.trans h.width.le))⟩
  have hu (t : ℝ) (ht : t ∈ Z) : ‖|f r⁻¹ t|‖ ≤ |J| := by
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (hJ (r⁻¹,t) ⟨hs,ht⟩).trans (le_abs_self _)
  rw [hk]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hc.measure_lt_top hu

theorem Screen.unseen (h : Screen f B m) (n : ℕ) : (∫ t, t^n * f 0 t) = 0 := by
  obtain ⟨P,hp,he⟩ := h.poly n
  have hb : 0 < B := zero_lt_one.trans h.width
  have hu : 0 < B⁻¹ := by positivity
  have hu' : B⁻¹ < 1 := (inv_lt_one₀ hb).mpr h.width
  obtain ⟨q,L,hq,hq',hl,hp'⟩ := gate hu hu'
  let E := fun r : ℝ => B^n * (∫ t, |f r⁻¹ t|) * L
  have hh : P.reflect (n+m) = 0 := by
    apply two_intervals (m := n+m) (E := E) hq hq'
    · intro δ hδ _
      obtain ⟨J,hJ,hj⟩ := h.local_cost hδ
      exact ⟨B^n * J * L, by positivity, fun r hr => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hj _ hr) (by positivity)) hl.le⟩
    intro j
    obtain ⟨G,hG,hg⟩ := hp' j
    obtain ⟨Q,hQ,hQ'⟩ := h.polynomial n hG
    refine ⟨Q,hQ,?_,?_⟩
    · intro r hr
      have hr' : |r| ≤ 1 := by rw [abs_of_pos hr.1]; exact hr.2
      rw [hQ' r hr.1.ne',show E r * q^j = _ from mul_assoc _ L (q^j)]
      apply h.cost _ (by positivity) hr.1.ne' hr'
      intro t ht
      have hy := h.band hr.1.ne' hr' ht
      rw [abs_of_pos hr.1] at hy
      exact (hg _ hy).1
    · intro r hr
      have hr' : |r| ≤ 1 := by rw [abs_of_neg hr.2]; linarith [hr.1]
      rw [hQ' r hr.2.ne, ← h.minus hr.2.ne hp he,show E r * q^j = _ from mul_assoc _ L (q^j)]
      apply h.cost _ (by positivity) hr.2.ne hr'
      intro t ht
      have hy := h.band hr.2.ne hr' ht
      rw [eval_sub,eval_one,show r*t/B = -(|r| * t/B) by rw [abs_of_neg hr.2]; ring]
      exact (hg _ hy).2
  have hz := congrArg (fun Q : ℝ[X] => Q.coeff (n+m)) hh
  simp only [coeff_reflect,revAt_le le_rfl,tsub_self,coeff_zero_eq_eval_zero,he,coeff_zero] at hz
  exact hz

end Gravity.QEI.Forward
