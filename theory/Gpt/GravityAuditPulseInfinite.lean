import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Gpt.GravityAuditPulseLadder

/-!
The recovery direction is a compact-support moment problem on one line.
For an unbounded set of orders, the comparison at order j needs only
j+1 distinct choices of affine origin per line. The choices may depend
on the line and on j. The opposite direction uses the entire timelike
family and the same mixed null data.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Higher
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open Gravity.QEI.Flux.Virial
open Twins

variable {S T : Field} {U : Event} {A B C D : ℝ → ℝ} {J : Set ℕ}
variable {f : ℝ → ℝ}

private lemma polynomial_zero (hf : Continuous f) (hs : HasCompactSupport f)
    (hz : ∀ j : ℕ, (∫ t, t^j * f t) = 0) (p : Polynomial ℝ) :
    (∫ t, p.eval t * f t) = 0 := by
  have hi (q : Polynomial ℝ) : Integrable (fun t => q.eval t * f t) :=
    (q.continuous.mul hf).integrable_of_hasCompactSupport hs.mul_left
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,add_mul]
    rw [integral_add (hi p) (hi q),hp,hq,add_zero]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,mul_assoc]
    rw [integral_const_mul,hz,mul_zero]

/-- Determinacy of the compactly supported signed density, with no derivative estimate. -/
theorem compact_moments (hf : Continuous f) (hs : HasCompactSupport f)
    (hz : ∀ j : ℕ, (∫ t, t^j * f t) = 0) : f = 0 := by
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.subset_closedBall (0:ℝ)
  have he {t : ℝ} (ht : f t ≠ 0) : t ∈ Icc (-R) R := by
    have hh := hR (show t ∈ tsupport f from subset_closure (show t ∈ Function.support f from ht))
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le,mem_Icc] using hh
  have hi : Integrable (fun t => f t * f t) :=
    (hf.mul hf).integrable_of_hasCompactSupport hs.mul_left
  have hn : 0 ≤ (fun t => f t * f t) := fun _ => mul_self_nonneg _
  have hx : (∫ t, f t*f t) = 0 := by
    by_contra hh
    let E := ∫ t, f t * f t
    let M := ∫ t, |f t|
    have hp : 0 < E := lt_of_le_of_ne (integral_nonneg hn) (Ne.symm hh)
    have hm : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
    let e := E/(M+1)
    have het : 0 < e := div_pos hp (by positivity)
    have het' : e*(M+1) = E := div_mul_cancel₀ _ (by positivity)
    obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn e het
    have hb (t : ℝ) : ‖p.eval t*f t - f t*f t‖ ≤ e*|f t| := by
      rw [Real.norm_eq_abs,← sub_mul,abs_mul]
      by_cases h : f t = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_right (hp' t (he h)).le (abs_nonneg _)
    have ha := norm_integral_le_of_norm_le (μ:=volume) (f:=fun t => p.eval t*f t-f t*f t)
      (((hf.integrable_of_hasCompactSupport hs).abs).const_mul e)
      (Eventually.of_forall hb)
    have hpint : Integrable (fun t => p.eval t * f t) :=
      (p.continuous.mul hf).integrable_of_hasCompactSupport hs.mul_left
    rw [integral_sub hpint hi,polynomial_zero hf hs hz p,zero_sub,norm_neg,
      Real.norm_eq_abs,abs_of_pos hp,integral_const_mul] at ha
    change E ≤ e*M at ha
    nlinarith
  have h := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hn hi).mp hx)
    (hf.mul hf) continuous_const
  funext t
  exact mul_self_eq_zero.mp (congrFun h t)

/-- With affine coordinate t replaced by t+s the resulting j-th moment
is the evaluation at s of a polynomial in the shift. -/
def translated (j : ℕ) (f : ℝ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (j+1), Polynomial.monomial i
    ((j.choose i:ℝ)*(∫ t, t^(j-i)*f t))

theorem translated_eval (j : ℕ) (hf : Continuous f) (hs : HasCompactSupport f) (s : ℝ) :
    (translated j f).eval s = ∫ t, (s+t)^j * f t := by
  let G (i : ℕ) (t : ℝ) := s^i * t^(j-i) * (j.choose i:ℝ) * f t
  have hi (i : ℕ) : Integrable (G i) := by
    have he : G i = (fun t => (s^i * (j.choose i:ℝ)) * (t^(j-i)*f t)) := by
      funext t
      unfold G
      ring
    rw [he]
    exact (int_mul _ hf hs).const_mul _
  simp only [translated,Polynomial.eval_finsetSum,Polynomial.eval_monomial,add_pow,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (t : ℝ) : s^i * t^(j-i) * (j.choose i:ℝ) * f t =
      (s^i * (j.choose i:ℝ)) * (t^(j-i)*f t) := by ring
  change _ = ∫ t, G i t
  unfold G
  simp_rw [he]
  rw [integral_const_mul]
  ring

theorem translated_degree (j : ℕ) (f : ℝ → ℝ) :
    (translated j f).natDegree ≤ j := by
  unfold translated
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem translated_zero {j : ℕ} (hf : Continuous f) (hs : HasCompactSupport f)
    (Z : Finset ℝ) (hc : j < Z.card) (hz : ∀ s ∈ Z, (∫ t, (s+t)^j * f t) = 0) :
    translated j f = 0 := by
  by_contra h
  have hh : Z.val ⊆ (translated j f).roots := by
    intro s he
    exact (Polynomial.mem_roots h).mpr ((translated_eval j hf hs s).trans (hz s he))
  exact (not_le_of_gt hc)
    ((Polynomial.card_le_degree_of_subset_roots hh).trans (translated_degree j f))

theorem translated_lower {j k : ℕ} (hk : k ≤ j) (hz : translated j f = 0) :
    (∫ t, t^k * f t) = 0 := by
  have he := congrArg (fun p : Polynomial ℝ => p.coeff (j-k)) hz
  simp only [translated,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial_apply,
    Polynomial.coeff_zero] at he
  rw [Finset.sum_eq_single_of_mem (j-k) (Finset.mem_range.mpr (by omega))
    (fun i _ h => ite_eq_right (Ne.symm h)),ite_eq_left rfl,Nat.sub_sub_self hk] at he
  have hp : 0 < (j.choose (j-k):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le j k)
  exact (mul_eq_zero.mp he).resolve_left hp.ne'

theorem sparse_recovery (hf : Continuous f) (hs : HasCompactSupport f)
    (hJ : ¬ BddAbove J) (hz : ∀ j ∈ J, ∃ Z : Finset ℝ, j < Z.card ∧
      ∀ s ∈ Z, (∫ t, (s+t)^j * f t) = 0) : f = 0 := by
  apply compact_moments hf hs
  intro k
  obtain ⟨j,hj,hk⟩ := not_bddAbove_iff.mp hJ k
  obtain ⟨Z,hc,he⟩ := hz j hj
  exact translated_lower hk.le (translated_zero hf hs Z hc he)

/-- Along one fixed strictly timelike direction, every individual component
is continuous and has compact support on each affine line. -/
def LineData (U : Event) (S : Field) :=
  ∀ p x y, Continuous (fun t => S (ray p U t) x y) ∧
    HasCompactSupport (fun t => S (ray p U t) x y)

theorem data_of_shell (h : ScalarShell S) (ht : ‖U.2‖ < |U.1|) : LineData U S :=
  fun p x y => ⟨((h.regular.smooth x y).continuous.comp
    (show Continuous (ray p U) by unfold ray; fun_prop)),
    time_compact (F:=fun o => S o x y) p ht fun o ho => h.shell_support o ho x y⟩

private def diff (S T : Field) (p U x y : Event) : ℝ → ℝ :=
  fun t => S (ray p U t) x y - T (ray p U t) x y

private lemma diff_moment (hs : LineData U S) (ht : LineData U T)
    (j : ℕ) (p x y : Event) :
    (∫ t, t^j * diff S T p U x y t) =
      Twins.measured j S p U x y - Twins.measured j T p U x y := by
  simp only [Twins.measured,moment,diff,mul_sub]
  rw [integral_sub (int_mul j (hs p x y).1 (hs p x y).2)
    (int_mul j (ht p x y).1 (ht p x y).2)]

private lemma shift_moment (hs : LineData U S) (ht : LineData U T)
    (j : ℕ) (p x y : Event) (s : ℝ) :
    (∫ t, (s+t)^j * diff S T p U x y t) =
      Twins.measured j S (p-s • U) U x y - Twins.measured j T (p-s • U) U x y := by
  rw [← diff_moment hs ht,← integral_add_left_eq_self (fun t => t^j*diff S T (p-s • U) U x y t) s]
  have he (t : ℝ) : ray (p-s • U) U (s+t) = ray p U t := by
    rw [ray,ray,add_smul,← add_assoc,sub_add_cancel]
  simp only [diff,he]

/-- With every order measured one common origin on each parallel line suffices. -/
theorem anchored (hs : LineData U S) (ht : LineData U T)
    (he : ∀ p : Event, ∃ s : ℝ, ∀ x y, ∀ j : ℕ,
      Twins.measured j S (p-s • U) U x y = Twins.measured j T (p-s • U) U x y) :
    S = T := by
  funext p
  obtain ⟨s,hp⟩ := he p
  let q := p-s • U
  have hh : ray q U s = p := sub_add_cancel _ _
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hf := (hs q x y).1.sub (ht q x y).1
  have hc := (hs q x y).2.sub (ht q x y).2
  have hz : diff S T q U x y = 0 := by
    refine compact_moments (f:=diff S T q U x y) hf hc fun j => ?_
    rw [diff_moment hs ht,show Twins.measured j S q U x y =
      Twins.measured j T q U x y from hp x y j,sub_self]
  have h := congrFun hz s
  simpa only [diff,hh,Pi.zero_apply,sub_eq_zero] using h

/-- Order j can be measured at any j+1 distinct shifts of the affine origin.
The shifts need not agree across lines, components or orders. -/
def Sampled (J : Set ℕ) (U : Event) (S T : Field) :=
  ∀ p x y, ∀ j ∈ J, ∃ Z : Finset ℝ, j < Z.card ∧ ∀ s ∈ Z,
    Twins.measured j S (p-s • U) U x y = Twins.measured j T (p-s • U) U x y

theorem recover (hs : LineData U S) (ht : LineData U T)
    (hJ : ¬ BddAbove J) (he : Sampled J U S T) : S = T := by
  funext p
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hf := (hs p x y).1.sub (ht p x y).1
  have hc := (hs p x y).2.sub (ht p x y).2
  have hz : diff S T p U x y = 0 := by
    refine sparse_recovery (f:=diff S T p U x y) hf hc hJ fun j hj => ?_
    obtain ⟨Z,hc',h⟩ := he p x y j hj
    refine ⟨Z,hc',fun s h₀ => ?_⟩
    rw [shift_moment hs ht,h s h₀,sub_self]
  have h := congrFun hz 0
  simpa only [diff,ray,zero_smul,add_zero,Pi.zero_apply,sub_eq_zero] using h

/-- The order set is fixed before the fields are chosen. -/
def AllMatching (J : Set ℕ) (S T : Field) :=
  ∀ p U : Event, ‖U.2‖ < |U.1| → ∀ x y, ∀ j ∈ J,
    Twins.measured j S p U x y = Twins.measured j T p U x y

theorem AllMatching.sampled (h : AllMatching J S T) (ht : ‖U.2‖ < |U.1|) :
    Sampled J U S T := by
  intro p x y j hj
  refine ⟨(Finset.range (j+1)).image (fun i : ℕ => (i:ℝ)),?_,
    fun _ _ => h _ U ht x y j hj⟩
  rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  exact Nat.lt_succ_self j

theorem FirstAt.matches {n : ℕ} (h : FirstAt S T n) (hj : ∀ j ∈ J, j ≤ n) :
    AllMatching J S T :=
  fun p U ht x y j he => h.agree p U ht x y j (by have := hj j he; omega)

theorem AllMatching.bounded (h : AllMatching J S T) (hs : ScalarShell S) (ht : ScalarShell T)
    (hne : S ≠ T) : BddAbove J := by
  by_contra hJ
  have hc : ‖clock.2‖ < |clock.1| := by simp [clock]
  exact hne (recover (data_of_shell hs hc) (data_of_shell ht hc) hJ (h.sampled hc))

/-- Fixed strictly timelike direction versus all strictly timelike lines.
Bounded order sets fail even after imposing the null mixed flux tests,
sharp growth budgets, and strict positivity on both models. -/
theorem order_iff (ht : ‖U.2‖ < |U.1|) :
    (¬ BddAbove J ↔
      ∀ S T, ScalarShell S → ScalarShell T → Sampled J U S T → S = T) ∧
    (¬ BddAbove J ↔
      ∀ S T, ScalarShell S → ScalarShell T → AllMatching J S T → S = T) ∧
    (∀ ε > (0:ℝ), BddAbove J ↔ ∃ S T, PositivePair S T ε ∧
      Fits S T (fun _ => 1) (fun u => u^2) (fun u => u) (fun u => u^3) ∧ AllMatching J S T) := by
  have pos (ε : ℝ) (he : 0 < ε) (hb : BddAbove J) : ∃ S T, PositivePair S T ε ∧
      Fits S T (fun _ => 1) (fun u => u^2) (fun u => u) (fun u => u^3) ∧ AllMatching J S T := by
    obtain ⟨n,hn⟩ := hb
    obtain ⟨_,_,hf,hs⟩ := sharp_ladder n
    obtain ⟨c,_,hp,hi⟩ := hf.positive ε he
    exact ⟨_,_,hp,hi,(hs.add hf.base.1 hf.base.2.2.1.shell c).matches (fun _ hx => hn hx)⟩
  have obstruction (hall : ∀ S T, ScalarShell S → ScalarShell T → AllMatching J S T → S = T) :
      ¬ BddAbove J := by
    intro hb
    obtain ⟨_,_,hp,_,hh⟩ := pos 1 one_pos hb
    exact hp.separation.1 (hall _ _ hp.lower.scalar hp.higher.1.scalar hh)
  refine ⟨⟨fun hJ _ _ hs hh => recover (data_of_shell hs ht) (data_of_shell hh ht) hJ,
    fun h => obstruction fun _ _ hs hh hv => h _ _ hs hh (hv.sampled ht)⟩,
    ⟨fun hJ _ _ hs hh he =>
      recover (data_of_shell hs ht) (data_of_shell hh ht) hJ (he.sampled ht),obstruction⟩,?_⟩
  intro ε he
  refine ⟨pos ε he,?_⟩
  rintro ⟨_,_,hp,_,hh⟩
  exact hh.bounded hp.lower.scalar hp.higher.1.scalar hp.separation.1

theorem budget_order_iff (J : Set ℕ) (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0))
    (hc : MonotoneOn C (Ici 0)) (hd : MonotoneOn D (Ici 0)) :
    ((∃ S T, Family S T A B C D ∧ AllMatching J S T) ↔
      BddAbove J ∧ AreaCosts A B ∧ CoversCosts C D) ∧
    (∀ ε > (0:ℝ), (∃ S T, PositivePair S T ε ∧ Fits S T A B C D ∧ AllMatching J S T) ↔
      BddAbove J ∧ AreaCosts A B ∧ CoversCosts C D) := by
  have h := inverse_iff ha hb hc hd
  constructor
  · constructor
    · rintro ⟨S,T,hf,hs⟩
      have he : S ≠ T := by
        intro he
        exact unbounded hf.base.2.2.1.observed (he ▸ hf.base.2.1)
      exact ⟨hs.bounded hf.base.1.scalar hf.base.2.2.1.shell.scalar he,h.1.mp ⟨S,T,hf⟩⟩
    rintro ⟨⟨n,hn⟩,hz⟩
    obtain ⟨_,_,hf,hs⟩ := (ladder_iff n ha hb hc hd).1.mpr hz
    exact ⟨_,_,hf,hs.matches (fun _ hx => hn hx)⟩
  intro ε he
  constructor
  · rintro ⟨_,_,hp,hf,hm⟩
    exact ⟨hm.bounded hp.lower.scalar hp.higher.1.scalar hp.separation.1,
      (h.2.2 ε he).mp ⟨_,_,hp,hf⟩⟩
  rintro ⟨⟨n,hn⟩,hz⟩
  obtain ⟨_,_,hp,hf,hs⟩ := ((ladder_iff n ha hb hc hd).2 ε he).mpr hz
  exact ⟨_,_,hp,hf,hs.matches (fun _ hx => hn hx)⟩

#print axioms compact_moments
#print axioms translated_eval
#print axioms translated_degree
#print axioms translated_zero
#print axioms translated_lower
#print axioms sparse_recovery
#print axioms data_of_shell
#print axioms anchored
#print axioms recover
#print axioms AllMatching.sampled
#print axioms AllMatching.bounded
#print axioms order_iff
#print axioms budget_order_iff

end Gravity.Flash.Pulse.Higher
