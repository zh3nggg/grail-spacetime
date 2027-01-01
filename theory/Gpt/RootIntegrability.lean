import Gpt.RootDefect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
The sampling obstruction requires concentration of negative curvature.
A uniform local bound on any superlinear cost of its negative part
excludes this. No assumption on the positive part is used.
-/

noncomputable section
namespace Gravity
open MeasureTheory Set Filter

def UnitBudget (F : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → b-a ≤ 1 → (∫ t in a..b, F t) ≤ C

def Penalty (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → x ≤ K + ε * f x

def negative (R : ℝ → ℝ) (t : ℝ) : ℝ := max (-R t) 0

variable {m C p : ℝ} {θ Q R f : ℝ → ℝ} {Γ : ℝ → ℝ → Prop}

theorem penalty_power (hp : 1 < p) : Penalty (fun x => x ^ p) := by
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_ge_atTop (1/ε)))
  refine ⟨max 0 K,le_max_left _ _,fun x hx => ?_⟩
  rcases le_or_gt x (max 0 K) with h|h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg hε.le (Real.rpow_nonneg hx _)))
  have hx' := lt_of_le_of_lt (le_max_left _ _) h
  have hh : 1/ε ≤ x ^ (p-1) := hK x ((le_max_right _ _).trans h.le)
  rw [div_le_iff₀ hε, Real.rpow_sub_one hx'.ne',div_mul_eq_mul_div,
    le_div_iff₀ hx'] at hh
  linarith [le_max_left 0 K]

theorem ShortLower.of_penalty (hR : Continuous R) (hf : Continuous (fun t => f (negative R t)))
    (hs : Penalty f) (hc : 0 ≤ C) (h : UnitBudget (fun t => f (negative R t)) C) :
    ShortLower R := by
  intro η hη
  let ε := η/(2*(C+1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hg⟩ := hs ε hε
  refine ⟨min 1 (η/(2*(K+1))),by positivity,?_⟩
  intro a b hab hd
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd
  have hC : ε*C ≤ η/2 := by
    have hh : ε*(2*(C+1)) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  have he := (le_div_iff₀ (by positivity : 0<2*(K+1))).mp h₂
  have hneg : (∫ t in a..b, -R t) ≤ ∫ t in a..b, K + ε * f (negative R t) := by
    apply intervalIntegral.integral_mono_on hab (hR.neg.intervalIntegrable a b)
      ((continuous_const.add (hf.const_mul ε)).intervalIntegrable a b)
    intro t _
    exact (le_max_left (-R t) 0).trans (hg _ (le_max_right _ _))
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
    ((continuous_const (y:=K)).intervalIntegrable a b) ((hf.const_mul ε).intervalIntegrable a b),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hneg
  have hm := mul_le_mul_of_nonneg_left (h a b hab h₁) hε.le
  linarith

theorem ShortLower.of_power (hR : Continuous R) (hp : 1 < p) (hc : 0 ≤ C)
    (h : UnitBudget (fun t => negative R t ^ p) C) : ShortLower R :=
  .of_penalty hR ((hR.neg.max continuous_const).rpow_const (fun _ => Or.inr (by linarith)))
    (penalty_power hp) hc h

theorem Optical.rigidity_of_power (ho : Optical m θ Q R)
    (hp : 1 < p) (hc : 0 ≤ C) (h : UnitBudget (fun t => negative R t ^ p) C)
    (hg : Cofinal Γ) (ha : SampledANCC Γ R) :
    (∀ t, Q t = 0) ∧ (∀ t, θ t = 0) ∧ (∀ t, R t = 0) :=
  ho.universal_rigidity (ShortLower.of_power ho.ric hp hc h).tails hg ha

#print axioms ShortLower.of_penalty
#print axioms Optical.rigidity_of_power
end Gravity
