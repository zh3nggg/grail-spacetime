import Gpt.RootStrong

/-!
For any p>1, a uniform local p-th moment of a scalar envelope for
the negative quadratic forms suffices for arbitrary cofinal samples.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C p : ℝ} {W : ℝ → ℝ}

theorem ShortMatrix.of_lower (hD : Continuous D) (hw : Continuous W)
    (hlo : ∀ t, Lower (W t) (D t)) (hu : ShortLower W) : ShortMatrix D := by
  intro ε he
  obtain ⟨d,hd,h⟩ := hu ε he
  refine ⟨d,hd,?_⟩
  intro a b hab hl x
  have hh := (formLin x).toContinuousLinearMap.intervalIntegral_comp_comm (μ:=volume)
    (hD.intervalIntegrable a b)
  change (∫ t in a..b, x ⬝ᵥ (D t *ᵥ x)) =
    x ⬝ᵥ ((∫ t in a..b, D t) *ᵥ x) at hh
  have hc : Continuous (fun t => x ⬝ᵥ (D t *ᵥ x)) :=
    (formLin x).continuous_of_finiteDimensional.comp hD
  have hm := intervalIntegral.integral_mono_on hab
    ((hw.mul_const (x ⬝ᵥ x)).intervalIntegrable a b (μ:=volume))
    (hc.intervalIntegrable a b) (fun t _ => hlo t x)
  rw [intervalIntegral.integral_mul_const,hh] at hm
  exact le_trans (mul_le_mul_of_nonneg_right (h a b hab hl) (self_nonneg x)) hm

def DirectionPower (D : ℝ → Mat n) (p C : ℝ) :=
  ∃ W : ℝ → ℝ, Continuous W ∧ (∀ t, Lower (W t) (D t)) ∧
    UnitBudget (fun t => negative W t ^ p) C

theorem DirectionPower.short (h : DirectionPower D p C) (hD : Continuous D)
    (hp : 1 < p) (hC : 0 ≤ C) : ShortMatrix D := by
  obtain ⟨W,hw,hlo,hu⟩ := h
  exact ShortMatrix.of_lower hD hw hlo (ShortLower.of_power hw hp hC hu)

theorem rank_power (hΓ : Cofinal Γ) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hp : 1 < p) (hC : 0 ≤ C) (hu : DirectionPower D p C)
    (hw : KWeak Γ k D) (hk : finrank ℝ (common D) < k) : Target D :=
  rank_short hΓ hD hs (hu.short hD hp hC) hw hk

#print axioms rank_power
end Gravity.Parallel
