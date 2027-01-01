import Gpt.RootDilation
import Gpt.GravitySpectralSharp

/-!
The sampling threshold for a varying Rayleigh direction is determined by
the downward variation of the directional readings. An upper eigenvalue
bound is unnecessary.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {W : ℝ → ℝ} {Γ : ℝ → ℝ → Prop}
variable {u v x y c d r C : ℝ}

def DirectionBudget (D : ℝ → Mat n) (C : ℝ) : Prop :=
  ∃ W : ℝ → ℝ, Continuous W ∧ (∀ t, 0 ≤ W t) ∧ UnitBudget W C ∧
    ∀ t, Lower (-W t) (D t)

theorem MatrixHigh.extend (hh : MatrixHigh c (mCut D u v))
    (hD : Continuous D) (hw : Continuous W) (hlo : ∀ t, Lower (-W t) (D t))
    (hu : reach (fun t => W (-t)) d u x) (hv : reach W d v y) :
    MatrixHigh (c-2*d) (mCut D x y) := by
  obtain ⟨z,hz,h⟩ := hh
  have hp := self_pos hz
  let F : ℝ → ℝ := fun t => (z ⬝ᵥ (D t *ᵥ z)) / (z ⬝ᵥ z)
  have hc : Continuous F :=
    ((formLin z).continuous_of_finiteDimensional.comp hD).div_const _
  have he (a b : ℝ) : cut F a b = (z ⬝ᵥ (mCut D a b *ᵥ z)) / (z ⬝ᵥ z) := by
    have hh := (formLin z).toContinuousLinearMap.intervalIntegral_comp_comm (μ:=volume)
      (hD.intervalIntegrable (-a) b)
    change (∫ t in -a..b, z ⬝ᵥ (D t *ᵥ z)) = z ⬝ᵥ (mCut D a b *ᵥ z) at hh
    unfold F cut
    rw [intervalIntegral.integral_div,hh]
  have hf (t) : -W t ≤ F t := (le_div_iff₀ hp).mpr (hlo t z)
  have ha : c ≤ cut F u v := by rw [he]; exact (le_div_iff₀ hp).mpr h
  have hm := extend_integral hc hw hf hu hv
  refine ⟨z,hz,(le_div_iff₀ hp).mp ?_⟩
  rw [← he]
  linarith

def highPairs (D : ℝ → Mat n) (b : ℝ) (u v : ℝ) := MatrixHigh b (mCut D u v)

theorem lower_high_pairs (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s)) (hD : Continuous D)
    (hu : DirectionBudget D C)
    (hh : ∀ u v, Tail Γ r u v → MatrixHigh c (mCut D u v)) (hd : 0 < d) :
    ∀ s, ¬ ClosedStrip (Tail (highPairs D (c-4*d)) s) := by
  obtain ⟨W,hw,hn,hb,hlo⟩ := hu
  refine passes_to_closed (r:=r) hΓ (hw.comp continuous_neg) (fun _ => hn _) hb.flip
    hw hn hb hd ?_
  intro u v x y huv hx hy
  unfold highPairs
  rw [show c-4*d = c-2*(2*d) by ring]
  exact (hh u v huv).extend hD hw hlo hx hy

#print axioms lower_high_pairs
end Gravity.Parallel
