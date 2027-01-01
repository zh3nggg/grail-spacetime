import Gpt.GravityAuditTubeProper

/-!
The flat-space coefficients are imposed as numerical conditions.
This implication proves them directly for every geodesic in the
specified family and every parallel null field in the curved chart.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis QEI Real Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {P V X : ℝ → Point n} {W T f : ℝ → ℝ}
  {a s z K : ℝ}

def allowance : ℝ := 1/(192*π^2)

theorem allowance_pos : 0 < allowance := by unfold allowance; positivity

theorem projected_read (T : ℝ → ℝ) (P : ℝ → Point n) (f : ℝ → ℝ)
    (hx : ∀ t, X t u = z) :
    integrate (radiation T) P X f = z^2 * ∫ t, T (P t u) * f t ^ 2 := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [radiation_pair,hx]
  ring

theorem projected_bound (h : GraphLaw W T K) (hp : Protected W B)
    (hb : WholeBeam B D) (hl : UnitLine D P V)
    (hs : 0 < s) (hu : ∀ t, V t u = s) (ha : ∀ t, P t u = a + s*t)
    (hx : ∀ t, X t u = z) (hf : Supported W P f) :
    -(z^2*(4*K/s^2)) * penalty f ≤ integrate (radiation T) P X f := by
  rw [projected_read T P f hx,← mul_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.proper hp hb hl hs hu ha hf) (sq_nonneg _)

theorem GraphLaw.geodesics (h : GraphLaw W T allowance) (hp : Protected W B)
    (hb : WholeBeam B D) (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    NullLaw W D (radiation T) ∧ EnergyLaw W D (radiation T) := by
  constructor
  · intro P V hl X hx f hf r
    obtain ⟨a,s,hs',hu,ha⟩ := hl.affine hd hs
    have hh := projected_bound h hp hb hl hs' hu ha (hx.phase hd hs r) hf
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_right _ (penalty_pos f)
    apply neg_le_neg
    have h₁ := null_angle (hl r).2.2 (hx r).2
    rw [hu] at h₁
    unfold allowance
    field_simp
    linarith
  · intro P V hl f hf
    obtain ⟨a,s,hs',hu,ha⟩ := hl.affine hd hs
    have hh := projected_bound h hp hb hl hs' hu ha (X := V) hu hf
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_right _ (penalty_pos f)
    apply neg_le_neg
    unfold allowance
    field_simp
    norm_num

end Gravity.Tube
