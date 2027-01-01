import Gpt.GravityAuditTubeScalar
import Gpt.GrailQBeam

/-!
Only straight timelike observers in the central plane are needed
for the forward implication. Their offsets can change with the
sampling scale. No convergence of the integrals is assumed.
-/
noncomputable section
namespace Gravity.Tube
open Set MeasureTheory QEI Matrix Gravity.Parallel
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {W T f : ℝ → ℝ} {K α R : ℝ}

theorem scaled_support (hf : Fixture f) (hr : 0 < R) :
    tsupport (dilate R f) ⊆ Icc (-R) R := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact abs_le.mp (le_of_not_gt (fun h => ht (hf.support hr h.le)))

theorem Wide.often (hw : Wide W) (hk : 0 < K) (h : AxisLaw W T K) (hf : Fixture f) :
    Often (fun t _ => T t) f := by
  intro ε A he ha
  have hp := penalty_pos f
  obtain ⟨R,hr,δ,hd,β,hK,hs⟩ := hw.long ha
    (show 0 < K*penalty f/ε + 1 by positivity)
  have hr' := ha.trans_le hr
  have hu := h β δ hd _ (hf.toTest.dilate_test hr')
    (fun x hx => hs x (scaled_support hf hr' hx))
  rw [hf.toTest.dilate_penalty hr'] at hu
  refine ⟨R,hr,le_trans ?_ hu⟩
  have he' : K*penalty f ≤ δ*R^3*ε :=
    (div_le_iff₀ he).mp (by linarith)
  field_simp
  linarith

theorem Wide.rigid (hw : Wide W) (hn : 0 < n) (hk : 0 < K) (hα : 0 < α)
    (h : AxisLaw W T K) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (he : ric D = fun t => α*T t) :
    ∀ t, D t = 0 :=
  QEI.Beam.no_pair hn hα hd hs ha he (hw.often hk h patch_fixture)

theorem Wide.focus (hw : Wide W) (hn : 0 < n) (hk : 0 < K) (hα : 0 < α)
    (h : AxisLaw W T K) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : ric D = fun t => α*T t) (hz : ∃ t, D t ≠ 0) :
    ∃ a b, Conjugate D a b := by
  by_contra! ha
  obtain ⟨t,ht⟩ := hz
  exact ht (hw.rigid hn hk hα h hd hs ha he t)

end Gravity.Tube
