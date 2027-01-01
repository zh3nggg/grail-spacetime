import Gpt.GrailQOptics
import Gpt.GravityObservation
import Gpt.GravityFocus

/-! The matching condition is only equality of two scalar functions on
the chosen line. A flat-space bound is never postulated for a curved
stress tensor by metric identification. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Beam
variable {T : Profile} {m α : ℝ} {w θ Q F : ℝ → ℝ}
open Matrix Gravity.Parallel
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n}

lemma traced (hn : 0 < n) (hb : WholeBeam B D) (hc : Continuous D) :
    Optical n (Parallel.rate B) (bulk B) (ric D) := by
  refine ⟨by exact_mod_cast hn,ric_cont (hb.cont.mul hb.cont),ric_cont hc,
    fun t => trace_bound (hb t).1,?_⟩
  intro t
  have he := trace_deriv (hb t).2
  rw [trace_neg,trace_add,add_comm] at he
  exact he

lemma matrix_zero (hb : WholeBeam B D) (hz : ∀ t, bulk B t = 0) : ∀ t, D t = 0 := by
  have hB : B = 0 := by
    funext t
    ext i j
    apply sq_eq_zero_iff.mp
    have hh := (entry_le (hb t).1 i j).trans (row_le (hb t).1 i)
    exact le_antisymm (hh.trans_eq (hz t)) (sq_nonneg _)
  subst B
  intro t
  have hh := (hb t).2
  have he := hh.unique (hasDerivAt_const t (0 : Mat n))
  simpa using he

theorem no_pair (hn : 0 < n) (hα : 0 < α) (hc : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (he : ric D = fun u => α*T u 0) (hf : Often T patch) :
    ∀ t, D t = 0 := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hc hs).mpr ha
  have ho := traced hn hb hc
  rw [he] at ho
  exact matrix_zero hb (often_rigid hα ho hf).1

theorem focus (hn : 0 < n) (hα : 0 < α)
    (hk : 0 < K) (hw : Thin w) (hc : ProfileContinuous T)
    (ht : Controlled w T) (hl : Local K T)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : ric D = fun u => α*T u 0) (hg : ∃ t, D t ≠ 0) :
    ∃ a b, Conjugate D a b := by
  by_contra! h
  obtain ⟨t,hnz⟩ := hg
  exact hnz (no_pair hn hα hd hs h he (hw.often hk hc ht hl patch_fixture) t)

lemma isotropic_observed (hn : 0 < n) (hθ : ContDiff ℝ ∞ θ) :
    Gravity.Plane.Observed (isotropic n (isoR n θ)) := by
  have hm : (0:ℝ) < n := by exact_mod_cast hn
  refine (Gravity.Plane.observed_iff _).mpr
    ⟨((isoR_smooth hθ n).div_const _).smul contDiff_const,?_,
    isotropic_no_conjugate ((scale_jacobi hm hθ).no_segment_zeros (scale_pos _ _))⟩
  intro t
  unfold IsSymm
  simp [isotropic]

#print axioms matrix_zero
#print axioms focus
#print axioms isotropic_observed

end Beam
end Gravity.QEI
