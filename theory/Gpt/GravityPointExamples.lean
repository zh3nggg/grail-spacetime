import Gpt.GravityPointRows
import Gpt.GravityObservation
import Gpt.GravityAuditKernelModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Sharp four-dimensional examples in the actual wave model.
A smooth onset gives a strict change in the set of resolved
receiving phases. The separation does not require bounded-away-
from-zero coupling strengths.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

def coupledWave (f : ℝ → ℝ) (t : ℝ) : Mat 2 :=
  (-f t) • Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

theorem coupled_entries (f : ℝ → ℝ) (t : ℝ) (i j : Fin 2) :
    coupledWave f t i j = -f t := by simp [coupledWave,Matrix.vecMulVec]

theorem coupled_form (f : ℝ → ℝ) (t : ℝ) (x : FieldVec 2) :
    x ⬝ᵥ (coupledWave f t *ᵥ x) = -(f t) * (x 0 + x 1)^2 := by
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,coupled_entries]
  ring

theorem coupled_observed {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hn : ∀ t, 0 ≤ f t) :
    Observed (coupledWave f) := by
  have hc : ContDiff ℝ ∞ (coupledWave f) := hf.neg.smul contDiff_const
  have hs : ∀ t, (coupledWave f t).IsSymm := by
    intro t
    unfold Matrix.IsSymm
    ext i j
    rw [Matrix.transpose_apply,coupled_entries,coupled_entries]
  refine (observed_iff _).mpr ⟨hc,hs,?_⟩
  intro a b
  apply no_conjugate_of_nonpos hc.continuous
  intro s _ x
  rw [coupled_form]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hn s)) (sq_nonneg _)

theorem coupled_resolves {f : ℝ → ℝ} (h : Observed (coupledWave f)) (b : ℝ) :
    ResolvesAt (coupledWave f) twoSites b ↔ ∃ t < b, f t ≠ 0 := by
  rw [two_sites_iff h.smooth.continuous h.symm h.no_pair]
  simp only [coupled_entries,neg_ne_zero]

theorem arbitrarily_small_coupling {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ → Mat 2, Observed D ∧ (∀ t i j, |D t i j| < ε) ∧
      (∀ t, D t 0 1 ≠ 0) ∧ Function.Injective (pastSample D twoSites) := by
  let f := fun _ : ℝ => ε/2
  have hh : Observed (coupledWave f) := coupled_observed contDiff_const
    (fun _ => by unfold f; positivity)
  have hc (t : ℝ) : coupledWave f t 0 1 ≠ 0 := by
    rw [coupled_entries]
    unfold f
    linarith
  refine ⟨coupledWave f,hh,?_,hc,?_⟩
  · intro t i j
    rw [coupled_entries,abs_neg,abs_of_pos (show 0 < f t by unfold f; positivity)]
    unfold f
    linarith
  · exact (two_sites_all_iff hh.smooth.continuous hh.symm hh.no_pair).mpr
      (fun b => ⟨b-1,sub_lt_self _ zero_lt_one,hc _⟩)

theorem onset (r : ℝ) :
    ∃ D : ℝ → Mat 2, Observed D ∧ (∀ b, ResolvesAt D twoSites b ↔ r < b) ∧
      (∀ b ≤ r, ∀ v, pastSample D twoSites (co b v (basis 1)) =
        pastSample D twoSites (co b v (-(basis 1)))) ∧
      (∀ t ≤ r, D t = 0) ∧ (∀ t > r, D t 0 1 ≠ 0) := by
  let f := fun t => Real.smoothTransition (t-r)
  have hc : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)
  have hh := coupled_observed hc (fun t => Real.smoothTransition.nonneg _)
  have hf (t : ℝ) : f t = 0 ↔ t ≤ r := by
    unfold f
    rw [Real.smoothTransition.zero_iff_nonpos,sub_nonpos]
  have hz (t : ℝ) (ht : t ≤ r) : coupledWave f t = 0 := by
    rw [coupledWave,(hf t).mpr ht,neg_zero,zero_smul]
  refine ⟨coupledWave f,hh,?_,?_,hz,?_⟩
  · intro b
    rw [coupled_resolves hh]
    constructor
    · rintro ⟨t,ht,hn⟩
      exact (lt_of_not_ge (mt (hf t).mpr hn)).trans ht
    · intro hr
      obtain ⟨t,h₁,h₂⟩ := exists_between hr
      exact ⟨t,h₂,mt (hf t).mp h₁.not_ge⟩
  · intro b hb v
    rw [twoSites_eq]
    exact identical_before (omit_hyperplane 1) hh.smooth.continuous hh.symm
      (fun t ht => ⟨0,by rw [hz t (ht.le.trans hb),zero_mulVec,zero_smul]⟩) v
  · intro t ht
    rw [coupled_entries,neg_ne_zero]
    exact mt (hf t).mp ht.not_ge

end Gravity.Plane
