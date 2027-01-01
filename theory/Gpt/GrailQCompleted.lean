import Gpt.GrailQBeam
import Gpt.GrailQAdjust

/-! No absolute convergence is used in the forward rigidity theorem.
In the reverse construction the whole central integral exists and is
strictly negative. All neighboring translated rays have the other sign. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Beam
variable {T : Profile} {m α : ℝ} {w θ Q F : ℝ → ℝ}
open Matrix Gravity.Parallel Flat
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {c : ℝ}

lemma null_often (hc : ProfileContinuous T) (hi : Integrable (fun x => T x 0))
    (h : 0 ≤ nullRead T 0) : Often T patch := by
  intro ε A he ha
  have hh : Tendsto (fun t => ∫ x in -t..t, T x 0) atTop (𝓝 (nullRead T 0)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hh.eventually
    (lt_mem_nhds (show -ε < nullRead T 0 by linarith)))
  let R := max A (2*B)
  obtain ⟨t,ht,ht'⟩ := center_cut hc (ha.trans_le (le_max_left A (2*B)))
  have hb : B ≤ t := (show B ≤ R/2 by unfold R; linarith [le_max_right A (2*B)]).trans ht.1
  exact ⟨R,le_max_left _ _,(hB t hb).le.trans_eq ht'.symm⟩

theorem observed_negative (hn : 0 < n) (hα : 0 < α) (hd : Gravity.Plane.Observed D)
    (he : ric D = fun u => α*T u 0) (hg : ∃ t, D t ≠ 0)
    (hc : ProfileContinuous T) (hi : Integrable (fun x => T x 0)) :
    nullRead T 0 < 0 := by
  by_contra! h
  obtain ⟨t,ht⟩ := hg
  exact ht (no_pair hn hα hd.smooth.continuous hd.symm hd.no_pair he
    (null_often hc hi h) t)

def completed (a c : ℝ) :=
  lift (adjusted a c) (factor (adjusted a c) (spare a c)) 0

lemma component_completed (a c : ℝ) :
    component (completed a c) = adjusted a c := rfl

lemma completed_uu (a c : ℝ) (p : Space) :
    completed a c p 0 0 = adjusted a c (p 0) (p 1) := lift_uu _ _ _ _

lemma completed_smooth (ha : 0 < a) (hc : c ≤ 1) : Smooth (completed a c) :=
  lift_smooth (adjusted_smooth a c)
    (factor_smooth (adjusted_smooth a c) (spare_smooth a c) (spare_pos ha hc))
    (show smooth2 0 from contDiff_const)

lemma completed_inertial (ha : 0 < a) (hc : c ≤ 1) (hk : a ≤ constant) :
    NullTests (completed a c) ∧ EnergyTests (completed a c) :=
  (lift_dominates (T := witness a) (F := adjusted a c) (spare_pos ha hc)
    (fun _ _ => rfl)).inertial (completed_smooth ha hc)
      (witness_smooth _).continuous (witness_timelike ha hk)

lemma adjusted_timelike (ha : 0 < a) (hc : c ≤ 1) (hk : a ≤ K) :
    Timelike K (adjusted a c) := by
  intro b δ hd g hg
  refine (witness_timelike ha hk b δ hd g hg).trans ?_
  have hi (W : Profile) (hW : smooth2 W) :
      Integrable (fun u => W u (b+δ*u)*(g u)^2) :=
    hg.weighted (hW.continuous.comp
      (show Continuous (fun u : ℝ => (u,b+δ*u)) by fun_prop))
  refine integral_mono (hi _ (witness_smooth a)) (hi _ (adjusted_smooth a c)) ?_
  intro u
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (spare_pos ha hc u).le)
    (sq_nonneg _)

#print axioms observed_negative
#print axioms completed_inertial
#print axioms adjusted_timelike

end Beam
end Gravity.QEI
