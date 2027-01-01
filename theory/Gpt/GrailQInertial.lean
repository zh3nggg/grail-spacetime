import Gpt.GrailQMinkowski

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}
variable {S : Tensor} {p U X : Space}

lemma Smooth.along (h : Smooth S) (p U X : Space) :
    Continuous (fun τ => contract S (line p U τ) X) := by
  have hc : Continuous (line p U) := continuous_pi fun i =>
    continuous_const.add (continuous_const.mul continuous_id)
  unfold contract
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_const.mul ((h i j).continuous.comp hc)).mul continuous_const

lemma Dominates.minimum (h : Dominates S T) (hs : Smooth S)
    (ht : ProfileContinuous T) (hq : Timelike constant T)
    (p X : Space) (hu : FutureUnit U) (hg : Test g) :
    -((X 0)^2 * (constant/((U 0)^3*U 1))) * penalty g ≤ observe S p U X g := by
  have hc : Continuous (fun τ => T (p 0+U 0*τ) (p 1+U 1*τ)) :=
    ht.comp (show Continuous (fun τ => (p 0+U 0*τ,p 1+U 1*τ)) by fun_prop)
  have he := mul_le_mul_of_nonneg_left (hq.proper hg (p 0) (p 1) hu.1 hu.second)
    (sq_nonneg (X 0))
  rw [← mul_assoc,mul_neg] at he
  refine he.trans ?_
  unfold reading observe
  rw [← integral_const_mul]
  apply integral_mono ((hg.weighted hc).const_mul _) (hg.weighted (hs.along p U X))
  intro τ
  change (X 0)^2*(T (line p U τ 0) (line p U τ 1) * (g τ)^2) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ _) (sq_nonneg _)

theorem Dominates.inertial (h : Dominates S T) (hs : Smooth S)
    (ht : ProfileContinuous T) (hq : Timelike constant T) :
    NullTests S ∧ EnergyTests S := by
  constructor
  · intro p U X hu hn g hg
    exact le_trans (mul_le_mul_of_nonneg_right (neg_le_neg (hu.null_cost hn))
      (penalty_pos _)) (h.minimum hs ht hq p X hu hg)
  intro p U hu g hg
  exact le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hu.energy_cost)
    (penalty_pos _)) (h.minimum hs ht hq p U hu hg)

#print axioms Dominates.inertial

end Flat
end Gravity.QEI
