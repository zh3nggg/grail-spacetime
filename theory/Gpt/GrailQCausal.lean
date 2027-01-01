import Gpt.GrailQBounds

/-! Only causal contractions are needed for inertial tests, so adding
a constant background to cancel the trace is admissible. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

variable {S : Tensor} {U X : Space}

def Causal (S : Tensor) (T : Profile) : Prop :=
  ∀ p X : Space, flat X X ≤ 0 → (X 0)^2*T (p 0) (p 1) ≤ contract S p X

lemma Causal.minimum (h : Causal S T) (hs : Smooth S)
    (ht : ProfileContinuous T) (hq : Timelike constant T)
    (p X : Space) (hn : flat X X ≤ 0) (hu : FutureUnit U) (hg : Test g) :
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
  exact mul_le_mul_of_nonneg_right (h _ _ hn) (sq_nonneg _)

theorem Causal.inertial (h : Causal S T) (hs : Smooth S)
    (ht : ProfileContinuous T) (hq : Timelike constant T) :
    NullTests S ∧ EnergyTests S := by
  constructor
  · intro p U X hu hn g hg
    exact le_trans (mul_le_mul_of_nonneg_right (neg_le_neg (hu.null_cost hn))
      (penalty_pos _)) (h.minimum hs ht hq p X hn.le hu hg)
  intro p U hu g hg
  exact le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hu.energy_cost)
    (penalty_pos _)) (h.minimum hs ht hq p U (by rw [hu.2]; norm_num) hu hg)

theorem shell_inertial (hf : smooth2 F) (hl : Width F q L)
    (hb : ContDiff ℝ ∞ B) (hp : ContDiff ℝ ∞ q)
    (hh : ∀ u v, F u v ≤ B u) (ht : ∀ u v, T u v + q u ≤ F u v)
    (hc : 0 ≤ C) (hq : ∀ u, 3*q u ≤ C) (hx : 0 ≤ ξ)
    (hu : ProfileContinuous T) (hk : Timelike constant T) :
    NullTests (shell F B q L C ξ) ∧ EnergyTests (shell F B q L C ξ) :=
  Causal.inertial (shell_lower hl hh ht hc hq hx) (shell_smooth hf hb hp hl C ξ) hu hk

#print axioms Causal.inertial
#print axioms shell_inertial

end Tube
end Gravity.QEI
