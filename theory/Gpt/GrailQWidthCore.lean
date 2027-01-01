import Gpt.GrailQAll

/-! A smoothly varying transverse width. A global bound on the first
two v derivatives is unnecessary. The width may shrink at infinity. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

def Stall (F : Profile) : Prop :=
  ∀ u v, 1 < |v| → F u v = F u 2

lemma Stall.first (h : Stall F) (hf : smooth2 F) (u v : ℝ) (hv : 1 < |v|) :
    dv F u v = 0 := by
  have he : (fun t => F u t) =ᶠ[𝓝 v] (fun _ => F u 2) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hv)] with t ht
    exact h u t ht
  exact ((hf.slice u v).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)

lemma Stall.diff (h : Stall F) (hf : smooth2 F) : Stall (dv F) :=
  fun u v hv => (h.first hf u v hv).trans (h.first hf u 2 (by norm_num)).symm

lemma Stall.second (h : Stall F) (hf : smooth2 F) (u v : ℝ) (hv : 1 < |v|) :
    dv (dv F) u v = 0 :=
  (h.diff hf).first hf.diff u v hv

structure Width (F : Profile) (q L : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ L
  pos : ∀ u, 0 < L u
  small : ∀ u, L u ≤ 1
  first : ∀ u v, L u * |dv F u v| ≤ q u
  second : ∀ u v, (L u)^2 * |dv (dv F) u v| ≤ q u

#print axioms Stall.second

end Tube
end Gravity.QEI
