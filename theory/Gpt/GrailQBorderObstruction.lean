import Gpt.GrailQBorderFlow
import Gpt.GrailQBorderSilent

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

namespace Frame
variable (P : Frame X)

lemma sequence (ha : P.Angular) (hf : P.Flow) :
    Steps (stream P.W (P.T 0 0 * P.ratio) P.ratio) := by
  intro n
  have hm : Reg (inverse n 1) := inverse_reg _ _
  have hb : Bias (2*n+2) (inverse n 1) := bias_power _ _
  have hh : P.value (2*n+2+4) (inverse n 1) 0 = 0 :=
    P.radial ha _ (by omega) _ _ _ (by omega) (by simp)
  have he := (inverse_lap n 1).lift.trans (inverse_lap (n+1) _)
  rw [P.fold hf hm (fun i => hb.dx hm i),P.join hf hm hb,
    P.same_moment hm.lift.lift (inverse_reg _ _) he,
    P.same_moment hm.lift (inverse_reg _ _) (inverse_lap n 1),
    show 2*n+2+4=2*(n+2)+2 by omega,show 2*n+2+2=2*(n+1)+2 by omega,
    P.inverse_moment,P.inverse_moment,P.inverse_moment] at hh
  unfold pivot at *
  push_cast at hh ⊢
  linear_combination hh

lemma log_lap : Same (lap (power 0 0 1)) (inverse 0 2) := by
  apply (lap_power 0 0 1).trans
  norm_num [inverse]
  exact Same.refl _

/-- At the critical order the logarithmic angular test has no residual flux. -/
theorem obstruction (ha : P.Angular) (hf : P.Flow) :
    P.link 1 (power 0 0 1) = 0 := by
  have hm := smooth_power 0 0 1
  have hh := P.radial ha 4 (by norm_num) 0 0 1 (by norm_num) (by norm_num)
  have he := log_lap.lift.trans (inverse_lap 0 2)
  change P.value (0+4) _ 0 = 0 at hh
  rw [P.fold (n := 0) hf hm bias_log, P.same_moment hm.lift.lift (inverse_reg _ _) he,
    P.same_moment hm.lift (inverse_reg _ _) log_lap,
    P.inverse_moment 1,P.inverse_moment 0] at hh
  obtain ⟨h₀,h₁⟩ := collapse _ _ _ (P.sequence ha hf)
  norm_num [stream,h₀,h₁] at hh
  linarith

end Frame
end Gravity.QEI.Border
