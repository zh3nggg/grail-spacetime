import Gpt.GrailQRealize
import Gpt.GrailQKept
import Gpt.GrailQFocusing

/-! Simultaneous strengthened witnesses at any positive amplitude.
The screens and flat fields have only their on-axis trace in common.
The two completed fields share their entire restricted axial function. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}
open Beam Matrix Gravity.Parallel
open scoped Matrix.Norms.Operator

variable {n : ℕ} {α ε : ℝ} {S : Tensor}

def Along (w : ℝ → ℝ) (S : Tensor) : Prop :=
  ∃ r > 0, ∀ t, 0 < t → t ≤ r → ∀ u v x y, |v| ≤ t →
    |S ![u,v,x,y] 0 0 - S ![u,0,x,y] 0 0| ≤ w t

theorem Completion.along (h : Completion F S C) (hw : Controlled w F) : Along w S := by
  obtain ⟨r,hr,hf⟩ := hw
  exact ⟨r,hr,fun t ht hs u v x y hv =>
    (h.transverse u v 0 x y).trans (hf t ht hs u v hv)⟩

lemma Along.control (h : Along w S) : Controlled w (component S) := by
  obtain ⟨r,hr,hf⟩ := h
  exact ⟨r,hr,fun t ht hs u v hv => hf t ht hs u v 0 0 hv⟩

theorem bounded_pair (hn : 0 < n) (hα : 0 < α) (hk : 0 < K) (hε : 0 < ε)
    (hw : ¬ Thin w) :
    ∃ (F : Profile) (D : ℝ → Mat n) (S₀ S₁ : Tensor) (d : ℝ),
      0 < d ∧ d ≤ ε ∧ Completion F S₀ 0 ∧ Completion F S₁ d ∧ traceFree S₁ ∧
      Small S₀ ε ∧ Small S₁ ε ∧ Along w S₀ ∧ Along w S₁ ∧
      Regular F ∧ Controlled w F ∧ Timelike K F ∧
      Gravity.Plane.Observed D ∧ ric D = (fun u => α*F u 0) ∧ D 0 ≠ 0 ∧
      nullRead F 0 < 0 ∧ (∀ v, v ≠ 0 → 0 < nullRead F v) := by
  obtain ⟨a,ha,hs,hw',_⟩ := critical hk hw
    (show 0 < min (min K constant) (min (1/α) (ε/84)) from
      lt_min (lt_min hk constant_pos) (by positivity))
  obtain ⟨⟨haK,ha'⟩,hs,he⟩ := And.intro (le_min_iff.mp ((le_min_iff.mp hs).1))
    (le_min_iff.mp ((le_min_iff.mp hs).2))
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  let c := α*a/100000000
  let d := 2*c/n
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    refine (div_le_iff₀ hp).mpr ?_
    unfold c
    linarith only [hm,(le_div_iff₀ hα).mp hs]
  let D := isotropic n (isoR n (bend c))
  have ho : Gravity.Plane.Observed D := isotropic_observed hn (bend_smooth c)
  have heq : ric D = fun u => α*kept a d u 0 := by
    rw [show ric D = isoR n (bend c) from ric_isotropic hn _]
    funext u
    rw [kept_core]
    exact adjusted_match hp α a u
  have hnz : D 0 ≠ 0 := by
    intro hz
    have hh := congrFun heq 0
    rw [ric,hz,trace_zero,kept_core,adjusted_center] at hh
    simp [curve,hα.ne',ha.ne'] at hh
  obtain ⟨S₀,S₁,h₀,h₁,ht,hs₀,hs₁⟩ := realize (kept_ready ha ha' hd hd')
  have hr := kept_regular ha hd hd' h₀.uniform_axial
  have ht' := kept_control hw' d
  have hε' : 14*(6*a) ≤ ε := by linarith only [he]
  refine ⟨kept a d,D,S₀,S₁,3*(6*a),by positivity,by linarith only [hε',ha],
    h₀,h₁,ht,hs₀.mono hε',hs₁.mono hε',h₀.along ht',h₁.along ht',hr,ht',
    kept_time ha haK hd hd',ho,heq,hnz,?_,fun _ => kept_neighbors ha hd hd'⟩
  exact observed_negative hn hα ho heq ⟨0,hnz⟩ hr.smooth.continuous (hr.finite 0)

#print axioms Completion.along
#print axioms bounded_pair

end Tube
end Gravity.QEI
