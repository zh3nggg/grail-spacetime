import Gpt.GrailQCompleted

/-! Sharp threshold for matching a tested flat component and the trace
of a complete optical model. The only bridge is equality of these two
one-dimensional functions, up to a specified positive constant. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Beam
variable {T : Profile} {m α : ℝ} {w θ Q F : ℝ → ℝ}
open Matrix Gravity.Parallel Flat
open scoped Matrix.Norms.Operator

variable {n : ℕ}

theorem obstruction (hn : 0 < n) (hα : 0 < α) (hk : 0 < K) (hw : ¬ Thin w) :
    ∃ (S : Tensor) (D : ℝ → Mat n),
      Smooth S ∧ Symmetric S ∧ conserved S ∧ NullTests S ∧ EnergyTests S ∧
      (∀ p : Space, S p 0 0 = component S (p 0) (p 1)) ∧
      UniformContinuous (fun p => contract S p e) ∧ Regular (component S) ∧
      Controlled w (component S) ∧ Timelike K (component S) ∧
      Gravity.Plane.Observed D ∧ ric D = (fun u => α*component S u 0) ∧
      D 0 ≠ 0 ∧ nullRead (component S) 0 < 0 ∧
      (∀ v, v ≠ 0 → 0 < nullRead (component S) v) := by
  obtain ⟨a,ha,hs,hw',_⟩ := critical hk hw
    (show 0 < min K (min constant (1/α)) from lt_min hk (lt_min constant_pos (by positivity)))
  obtain ⟨haK,hs⟩ := le_min_iff.mp hs
  obtain ⟨ha',hs⟩ := le_min_iff.mp hs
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
  have he : ric D = fun u => α*adjusted a d u 0 :=
    (ric_isotropic hn _).trans (funext (adjusted_match hp α a))
  have hnz : D 0 ≠ 0 := by
    intro hz
    have hh := congrFun he 0
    rw [ric,hz,trace_zero,adjusted_center] at hh
    simp [curve,hα.ne',ha.ne'] at hh
  have hr := adjusted_regular ha hd hd'
  obtain ⟨h₁,h₂⟩ := completed_inertial ha hd' ha'
  refine ⟨completed a d,D,completed_smooth ha hd',lift_symmetric _ _ _,
    lift_conserved (adjusted_smooth a d) _ _,h₁,h₂,?_⟩
  rw [component_completed]
  exact ⟨completed_uu a d,component_uniform hr (completed_uu a d),hr,
    adjusted_control hw' d,adjusted_timelike ha hd' haK,ho,he,hnz,
    observed_negative hn hα ho he ⟨0,hnz⟩ hr.smooth.continuous (hr.finite 0),
    fun _ => adjusted_neighbors ha hd hd'⟩

theorem scalar_focusing (hn : 0 < n) (hα : 0 < α) (hk : 0 < K) (w : ℝ → ℝ) :
    Thin w ↔ ∀ (T : Profile) (D : ℝ → Mat n), ProfileContinuous T →
      Controlled w T → Local K T → Continuous D → (∀ t, (D t).IsSymm) →
      ric D = (fun u => α*T u 0) → (∃ t, D t ≠ 0) → ∃ a b, Conjugate D a b := by
  refine ⟨fun h _ _ => focus hn hα hk h,?_⟩
  intro hp
  by_contra hw
  obtain ⟨S,D,_,_,_,_,_,_,_,hr,hc,ht,ho,he,hg,_⟩ := obstruction hn hα hk hw
  obtain ⟨a,b,hab⟩ := hp (component S) D hr.smooth.continuous hc ht.local_test
    ho.smooth.continuous ho.symm he ⟨0,hg⟩
  exact ho.no_pair a b hab

theorem tensor_focusing (hn : 0 < n) (hα : 0 < α) (w : ℝ → ℝ) :
    Thin w ↔ ∀ (S : Tensor) (D : ℝ → Mat n), Smooth S → Symmetric S → conserved S →
      NullTests S → EnergyTests S → UniformContinuous (fun p => contract S p e) →
      Regular (component S) → Controlled w (component S) → Gravity.Plane.Observed D →
      ric D = (fun u => α*component S u 0) → ∀ t, D t = 0 := by
  constructor
  · intro h S D hs _ _ ht _ _ _ hw ho he
    exact no_pair hn hα ho.smooth.continuous ho.symm ho.no_pair he
      (h.often constant_pos hs.continuous_component hw ht.fixed.timelike.local_test patch_fixture)
  intro hp
  by_contra hw
  obtain ⟨S,D,hs,hb,hc,h₁,h₂,_,hu,hr,ht,_,ho,he,hg,_⟩ :=
    obstruction hn hα constant_pos hw
  exact hg (hp S D hs hb hc h₁ h₂ hu hr ht ho he 0)

#print axioms obstruction
#print axioms scalar_focusing
#print axioms tensor_focusing

end Beam
end Gravity.QEI
