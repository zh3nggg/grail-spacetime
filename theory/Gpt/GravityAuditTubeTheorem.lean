import Gpt.GravityAuditTubeEinstein
import Gpt.GravityAuditTubeModel
import Gpt.GravityAuditTubeAchronal

/-!
Sharp aperture classification for the two stipulated numerical
worldline inequalities in the metric of the Einstein equation.
No quantum state or curved-spacetime QEI theorem is assumed to exist.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis Real Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {S : MetricField n} {W T : ℝ → ℝ} {α ε : ℝ}

structure Countermodel (W : ℝ → ℝ) (α ε : ℝ) (D : ℝ → Mat n)
    (S : MetricField n) : Prop where
  smooth : ContDiff ℝ ∞ D
  symm : ∀ t, (D t).IsSymm
  metric : Brinkmann (g D) (inverse D)
  partials : AllPartials (g D) (inverse D)
  complete : Complete (g D) (inverse D)
  no_pairs : AllDisconjugate (g D) (inverse D)
  causal : CausalOrder (g D)
  diamonds : CompactDiamonds (g D)
  ray : nullRay (g D) (inverse D) (axis n) (fun _ => tangent n)
  connectors : NullConnectors D
  curvature : rayTidal (g D) (inverse D) (axis n) (fun _ => tangent n) = D
  active : generic (g D) (inverse D)
  no_focus : ¬ AxisFocal D
  conserved : Conserved (g D) (inverse D) S
  symmetric : ∀ p i j, S p i j = S p j i
  traceless : ∀ p, contraction (inverse D) S p = 0
  equation : EinsteinPair α D S
  null : NullLaw W D S
  energy : EnergyLaw W D S
  flat_outside : ∀ t, 2 < |t| → D t = 0
  zero_outside : ∀ p, 2 < |p u| → ∀ i j, S p i j = 0
  finite : Integrable (along S)
  small : (∫ t, |along S t|) < ε
  violation : (∫ t, along S t) < 0

theorem Example.geometric (h : Example W α ε D T) (hα : 0 < α) :
    Countermodel W α ε D (radiation T) := by
  have hd := h.observed.smooth
  have hs := h.observed.symm
  have hc := hd.differentiable (by simp)
  have ha := h.observed.no_pair
  have hm : Brinkmann (g D) (inverse D) := ⟨D,hd,hs,rfl,rfl⟩
  have hall := (all_disconjugate_iff hc hs).mpr ha
  have hcomp := hm.causal_characterization.1.mp hall
  have horder := (hm.causal_characterization.2 hcomp).1
  have hne : ∃ t, D t ≠ 0 := by
    by_contra! hz
    have ht : T = 0 := by
      funext t
      have hh : (D t).trace = α*T t := congrFun h.trace t
      rw [hz,Matrix.trace_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hα.ne'
    have hh := h.negative
    simp [ht] at hh
  have hk : HasCompactSupport T := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2))
    exact fun t hh => abs_le.mp (le_of_not_gt (fun h' => hh (h.support t h').2))
  obtain ⟨B,hB⟩ := (whole_iff_disconjugate hd.continuous hs).mpr ha
  refine ⟨hd,hs,hm,all_partials (hd.of_le (by simp)) hs,hm.complete,hall,horder,hcomp,
    axis_ray hc hs,height_rigidity hd.continuous hB,axis_tidal hc hs,
    (generic_iff hc hs).mpr hne,?_,radiation_regular hc hs h.source,?_,
    radiation_traceless D T,(radiation_pair_iff hc hs).mpr h.trace,h.null,h.energy,
    fun t ht => (h.support t ht).1,?_,?_,?_,?_⟩
  · intro hn
    obtain ⟨a,b,hc'⟩ := (focal_iff hc hs).mp hn
    exact ha a b hc'
  · intro p i j
    cases i <;> cases j <;> rfl
  · intro p hp i j
    cases i <;> cases j <;> simp [radiation,(h.support _ hp).2]
  · rw [along_radiation]
    exact h.source.continuous.integrable_of_hasCompactSupport hk
  · rw [along_radiation]
    exact h.absolute
  · rw [along_radiation]
    exact h.negative

theorem Countermodel.refutes (h : Countermodel W α ε D S) : ¬ Forces n α W :=
  fun hf => h.no_focus (hf D S h.smooth h.symm h.equation (Or.inl h.null) h.active)

theorem width_dichotomy (hn : 0 < n) (hα : 0 < α) (hw : Continuous W)
    (hW : ∀ t, 0 < W t) :
    (Wide W ↔ Forces n α W) ∧
    (¬ Wide W ↔ ∀ ε > 0, ∃ (D : ℝ → Mat n) (S : MetricField n), Countermodel W α ε D S) := by
  have hf : Wide W → Forces n α W := fun h => h.forces hW hn hα
  have hr : ¬ Wide W → ∀ ε > 0, ∃ (D : ℝ → Mat n) (S : MetricField n),
      Countermodel W α ε D S := by
    intro h ε he
    obtain ⟨D,T,ht⟩ := example_of_narrow hn hα he hw hW h
    exact ⟨D,radiation T,ht.geometric hα⟩
  refine ⟨⟨hf,fun h => Classical.byContradiction fun h' => ?_⟩,⟨hr,fun h h' => ?_⟩⟩
  · obtain ⟨D,S,ht⟩ := hr h' 1 zero_lt_one
    exact ht.refutes h
  · obtain ⟨D,S,ht⟩ := h 1 zero_lt_one
    exact ht.refutes (hf h')

end Gravity.Tube
