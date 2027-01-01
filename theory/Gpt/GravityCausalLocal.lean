import Gpt.GravityCausalCurve

/-!
A future causal path between two events stays in the corresponding
closed phase interval. This locality needs no regularity or
disconjugacy assumption on the wave profile.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}

theorem causal_phase_interval {G : MetricField n} {P : ℝ → Point n} {a b t : ℝ}
    (hP : AbsolutelyContinuousOnInterval P a b)
    (ht : ∀ᵐ r ∂volume.restrict (Icc a b), ∃ k, HasDerivAt P k r ∧ future G (P r) k)
    (h : t ∈ Icc a b) : P t u ∈ Icc (P a u) (P b u) := by
  have hm {s r : ℝ} (hs : a ≤ s) (hr : r ≤ b) (h₁ : s ≤ r) : Reach G (P s) (P r) := by
    have hh := Icc_subset_Icc hs hr
    refine ⟨s,r,P,h₁,rfl,rfl,hP.mono ?_,ae_mono (Measure.restrict_mono_set _ hh) ht⟩
    rwa [uIcc_of_le h₁,uIcc_of_le (hs.trans (h₁.trans hr))]
  exact ⟨(hm le_rfl h.2 h.1).u_le,(hm h.1 le_rfl h.2).u_le⟩

theorem Reach.replace_on (h : Reach (g D) p q)
    (he : EqOn D E (Icc (p u) (q u))) : Reach (g E) p q := by
  obtain ⟨a,b,P,hab,rfl,rfl,hP,ht⟩ := h
  refine ⟨a,b,P,hab,rfl,rfl,hP,?_⟩
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc] with t hs hm
  obtain ⟨k,hk,hf⟩ := hs
  have hh := he (causal_phase_interval hP ht hm)
  refine ⟨k,hk,hf.1,?_,hf.2.2⟩
  simpa only [pair_formula,profile,hh] using hf.2.1

theorem reach_eq_on (he : EqOn D E (Icc (p u) (q u))) :
    Reach (g D) p q ↔ Reach (g E) p q :=
  ⟨fun h => h.replace_on he,fun h => h.replace_on he.symm⟩

end Gravity.Plane
