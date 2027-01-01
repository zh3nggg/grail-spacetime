import Gpt.RootFinite
import Gpt.GravityProbeTest

/-! A local tidal test under control of the negative trace alone. -/
noncomputable section
namespace Gravity
open Set MeasureTheory Filter
open scoped Topology
variable {m : ℝ} {Γ : ℝ → ℝ → Prop} {R D : ℝ → ℝ}

theorem FiniteTestL1.probe_nonpos (ht : FiniteTestL1 m Γ) (hm : 0 < m)
    (hR : Continuous R) (huN : ∃ C, UnitBudget (negative R) C) (hs : SampledANCC Γ R) (hD : Continuous D)
    (hb : ArbitraryBeams m R D) (x : ℝ) : D x ≤ 0 := by
  by_contra! h
  let c := D x / 2
  have hc : 0 < c := by unfold c; linarith
  have hn : {t | c < D t} ∈ 𝓝[≥] x :=
    mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const hD).mem_nhds (show c < D x by unfold c; linarith))
  obtain ⟨u, hu, he⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hn
  let r := (u-x)/3
  have hr : 0 < r := by unfold r; linarith
  have her : ∀ t ∈ Icc x (x+3*r), c ≤ D t := by
    intro t ht
    rw [show x+3*r=u by unfold r; ring] at ht
    exact (show c < D t from he ht).le
  let a := max |x| |u|
  have ha : 0 ≤ a := (abs_nonneg _).trans (le_max_left _ _)
  have hx : -a ≤ x := (neg_le_neg (le_max_left |x| |u|)).trans (neg_abs_le x)
  have hy : x+3*r ≤ a := by
    rw [show x+3*r=u by unfold r; ring]
    exact (le_abs_self u).trans (le_max_right _ _)
  let ε := min (r * (c*r/4)^2 / m) (c*r/4)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨L, hL, van⟩ := ht.vanishing hR huN hs ha hε
  obtain ⟨T, hT, θ, Q, f, ho, hp⟩ := hb L (ha.trans hL)
  obtain ⟨_, q, _, aux, _, eq, _⟩ := ho.completion (ha.trans (hL.trans hT))
  have hp' : Probe m T q f D := by
    intro t hh
    rw [← eq hh]
    exact hp t hh
  have hc' : cost Q a = cost q a := eq_cut_of_eqOn eq ha ha (hL.trans hT) (hL.trans hT)
  have hsmall := van T hT θ Q ho
  rw [hc'] at hsmall
  exact hsmall.not_ge (hp'.local_bound hm aux.bulk aux.nonneg (hL.trans hT) hx hy hc hr her)

theorem FiniteTestL1.probe_zero (ht : FiniteTestL1 m Γ) (hm : 0 < m)
    (hR : Continuous R) (huN : ∃ C, UnitBudget (negative R) C) (hs : SampledANCC Γ R) (hD : Continuous D)
    (hb : ArbitraryBeams m R D) (x : ℝ) : D x = 0 := by
  have h₁ := ht.probe_nonpos hm hR huN hs hD hb x
  have h₂ : -D x ≤ 0 := ht.probe_nonpos hm hR huN hs hD.neg hb.neg x
  linarith

#print axioms FiniteTestL1.probe_zero
end Gravity
