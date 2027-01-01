import Gpt.GravityFiniteTest
import Gpt.GravityProbe

/-!
Contrapositive of focusing on the line. An arbitrarily long beam
alternative is tested against one fixed continuous component D. No
pointwise curvature sign assumption, global beam, or matrix limit.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory Filter
open scoped Topology

def ArbitraryBeams (m : ℝ) (R D : ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∃ T, L ≤ T ∧ ∃ θ Q f, Slab m T θ Q R ∧ Probe m T Q f D

variable {m : ℝ} {Γ : ℝ → ℝ → Prop} {R D : ℝ → ℝ}

theorem ArbitraryBeams.neg (h : ArbitraryBeams m R D) : ArbitraryBeams m R (-D) := by
  intro L hl
  obtain ⟨T, ht, θ, Q, f, ho, hp⟩ := h L hl
  exact ⟨T, ht, θ, Q, -f, ho, hp.neg⟩

theorem FiniteTest.probe_nonpos (ht : FiniteTest m Γ) (hm : 0 < m)
    (hR : Continuous R) (hs : SampledANCC Γ R) (hD : Continuous D)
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
  obtain ⟨L, hL, van⟩ := ht.vanishing hR hs ha hε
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

theorem FiniteTest.probe_zero (ht : FiniteTest m Γ) (hm : 0 < m)
    (hR : Continuous R) (hs : SampledANCC Γ R) (hD : Continuous D)
    (hb : ArbitraryBeams m R D) (x : ℝ) : D x = 0 := by
  have h₁ := ht.probe_nonpos hm hR hs hD hb x
  have h₂ : -D x ≤ 0 := ht.probe_nonpos hm hR hs hD.neg hb.neg x
  linarith

theorem finite_rigidity_iff (hm : 0 < m) (hc : Cofinal Γ) :
    (∀ R, Continuous R → SampledANCC Γ R →
      (∀ L : ℝ, 0 ≤ L → ∃ T, L ≤ T ∧ ∃ θ Q, Slab m T θ Q R) → ∀ t, R t = 0)
      ↔ ∀ s, ¬ ClosedStrip (Tail Γ s) := by
  constructor
  · intro h
    rw [← detects_iff hm, ← rigidity_iff hm hc]
    exact fun θ Q R ho hs => h R ho.ric hs fun L _ => ⟨L, le_rfl, θ, Q, ho.slab L⟩
  · intro h R hr hs ha
    apply (finite_test_of_no_strip hm h).probe_zero hm hr hs hr
    intro L hl
    obtain ⟨T, ht, θ, Q, ho⟩ := ha L hl
    exact ⟨T, ht, θ, Q, θ, ho, ho.probe⟩

end Gravity
