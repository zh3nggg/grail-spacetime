import Gpt.GravitySpectralSharp
import Gpt.RootIntegrability

/-!
The uniform-width criterion suffices directly for continuous symmetric
tidal systems in any positive dimension. There is no global beam input.
The local test at a single nonzero component uses the finite-interval
argument of GravityProbeTest.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory Filter
open scoped Topology

variable {m a ε : ℝ} {R D : ℝ → ℝ}

theorem UniformWidth.large (ht : UniformWidth R) (he : 0 < ε) :
    ∀ s, ¬ ClosedStrip (Tail (fun u v => -ε ≤ cut R u v) s) := by
  rintro s ⟨A,B,hA,hB,ma,mb,h⟩
  obtain ⟨d,hd,hf⟩ := ht ε he
  obtain ⟨r,hr⟩ := eventually_avoids_strip hA.measurableSet ma hd
  obtain ⟨t,ht⟩ := eventually_avoids_strip hB.measurableSet mb hd
  obtain ⟨u,v,hu,hv,hq⟩ := hf (max s (max r t))
  obtain ⟨hu,hu'⟩ := max_lt_iff.mp hu
  obtain ⟨hv,hv'⟩ := max_lt_iff.mp hv
  obtain ⟨x,hx,hxa⟩ := hr u (max_lt_iff.mp hu').1
  obtain ⟨y,hy,hyb⟩ := ht v (max_lt_iff.mp hv').2
  exact (h x y ⟨hq x hx y hy,hu.le.trans hx.1,hv.le.trans hy.1⟩).elim hxa hyb

theorem UniformWidth.vanishing (ht : UniformWidth R) (hm : 0 < m) (hR : Continuous R)
    (ha : 0 ≤ a) (he : 0 < ε) :
    ∃ L, a ≤ L ∧ ∀ T, L ≤ T → ∀ θ Q, Slab m T θ Q R → cost Q a < ε := by
  have hh := ht.large (show 0 < ε/2 by linarith)
  obtain ⟨L,hL,h⟩ := finite_test_of_no_strip hm hh R hR 0 (-(ε/2))
    (fun _ _ h => h.1) a ha (ε/2) (by linarith)
  exact ⟨L,hL,fun T hT θ Q ho => by linarith [h T hT θ Q ho]⟩

theorem UniformWidth.probe_nonpos (ht : UniformWidth R) (hm : 0 < m)
    (hR : Continuous R) (hD : Continuous D)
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
  obtain ⟨L, hL, van⟩ := ht.vanishing hm hR ha hε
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

theorem UniformWidth.probe_zero (ht : UniformWidth R) (hm : 0 < m)
    (hR : Continuous R) (hD : Continuous D)
    (hb : ArbitraryBeams m R D) (x : ℝ) : D x = 0 := by
  have h₁ := ht.probe_nonpos hm hR hD hb x
  have h₂ : -D x ≤ 0 := ht.probe_nonpos hm hR hD.neg hb.neg x
  linarith

namespace Parallel
open Matrix
open scoped Matrix.Norms.Operator

theorem focus_of_uniform_width {n : ℕ} {D : ℝ → Mat n} (hn : 0 < n)
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (ht : UniformWidth (ric D))
    (hg : ∃ t, D t ≠ 0) : Target D := by
  apply target_of_not_long hD hs
  intro hl
  obtain ⟨x,hx⟩ := hg
  apply hx
  ext i j
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : Continuous (fun t => D t i j) :=
    (eval i j).continuous_of_finiteDimensional.comp hD
  apply ht.probe_zero hm (ric_cont hD) hc _ x
  intro L hL
  obtain ⟨T,hl,B,ho⟩ := hl L
  exact ⟨T,hl,_,_,_,ho.slab hn hD,ho.probe hn i j⟩

theorem focus_of_short_lower {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}
    (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hc : Cofinal Γ) (hu : ShortLower (ric D)) (ha : SampledANCC Γ (ric D))
    (hg : ∃ t, D t ≠ 0) : Target D := by
  refine focus_of_uniform_width hn hD hs
    (FarPairs.uniform_of_tail_lower ?_ (ric_cont hD) hu.tails) hg
  intro ε he s
  obtain ⟨r,h⟩ := ha ε he
  obtain ⟨u,v,hh,hu,hv⟩ := hc (max r (s+1))
  obtain ⟨hur,hu⟩ := max_le_iff.mp hu
  obtain ⟨hvr,hv⟩ := max_le_iff.mp hv
  exact ⟨u,v,by linarith,by linarith,h u v ⟨hh,hur,hvr⟩⟩

#print axioms focus_of_uniform_width
#print axioms focus_of_short_lower
end Parallel
end Gravity
