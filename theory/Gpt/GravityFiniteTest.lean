import Gpt.GravityLevels
import Gpt.GravitySlab
import Gpt.GravityWitness

/-!
Arbitrarily long finite beams suffice. The radius is fixed before the
optical data are chosen and is uniform in all beams with the given
Ricci contraction on the inspected interval. Prompted by the two-ended
finite-beam estimate in OpenAI/math family 390 VI, lemma longlight.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory

def FiniteTest (m : ℝ) (Γ : ℝ → ℝ → Prop) : Prop :=
  ∀ R : ℝ → ℝ, Continuous R → ∀ r b, (∀ u v, Tail Γ r u v → b ≤ cut R u v) →
  ∀ a : ℝ, 0 ≤ a → ∀ ε : ℝ, 0 < ε → ∃ L, a ≤ L ∧
  ∀ T, L ≤ T → ∀ θ Q, Slab m T θ Q R → cost Q a < ε-b

variable {F R : ℝ → ℝ} {a k m c : ℝ} {Γ : ℝ → ℝ → Prop}

theorem Ample.avoid (h : Ample F a k c) :
    ∃ L, a ≤ L ∧ ∀ A : Set ℝ, volume A ≤ ENNReal.ofReal k →
      ∃ x ∈ Icc a L, c ≤ F x ∧ x ∉ A := by
  obtain ⟨L, hl, hh⟩ := h
  refine ⟨L, hl, ?_⟩
  intro A hA
  by_contra! h
  have sub : layer F a c ∩ Icc a L ⊆ A := fun x hx => h x hx.2 hx.1.2
  exact hh.not_ge ((measure_mono sub).trans hA)

theorem finite_test_of_no_strip (hm : 0 < m) (hΓ : ∀ s, ¬ ClosedStrip (Tail Γ s)) :
    FiniteTest m Γ := by
  intro R hR r b hb a ha ε hε
  let d := ε/3
  have hd : 0 < d := by unfold d; linarith
  have he : ∀ u v, Tail Γ (max a r) u v → b ≤ leftPrim R u + rightPrim R v := by
    rintro u v ⟨h, hu, hv⟩
    rw [split_prim hR]
    exact hb u v ⟨h, (le_max_right _ _).trans hu, (le_max_right _ _).trans hv⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := ample_pair (hΓ (max a r))
    (leftPrim_cont hR) (rightPrim_cont hR) he (div_pos hm hd) hd
  obtain ⟨M, hM, left⟩ := hx.avoid
  obtain ⟨N, _, right⟩ := hy.avoid
  have hL : a ≤ max M N := ((le_max_left _ _).trans hM).trans (le_max_left _ _)
  refine ⟨max M N, hL, ?_⟩
  intro T hT θ Q h
  have ht := hL.trans hT
  obtain ⟨f, q, s, ho, _, eq, es⟩ := h.completion (ha.trans ht)
  obtain ⟨A, B, _, _, hA, hB, cov⟩ := ho.strip_bound a hd hd
  obtain ⟨u, ⟨hu, hu'⟩, h1, h2⟩ := left A hA
  obtain ⟨v, ⟨hv, hv'⟩, h3, h4⟩ := right B hB
  have au := (le_max_left _ _).trans hu
  have av := (le_max_left _ _).trans hv
  have ut := (hu'.trans (le_max_left _ _)).trans hT
  have vt := (hv'.trans (le_max_right _ _)).trans hT
  have hc : cost Q a = cost q a := eq_cut_of_eqOn eq ha ha ht ht
  have hc' : cut R u v = cut s u v := eq_cut_of_eqOn es (ha.trans au) (ha.trans av) ut vt
  by_contra! hn
  apply (not_or.mpr ⟨h2, h4⟩)
  apply cov u v au av
  rw [← hc, ← hc', ← split_prim hR]
  unfold d at *
  linarith

theorem finite_test_iff (hm : 0 < m) :
    FiniteTest m Γ ↔ ∀ s, ¬ ClosedStrip (Tail Γ s) := by
  refine ⟨?_, finite_test_of_no_strip hm⟩
  intro ht r h
  obtain ⟨θ, hd, _, _, _, _, s, δ, hδ, he⟩ := smooth_mask hm zero_lt_one ⟨r, h⟩
  have ho := shear_free hm hd
  obtain ⟨L, _, hl⟩ := ht _ ho.ric s δ he 0 le_rfl δ hδ
  simpa only [cost, cut, neg_zero, intervalIntegral.integral_same, sub_self, lt_self_iff_false]
    using hl L le_rfl _ _ (ho.slab L)

theorem FiniteTest.vanishing (ht : FiniteTest m Γ) (hR : Continuous R)
    (hs : SampledANCC Γ R) (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, a ≤ L ∧ ∀ T, L ≤ T → ∀ θ Q, Slab m T θ Q R → cost Q a < ε := by
  obtain ⟨r, hr⟩ := hs (ε/2) (by linarith)
  obtain ⟨L, hL, hh⟩ := ht R hR r _ hr a ha (ε/2) (by linarith)
  exact ⟨L, hL, fun T hT θ Q ho => by linarith [hh T hT θ Q ho]⟩

end Gravity
