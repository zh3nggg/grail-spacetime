import Gpt.GravityPicone
import Gpt.GravityDoslyGlobal
import Gpt.GravitySampledOrder
import Gpt.GravityOrder
import Gpt.GravityGap

/-!
For real continuous symmetric systems any one conjugate pair
already implies the two-sided common-window property. This is a
Picone/vertex consequence independent of the sampling criterion.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter
open scoped Matrix.Norms.Operator

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

def Bilateral (D : ℝ → Mat n) : Prop :=
  ∃ L : ℝ, 0 < L ∧
    (∀ a, a < -L → ∃ t ∈ Icc (-L) L, Conjugate D a t) ∧
    (∀ b, L < b → ∃ t ∈ Icc (-L) L, Conjugate D t b)

theorem Bilateral.target (h : Bilateral D) : Target D := by
  obtain ⟨L,hL,h,_⟩ := h
  exact ⟨L,hL,h⟩

theorem bilateral_iff_pair (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    Bilateral D ↔ ∃ a b, Conjugate D a b := by
  refine ⟨fun h => h.target.exists_pair,?_⟩
  rintro ⟨a,b,hab⟩
  have hr : Continuous (fun t => D (-t)) := hD.comp continuous_id'.neg
  have hh : ∀ t : ℝ, (D (-t)).IsSymm := fun t => hs (-t)
  obtain ⟨p,hp,h₁⟩ := target_of_not_long hD hs
    ((conjugate_iff_not_long hD hs).mp ⟨a,b,hab⟩)
  obtain ⟨q,hq,h₂⟩ := target_reflection hD (target_of_not_long hr hh
    ((conjugate_iff_not_long hr hh).mp ⟨-b,-a,hab.reflect hD⟩))
  refine ⟨max p q, hp.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    have le : p ≤ max p q := le_max_left _ _
    obtain ⟨t,ht,he⟩ := h₁ x (hx.trans_le (neg_le_neg le))
    exact ⟨t,Icc_subset_Icc (neg_le_neg le) le ht,he⟩
  · intro x hx
    have le : q ≤ max p q := le_max_right _ _
    obtain ⟨t,ht,he⟩ := h₂ x (le.trans_lt hx)
    exact ⟨t,Icc_subset_Icc (neg_le_neg le) le ht,he⟩

theorem bilateral_iff_target (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    Bilateral D ↔ Target D :=
  ⟨Bilateral.target, fun h => (bilateral_iff_pair hD hs).mpr h.exists_pair⟩

theorem bilateral_trace_iff (hn : 0 < n) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      SampledANCC Γ (ric D) → (∃ t, D t ≠ 0) → Bilateral D) ↔
      ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  rw [← universal_iff hn]
  exact ⟨fun h D hD hs hA hg => (h D hD hs hA hg).target.exists_pair,
    fun h D hD hs hA hg => (bilateral_iff_pair hD hs).mpr (h D hD hs hA hg)⟩

theorem bilateral_multiplicity_iff (hk : 0 < k) (hn : k ≤ n) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) → KWeak Γ k D →
      finrank ℝ (common D) < k → Bilateral D) ↔ ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  rw [← multiplicity_window_iff hk hn]
  exact ⟨fun h D hD hs hA hg => (h D hD hs hA hg).target,
    fun h D hD hs hA hg => (bilateral_iff_target hD hs).mpr (h D hD hs hA hg)⟩

theorem dosly_bilateral (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : 0 < twoEnded hn hD hs) : Bilateral D :=
  (bilateral_iff_pair hD hs).mpr (dosly_conjugate hn hD hs h)

end Gravity.Parallel
