import Gpt.RootSmall

/-! Exact classification under uniformly local L¹ curvature control.
The upper implication requires only a budget on the negative part.
Even an arbitrarily small budget on the full absolute value does not
improve the class of universally valid sampling relations. -/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ContDiff

variable {Γ : ℝ → ℝ → Prop} {m C ε : ℝ} {θ Q R : ℝ → ℝ}

theorem UnitBudget.negative_of_abs (hR : Continuous R)
    (h : UnitBudget (fun t => |R t|) C) : UnitBudget (negative R) C := by
  intro a b ha hw
  have hc : Continuous (negative R) := hR.neg.max continuous_const
  refine le_trans (intervalIntegral.integral_mono_on ha
    (hc.intervalIntegrable a b) (hR.abs.intervalIntegrable a b) ?_) (h a b ha hw)
  intro x _
  exact max_le (neg_le_abs _) (abs_nonneg _)

theorem tiny_of_thin_tail (hm : 0 < m) (he : 0 < ε) (ht : ∃ s, ThinStrip (Tail Γ s)) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      UnitBudget (fun t => |isoR m θ t|) ε ∧ Mask Γ (isoR m θ) := by
  obtain ⟨s,h⟩ := ht
  obtain ⟨θ,hd,hu,r,δ,hδ,H⟩ := ThinStrip.tiny_mask hm he h
  refine ⟨θ,hd,hu,max r s,δ,hδ,?_⟩
  rintro u v ⟨huv,hl,hr⟩
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hl
  obtain ⟨hr,hr'⟩ := max_le_iff.mp hr
  exact H u v ⟨⟨huv,hl',hr'⟩,hl,hr⟩

theorem detectsL1_iff (hm : 0 < m) :
    DetectsL1 m Γ ↔ ∀ s, ¬ ThinStrip (Tail Γ s) := by
  refine ⟨?_,detectsL1_of_no_thin⟩
  intro hd s h
  obtain ⟨θ,ht,hu,r,δ,hδ,H⟩ := tiny_of_thin_tail hm zero_lt_one ⟨s,h⟩
  have ho := shear_free hm ht
  obtain ⟨u,v,huv,hp⟩ := hd _ _ _ ho ⟨1,hu.negative_of_abs ho.ric⟩ 0 δ r
    (by simpa [cost,cut])
  exact (H u v huv).not_gt hp

theorem DetectsL1.rigidity (hd : DetectsL1 m Γ) (h : Optical m θ Q R)
    (hb : ∃ C, UnitBudget (negative R) C)
    (hs : SampledANCC Γ R) : (∀ t, Q t = 0) ∧ (∀ t, θ t = 0) ∧ (∀ t, R t = 0) := by
  have hQ : ∀ t, Q t = 0 := by
    by_contra! hne
    obtain ⟨a, _, hp⟩ := h.nonzero_cost hne
    obtain ⟨r, hr⟩ := hs (cost Q a / 2) (by linarith)
    obtain ⟨u, v, huv, hlt⟩ := hd θ Q R h hb a (-(cost Q a / 2)) r (by linarith)
    exact (not_lt.mpr (hr u v huv)) hlt
  have hθ : ∀ t, θ t = 0 := by
    intro t
    have le := h.trace t
    rw [hQ, mul_zero] at le
    exact sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))
  refine ⟨hQ, hθ, ?_⟩
  intro t
  have hz : HasDerivAt θ 0 t := by
    rw [show θ = fun _ => 0 from funext hθ]
    exact hasDerivAt_const _ _
  have he := (h.ray t).unique hz
  linarith [hQ t]

theorem rigidityL1_iff (hm : 0 < m) (hc : Cofinal Γ) (hC : 0 < C) :
    (∀ θ Q R, Optical m θ Q R → UnitBudget (fun t => |R t|) C →
      SampledANCC Γ R → ∀ t, R t = 0) ↔ ∀ s, ¬ ThinStrip (Tail Γ s) := by
  refine ⟨?_,fun h _ _ _ ho hb hs =>
    ((detectsL1_of_no_thin h).rigidity ho ⟨C,hb.negative_of_abs ho.ric⟩ hs).2.2⟩
  intro hr s h
  obtain ⟨θ,hθ,hu,h⟩ := tiny_of_thin_tail hm hC ⟨s,h⟩
  obtain ⟨t,ht⟩ := h.nonzero hc
  exact ht (hr _ _ _ (shear_free hm hθ) hu h.sampled t)

theorem rigidityNegL1_iff (hm : 0 < m) (hc : Cofinal Γ) (hC : 0 < C) :
    (∀ θ Q R, Optical m θ Q R → UnitBudget (negative R) C →
      SampledANCC Γ R → ∀ t, R t = 0) ↔ ∀ s, ¬ ThinStrip (Tail Γ s) := by
  refine ⟨?_,fun h _ _ _ ho hb hs =>
    ((detectsL1_of_no_thin h).rigidity ho ⟨C,hb⟩ hs).2.2⟩
  intro hr
  exact (rigidityL1_iff hm hc hC).mp
    (fun _ _ _ ho hb => hr _ _ _ ho (hb.negative_of_abs ho.ric))

#print axioms detectsL1_iff
#print axioms rigidityL1_iff
#print axioms rigidityNegL1_iff
end Gravity
