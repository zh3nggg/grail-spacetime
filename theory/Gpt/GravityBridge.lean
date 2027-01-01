import Gpt.GravityFlat
import Gpt.GravityAuditPath

/-!
Sharpness for each fixed monotone cutoff path, including intervals
where either endpoint stops. See Zhang and Zhou, arXiv:2608.29556v4,
Proposition 1 and Appendix B. This tests each path against *all* rays.
-/
noncomputable section
namespace Gravity
open Filter MeasureTheory Set
open scoped ContDiff

variable {Γ : ℝ → ℝ → Prop} {U V : ℝ → ℝ} {m ε : ℝ}

theorem flat_rigidity_iff (hm : 0 < m) (hc : Cofinal Γ) :
    (∀ a H ρ p, Flat m a H ρ p → SampledANCC Γ (nullSource a ρ p) → ∀ t, ρ t = 0)
      ↔ Detects m Γ := by
  refine ⟨?_, fun hd _ _ _ _ h hs => (h.static hd hs).2.2.1⟩
  intro hr
  rw [detects_iff hm]
  intro s hs
  obtain ⟨a, H, ρ, p, h, _, _, _, _, _, _, ⟨t, ht⟩, hmask, _⟩ :=
    flat_mask hm zero_lt_one hc ⟨s, hs⟩
  exact ht.ne' (hr a H ρ p h hmask.sampled t)

/-- Under monotonicity on [0,∞), the two formulas for a sampled lower
limit agree (path parameter versus minimum endpoint depth). -/
theorem path_sampled_iff {R : ℝ → ℝ}
    (mU : MonotoneOn U (Ici 0)) (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    SampledANCC (pathTrace U V) R ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, -ε ≤ cut R (U s) (V s) := by
  constructor
  · intro hs ε hε
    obtain ⟨r, hr⟩ := hs ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ), eU.eventually (eventually_ge_atTop r),
      eV.eventually (eventually_ge_atTop r)] with s h0 hu hv
    exact hr _ _ ⟨⟨s, h0, rfl, rfl⟩, hu, hv⟩
  · intro he ε hε
    obtain ⟨t, ht⟩ := eventually_atTop.mp (he ε hε)
    refine ⟨U (max 0 t) + 1, ?_⟩
    rintro u v ⟨⟨s, h0, rfl, rfl⟩, hu, _⟩
    apply ht
    by_contra! h
    have le := mU h0 (le_max_left 0 t) (h.le.trans (le_max_right 0 t))
    linarith

theorem path_detects_iff (hm : 0 < m)
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    (pU : 0 ≤ U 0) (pV : 0 ≤ V 0)
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop) :
    Detects m (pathTrace U V) ↔ ¬ IntegrableOn (cutoffWeight U V) (Ici (0:ℝ)) := by
  have pos : ∀ u v, pathTrace U V u v → 0 ≤ u ∧ 0 ≤ v := by
    rintro u v ⟨s, hs, rfl, rfl⟩
    exact ⟨pU.trans (mU (mem_Ici.mpr le_rfl) hs hs),
      pV.trans (mV (mem_Ici.mpr le_rfl) hs hs)⟩
  rw [detects_iff_no_strip hm pos,
      pathTrace_closedStrip_iff_integrableOn_weight hU hV mU mV eU eV]

/-- Every path of finite harmonic length admits a smooth nonstatic
flat FLRW mask, without any restriction on how the stopping sets look. -/
theorem path_finite_flat_mask (hm : 0 < m) (hε : 0 < ε)
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (mU : MonotoneOn U (Ici 0)) (mV : MonotoneOn V (Ici 0))
    (eU : Tendsto U atTop atTop) (eV : Tendsto V atTop atTop)
    (hw : IntegrableOn (cutoffWeight U V) (Ici (0:ℝ))) :
    ∃ a H ρ p : ℝ → ℝ, Flat m a H ρ p ∧
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ p ∧
      (∀ t, Real.exp (-ε) < a t ∧ a t < Real.exp ε) ∧ (∃ t, 0 < ρ t) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in atTop, δ ≤ cut (nullSource a ρ p) (U s) (V s)) ∧
      Disconjugate (tidal m (nullSource a ρ p)) := by
  have hs := (pathTrace_closedStrip_iff_integrableOn_weight hU hV mU mV eU eV).mpr hw
  obtain ⟨A, B, hA, hB, mA, mB, cov⟩ := hs
  have hs' : ClosedStrip (Tail (pathTrace U V) 0) :=
    ⟨A, B, hA, hB, mA, mB, fun u v huv => cov u v huv.1⟩
  obtain ⟨a, H, ρ, p, hh, ca, ch, cρ, cp, hbound, _, hpos, ⟨r, δ, hd, ht⟩, hj⟩ :=
    flat_mask hm hε (pathTrace_cofinal eU eV) ⟨0, hs'⟩
  refine ⟨a, H, ρ, p, hh, ca, ch, cρ, cp, hbound, hpos, ⟨δ, hd, ?_⟩, hj⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), eU.eventually (eventually_ge_atTop r),
    eV.eventually (eventually_ge_atTop r)] with s h0 hu hv
  exact ht _ _ ⟨⟨s, h0, rfl, rfl⟩, hu, hv⟩

end Gravity
