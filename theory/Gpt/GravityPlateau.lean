import Gpt.GravitySampling
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

/-! Smooth endpoint selectors of finite total cost. -/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter Function
open scoped ContDiff

theorem plateau {A : Set ℝ} (hc : IsClosed A) (hf : volume A ≠ ⊤) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Integrable f ∧ (∀ t, f t ∈ Icc (0:ℝ) 1) ∧
      (∀ t, t ≤ 0 → f t = 0) ∧ (∀ t, t ∈ A → 1 ≤ t → f t = 1) := by
  obtain ⟨U, hU, ho, hu⟩ := A.exists_isOpen_lt_of_lt ⊤ (lt_top_iff_ne_top.mpr hf)
  let V := U ∩ Ioi 0
  have vopen : IsOpen V := ho.inter isOpen_Ioi
  have vfin : volume V ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_left) hu).ne
  have sub : A ∩ Ici 1 ⊆ V := fun x hx => ⟨hU hx.1, show (0:ℝ) < x from lt_of_lt_of_le zero_lt_one hx.2⟩
  obtain ⟨f, hd, hr, hs, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) vopen (hc.inter isClosed_Ici) sub
  have rangeF : ∀ t, f t ∈ Icc (0:ℝ) 1 := fun t => hr (mem_range_self t)
  have he : ∀ x, x ∉ V → f x = 0 := by
    intro x hx
    rw [← hs] at hx
    exact notMem_support.mp hx
  refine ⟨f, hd, ?_, rangeF, ?_, fun x hx h1x => (h1 x).mp ⟨hx, h1x⟩⟩
  · have hg : Integrable (V.indicator (fun _ => (1 : ℝ))) :=
      (integrableOn_const vfin).integrable_indicator vopen.measurableSet
    apply hg.mono' hd.continuous.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (rangeF _).1]
      exact (rangeF _).2
    · simp [he x hx, hx]
  · exact fun x hx => he x (fun h => (not_lt.mpr hx) h.2)

/-- The signed profile may have arbitrarily many narrow peaks, but the
entire function and its square are absolutely integrable. -/
theorem signed_plateaus {Γ : ℝ → ℝ → Prop} (h : ClosedStrip Γ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Integrable f ∧ Integrable (fun t => f t ^ 2) ∧
      (∀ t, |f t| ≤ 1) ∧ (∀ u v, Tail Γ 1 u v → 1 ≤ f (-u) - f v) := by
  obtain ⟨A, B, hA, hB, mA, mB, cover⟩ := h
  obtain ⟨p, pd, pi', pr, p0, p1⟩ := plateau hA mA
  obtain ⟨q, qd, qi, qr, q0, q1⟩ := plateau hB mB
  let f (t : ℝ) := p (-t) - q t
  have fd : ContDiff ℝ ∞ f := (pd.comp contDiff_id.neg).sub qd
  have fi : Integrable f := pi'.comp_neg.sub qi
  have fb : ∀ t, |f t| ≤ 1 := by
    intro t
    unfold f
    exact abs_le.mpr ⟨by linarith [(pr (-t)).1, (qr t).2], by linarith [(pr (-t)).2, (qr t).1]⟩
  refine ⟨f, fd, fi, ?_, fb, ?_⟩
  · apply fi.norm.mono' (fd.continuous.pow 2).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    change ‖f t ^ 2‖ ≤ ‖f t‖
    rw [norm_pow, Real.norm_eq_abs, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (fb t)
  · rintro u v ⟨huv, hu, hv⟩
    unfold f
    rw [neg_neg, q0 (-u) (by linarith), p0 (-v) (by linarith)]
    rcases cover u v huv with e | e
    · linarith [p1 u e hu, (qr v).1]
    · linarith [q1 v e hv, (pr u).1]

end Gravity
