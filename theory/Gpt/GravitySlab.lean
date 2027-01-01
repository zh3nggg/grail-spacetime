import Gpt.GravityOptical

/-!
Scalar fields on a compact segment of an affine geodesic. The optical
equations and inequalities are imposed only there. An auxiliary global
completion may change the Ricci field everywhere outside the segment.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory

structure Slab (m L : ℝ) (θ Q R : ℝ → ℝ) : Prop where
  dim : 0 < m
  bulk : ContinuousOn Q (Icc (-L) L)
  ric : ContinuousOn R (Icc (-L) L)
  trace : ∀ t ∈ Icc (-L) L, θ t ^ 2 ≤ m * Q t
  ray : ∀ t ∈ Icc (-L) L, HasDerivAt θ (-(R t + Q t)) t

variable {m L : ℝ} {θ Q R : ℝ → ℝ}

theorem Optical.slab (h : Optical m θ Q R) (L : ℝ) : Slab m L θ Q R :=
  ⟨h.dim, h.bulk.continuousOn, h.ric.continuousOn, fun t _ => h.trace t, fun t _ => h.ray t⟩

theorem Slab.completion (h : Slab m L θ Q R) (hL : 0 ≤ L) :
    ∃ f q r, Optical m f q r ∧ EqOn θ f (Icc (-L) L) ∧ EqOn Q q (Icc (-L) L) ∧
      EqOn R r (Icc (-L) L) := by
  let π (t : ℝ) := max (-L) (min L t)
  have hc : Continuous π := continuous_const.max (continuous_const.min continuous_id')
  have hm : ∀ t, π t ∈ Icc (-L) L :=
    fun t => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have he : ∀ t ∈ Icc (-L) L, π t = t := fun t ht =>
    (by simp only [π, min_eq_right ht.2, max_eq_right ht.1])
  let D (t : ℝ) := -(R (π t) + Q (π t))
  have cb : Continuous (Q ∘ π) := h.bulk.comp_continuous hc hm
  have cd : Continuous D := ((h.ric.comp_continuous hc hm).add cb).neg
  let f (t : ℝ) := θ (-L) + ∫ s in -L..t, D s
  have cf : Continuous f := continuous_const.add (primitive_cont cd _)
  have ef : EqOn θ f (Icc (-L) L) := by
    intro t ht
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := t)
      (f := θ) (f' := D) (fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        have hsl : s ∈ Icc (-L) L := ⟨hs.1, hs.2.trans ht.2⟩
        simpa only [D, he s hsl] using h.ray s hsl) (cd.intervalIntegrable _ _)
    unfold f
    linarith
  let q (t : ℝ) := max (Q (π t)) (f t ^ 2 / m)
  have cq : Continuous q := cb.max ((cf.pow 2).div_const m)
  have eq : EqOn Q q (Icc (-L) L) := by
    intro t ht
    have hh : θ t ^ 2 / m ≤ Q t := (div_le_iff₀' h.dim).mpr (h.trace t ht)
    simp only [q, he t ht, ← ef ht, max_eq_left hh]
  let r (t : ℝ) := -D t - q t
  refine ⟨f, q, r, ⟨h.dim, cq, cd.neg.sub cq, fun t => ?_, fun t => ?_⟩, ef, eq, ?_⟩
  · exact (div_le_iff₀' h.dim).mp (le_max_right _ _)
  · rw [show -(r t + q t) = D t by unfold r; ring]
    exact (primitive_hasDeriv cd _ _).const_add _
  · intro t ht
    simp only [r, D, he t ht, ← eq ht]
    ring

theorem eq_cut_of_eqOn {R' : ℝ → ℝ} {u v : ℝ} (he : EqOn R R' (Icc (-L) L))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ L) (hv' : v ≤ L) :
    cut R u v = cut R' u v := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith : -u ≤ v)]
  exact he.mono (Icc_subset_Icc (neg_le_neg hu') hv')

end Gravity
