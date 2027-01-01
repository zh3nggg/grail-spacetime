import Gpt.GravityAuditBoxes
import Gpt.GravityWitness

/-!
Two quantifier orders for pairs of averaging intervals. The distinction
concerns the *stated* lower-integral conditions along one complete ray.
No Lorentzian no-conjugate-points theorem is assumed here.
-/

noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal

namespace Gravity

def FarRectangle (R : ℝ → ℝ) (ε d r : ℝ) : Prop :=
  ∃ u v : ℝ, r < u ∧ r < v ∧
    ∀ x ∈ Icc u (u + d), ∀ y ∈ Icc v (v + d), -ε ≤ cut R x y

/-- Width is chosen before the depth, separately for every tolerance. -/
def UniformWidth (R : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, FarRectangle R ε d r

/-- Width is chosen after the depth and may shrink without a uniform lower bound. -/
def VariableWidth (R : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, ∃ d : ℝ, 0 < d ∧ FarRectangle R ε d r

/-- One successful endpoint pair arbitrarily far along the two rays. -/
def FarPairs (R : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, ∃ u v : ℝ, r < u ∧ r < v ∧ -ε ≤ cut R u v

/-- Intervals of length at least d in the original affine coordinate. -/
def AffineIntervals (R : ℝ → ℝ) (ε d t₁ t₂ : ℝ) : Prop :=
  ∃ a b c e : ℝ, d ≤ b - a ∧ d ≤ e - c ∧ b < t₁ ∧ t₂ < c ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc c e, -ε ≤ ∫ t in x..y, R t

variable {m ε d r C : ℝ} {θ Q R : ℝ → ℝ}

theorem FarRectangle.affine (h : FarRectangle R ε d r)
    {t₁ t₂ : ℝ} (h₁ : -t₁ ≤ r) (h₂ : t₂ ≤ r) : AffineIntervals R ε d t₁ t₂ := by
  obtain ⟨u, v, hu, hv, hh⟩ := h
  refine ⟨-(u+d), -u, v, v+d, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rintro x ⟨hx, hx'⟩ y hy
  simpa only [cut, neg_neg] using hh (-x) ⟨by linarith, by linarith⟩ y hy

theorem AffineIntervals.far {t₁ t₂ : ℝ} (h : AffineIntervals R ε d t₁ t₂)
    (h₁ : r ≤ -t₁) (h₂ : r ≤ t₂) : FarRectangle R ε d r := by
  obtain ⟨a, b, c, e, hab, hce, hb, hc, hh⟩ := h
  refine ⟨-b, c, by linarith, by linarith, ?_⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  exact hh (-x) ⟨by linarith, by linarith⟩ y ⟨hy, by linarith⟩

theorem uniformWidth_iff_affine :
    UniformWidth R ↔ ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
      ∀ t₁ t₂ : ℝ, t₁ < t₂ → AffineIntervals R ε d t₁ t₂ := by
  constructor
  · intro h ε hε
    obtain ⟨d, hd, H⟩ := h ε hε
    exact ⟨d, hd, fun t₁ t₂ _ => (H (max (-t₁) t₂)).affine (le_max_left _ _) (le_max_right _ _)⟩
  · intro h ε hε
    obtain ⟨d, hd, H⟩ := h ε hε
    refine ⟨d, hd, fun r => ?_⟩
    exact (H (-(|r|+1)) (|r|+1) (by linarith [abs_nonneg r])).far
      (by linarith [le_abs_self r]) (by linarith [le_abs_self r])

theorem variableWidth_iff_affine :
    VariableWidth R ↔ ∀ ε : ℝ, 0 < ε → ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      ∃ d : ℝ, 0 < d ∧ AffineIntervals R ε d t₁ t₂ := by
  constructor
  · intro h ε hε t₁ t₂ _
    obtain ⟨d, hd, H⟩ := h ε hε (max (-t₁) t₂)
    exact ⟨d, hd, H.affine (le_max_left _ _) (le_max_right _ _)⟩
  · intro h ε hε r
    obtain ⟨d, hd, H⟩ := h ε hε (-(|r|+1)) (|r|+1) (by linarith [abs_nonneg r])
    exact ⟨d, hd, H.far (by linarith [le_abs_self r]) (by linarith [le_abs_self r])⟩

theorem UniformWidth.variable (h : UniformWidth R) : VariableWidth R := by
  intro ε hε r
  obtain ⟨d, hd, H⟩ := h ε hε
  exact ⟨d, hd, H r⟩

theorem VariableWidth.farPairs (h : VariableWidth R) : FarPairs R := by
  intro ε hε r
  obtain ⟨d, hd, u, v, hu, hv, H⟩ := h ε hε r
  exact ⟨u, v, hu, hv, H u ⟨le_rfl, le_add_of_nonneg_right hd.le⟩
    v ⟨le_rfl, le_add_of_nonneg_right hd.le⟩⟩

/-- At every prescribed depth the dyadic mask supplies an entire positive-width rectangle. -/
theorem Mask.dyadic_variableWidth (h : Mask dyadicBoxes R) : VariableWidth R := by
  obtain ⟨r₀, δ, hδ, H⟩ := h
  intro ε hε r
  obtain ⟨n, hn⟩ := exists_nat_gt (max r r₀)
  obtain ⟨hr, hr₀⟩ := max_lt_iff.mp hn
  refine ⟨(2⁻¹ : ℝ)^n, by positivity, n, n, hr, hr, ?_⟩
  intro x hx y hy
  exact le_trans (by linarith : -ε ≤ δ)
    (H x y ⟨⟨n, hx, hy⟩, hr₀.le.trans hx.1, hr₀.le.trans hy.1⟩)

theorem eventually_avoids_strip {A : Set ℝ} (mA : MeasurableSet A)
    (a : volume A ≠ ⊤) (hd : 0 < d) :
    ∃ r : ℝ, ∀ u : ℝ, r < u → ∃ x ∈ Icc u (u+d), x ∉ A := by
  let S (r : ℝ) := A ∩ Ici r
  have sm : ∀ r, NullMeasurableSet (S r) volume :=
    fun r => (mA.inter measurableSet_Ici).nullMeasurableSet
  have sa : Antitone S := fun _ _ h => inter_subset_inter_right _ (Ici_subset_Ici.mpr h)
  have ss : (⋂ r, S r) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨r, hr⟩ := exists_gt x
    exact hr.not_ge (mem_iInter.mp hx r).2
  have h := tendsto_measure_iInter_atTop sm sa
    ⟨0, (lt_of_le_of_lt (measure_mono inter_subset_left) a.lt_top).ne⟩
  rw [ss, measure_empty] at h
  obtain ⟨r, hr⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hd))).exists
  refine ⟨r, fun u hu => ?_⟩
  by_contra! hA
  have sub : Icc u (u+d) ⊆ S r := fun x hx => ⟨hA x hx, hu.le.trans hx.1⟩
  have hh : volume (Icc u (u+d)) < ENNReal.ofReal d := lt_of_le_of_lt (measure_mono sub) hr
  rw [Real.volume_Icc, add_sub_cancel_left] at hh
  exact lt_irrefl _ hh

/-- The uniform-width assumption rules out every nonzero optical profile. -/
theorem Optical.rigid_of_uniformWidth (h : Optical m θ Q R) (hw : UniformWidth R) :
    (∀ t, Q t = 0) ∧ (∀ t, θ t = 0) ∧ (∀ t, R t = 0) := by
  have hQ : ∀ t, Q t = 0 := by
    by_contra! hne
    obtain ⟨a, _, hp⟩ := h.nonzero_cost hne
    obtain ⟨d, hd, H⟩ := hw (cost Q a / 2) (by linarith)
    have hc : 0 < cost Q a / 4 := by linarith
    obtain ⟨A, B, hA, hB, mA, mB, cov⟩ := h.strip_bound a hc hc
    obtain ⟨r₁, hr₁⟩ := eventually_avoids_strip hA.measurableSet
      (lt_of_le_of_lt mA ENNReal.ofReal_lt_top).ne hd
    obtain ⟨r₂, hr₂⟩ := eventually_avoids_strip hB.measurableSet
      (lt_of_le_of_lt mB ENNReal.ofReal_lt_top).ne hd
    obtain ⟨u, v, hu, hv, hh⟩ := H (max a (max r₁ r₂))
    obtain ⟨hau, hu'⟩ := max_lt_iff.mp hu
    obtain ⟨hav, hv'⟩ := max_lt_iff.mp hv
    obtain ⟨x, hx, hxa⟩ := hr₁ u (max_lt_iff.mp hu').1
    obtain ⟨y, hy, hyb⟩ := hr₂ v (max_lt_iff.mp hv').2
    exact (cov x y (hau.le.trans hx.1) (hav.le.trans hy.1)
      (by linarith [hh x hx y hy])).elim hxa hyb
  have hθ : ∀ t, θ t = 0 := by
    intro t
    have le := h.trace t
    rw [hQ, mul_zero] at le
    exact sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))
  refine ⟨hQ, hθ, fun t => ?_⟩
  have hz : HasDerivAt θ 0 t := by
    rw [show θ = fun _ => 0 from funext hθ]
    exact hasDerivAt_const _ _
  linarith [(h.ray t).unique hz, hQ t]

theorem Mask.dyadic_not_uniform (h : Mask dyadicBoxes R) (ho : Optical m θ Q R) :
    ¬ UniformWidth R := by
  obtain ⟨s, hs⟩ := h.nonzero dyadicBoxes_cofinal
  exact fun hw => hs ((ho.rigid_of_uniformWidth hw).2.2 s)

private theorem cut_difference (hR : Continuous R) (u v : ℝ) :
    cut R u v = (∫ t in (0:ℝ)..v, R t) - ∫ t in (0:ℝ)..-u, R t := by
  have H := intervalIntegral.integral_add_adjacent_intervals
    (hR.intervalIntegrable (0 : ℝ) (-u) (μ := volume)) (hR.intervalIntegrable (-u) v)
  unfold cut
  linarith

/-- Continuity at each point is enough to thicken a near-successful pair.
The thickness can depend on that particular pair. -/
theorem variableWidth_iff_farPairs (hR : Continuous R) :
    VariableWidth R ↔ FarPairs R := by
  refine ⟨VariableWidth.farPairs, ?_⟩
  intro h ε hε r
  obtain ⟨u, v, hu, hv, hh⟩ := h (ε/2) (by linarith) r
  let F (z : ℝ) := ∫ t in (0:ℝ)..z, R t
  have hF : Continuous F := primitive_cont hR 0
  have ep : 0 < ε/4 := by linarith
  obtain ⟨a, ha, hfa⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := -u)) _ ep
  obtain ⟨b, hb, hfb⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := v)) _ ep
  let d := min a b / 2
  have hd : 0 < d := half_pos (lt_min ha hb)
  have da : d < a := by unfold d; linarith [min_le_left a b]
  have db : d < b := by unfold d; linarith [min_le_right a b]
  refine ⟨d, hd, u, v, hu, hv, ?_⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  have h₁ := hfa (x := -x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h₂ := hfb (x := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at h₁ h₂
  rw [cut_difference hR] at hh ⊢
  change -ε ≤ F y - F (-x)
  change -(ε/2) ≤ F v - F (-u) at hh
  linarith

/-- Short inward displacements remove two short integrals. Only upper
control of these integrals is needed. -/
theorem FarPairs.uniform_of_short_upper (h : FarPairs R) (hR : Continuous R)
    (hupp : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
      ∀ a b : ℝ, a ≤ b → b - a ≤ d → (∫ t in a..b, R t) ≤ η) : UniformWidth R := by
  intro ε hε
  obtain ⟨d, hd, hh⟩ := hupp (ε/4) (by linarith)
  refine ⟨d, hd, fun r => ?_⟩
  obtain ⟨u, v, hu, hv, hp⟩ := h (ε/2) (by linarith) (r+d)
  refine ⟨u-d, v-d, by linarith, by linarith, ?_⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  have h₁ := hh (-u) (-x) (by linarith) (by linarith)
  have h₂ := hh y v (by linarith) (by linarith)
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    (hR.intervalIntegrable (-u) (-x) (μ := volume)) (hR.intervalIntegrable (-x) y)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals
    (hR.intervalIntegrable (-u) y (μ := volume)) (hR.intervalIntegrable y v)
  unfold cut at hp ⊢
  linarith

theorem VariableWidth.uniform_of_upper (h : VariableWidth R)
    (hR : Continuous R) (hC : 0 ≤ C) (hbound : ∀ t, R t ≤ C) : UniformWidth R := by
  refine h.farPairs.uniform_of_short_upper hR ?_
  intro η hη
  refine ⟨η / (C + 1), by positivity, ?_⟩
  intro a b hab hd
  have hi := intervalIntegral.integral_mono_on hab
    (hR.intervalIntegrable a b (μ := volume))
    ((continuous_const (y := C)).intervalIntegrable a b) (fun t _ => hbound t)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have he := (le_div_iff₀ (by linarith : 0 < C+1)).mp hd
  linarith

theorem Mask.dyadic_unbounded_above (h : Mask dyadicBoxes R) (ho : Optical m θ Q R)
    (c : ℝ) : ∃ t, c < R t := by
  by_contra! hbound
  exact h.dyadic_not_uniform ho (h.dyadic_variableWidth.uniform_of_upper ho.ric
    (le_max_right c 0) fun t => (hbound t).trans (le_max_left _ _))

end Gravity

