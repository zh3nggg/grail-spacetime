import Gpt.GrailQBoost
import Gpt.GrailQRays
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
Bonnet's second mean value theorem turns the sign of a long weighted
sample into a sign at a comparable *ordinary* symmetric truncation.
This works even for traces that fail to be Lebesgue integrable.
-/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
variable {T : Profile} {w : ℝ → ℝ}

lemma patch_fixture : Fixture patch := by
  have hoff : ∀ x, 1 ≤ |x| → patch x = 0 := by
    intro x hx
    apply sq_eq_zero_iff.mp
    exact pulse_off hx
  refine ⟨⟨patch_smooth,?_⟩,hoff⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro u hu
  exact abs_le.mp (le_of_not_gt (fun hm => hu (hoff u hm.le)))

lemma center_eq (T : Profile) (hg : Fixture g) (hR : 0 < R) :
    center T R g = ∫ u in -R..R, T u 0 * (dilate R g u)^2 := by
  rw [intervalIntegral.integral_of_le (neg_le_self hR.le),center]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hh : R ≤ |u| := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact hu ⟨h₁,h₂.le⟩
  simp [hg.support hR hh]

lemma even_split {f : ℝ → ℝ} (hc : Continuous f) (R : ℝ) :
    (∫ x in -R..R, f x) = ∫ x in (0:ℝ)..R, f x + f (-x) := by
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((show Continuous (fun x => f (-x)) from hc.comp continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,neg_zero,add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm

lemma patch_window (hR : 0 < R) (hx : |x| ≤ R/2) :
    (dilate R patch x)^2 = 1 := by
  apply pulse_core
  rw [abs_mul,abs_of_pos (by positivity : 0 < R⁻¹),inv_mul_le_iff₀ hR]
  linarith

lemma patch_antitone (hR : 0 < R) :
    AntitoneOn (fun x => (dilate R patch x)^2) (Icc (R/2) R) := by
  intro x hx y _ hxy
  change (patch (R⁻¹*y))^2 ≤ (patch (R⁻¹*x))^2
  have hn := lt_of_lt_of_le (by positivity : 0 < R/2) hx.1
  apply pow_le_pow_left₀ (smoothTransition.nonneg _)
  apply smoothTransition.monotone
  gcongr

lemma middle_cut {f G : ℝ → ℝ} (hR : 0 < R) (hc : Continuous f) (hg : Continuous G)
    (h₁ : ∀ x ∈ Icc (0:ℝ) (R/2), G x = 1) (h₂ : 0 ≤ G R)
    (h₃ : AntitoneOn G (Icc (R/2) R)) :
    ∃ t ∈ Icc (R/2) R, (∫ x in (0:ℝ)..R, G x*f x) = ∫ x in (0:ℝ)..t, f x := by
  have hw : R/2 ≤ R := by linarith
  obtain ⟨t,ht,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hw h₂ h₃ (hc.intervalIntegrable _ _)
  have he' : (∫ x in (0:ℝ)..R/2, G x*f x) = ∫ x in (0:ℝ)..R/2, f x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by positivity : 0 ≤ R/2)]
    intro x hx
    exact (congrArg (fun y => y * f x) (h₁ x hx)).trans (one_mul _)
  have hi : Continuous (fun x => G x * f x) := hg.mul hc
  refine ⟨t,ht,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 (R/2)) (hi.intervalIntegrable _ R),he,he',
    h₁ _ ⟨by positivity,le_rfl⟩,one_mul]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

theorem center_cut (hc : ProfileContinuous T) (hR : 0 < R) :
    ∃ t ∈ Icc (R/2) R, center T R patch = ∫ x in -t..t, T x 0 := by
  let G := fun x => (dilate R patch x)^2
  let f := fun x => T x 0
  have hf : Continuous f := hc.trace _
  have hg : Continuous G := ((patch_fixture.toTest.dilate_test hR).continuous.pow 2)
  have he : ∀ x, G (-x) = G x := by
    intro x
    simp [G,dilate,patch,mul_neg]
  obtain ⟨t,ht,hh⟩ := middle_cut hR (show Continuous (fun x => f x + f (-x)) from hf.add (hf.comp continuous_neg)) hg
    (fun x hx => patch_window hR (by rw [abs_of_nonneg hx.1]; exact hx.2))
    (sq_nonneg _) (patch_antitone hR)
  refine ⟨t,ht,?_⟩
  rw [center_eq T patch_fixture hR]
  change (∫ x in -R..R, f x * G x) = ∫ x in -t..t, f x
  rw [even_split (show Continuous (fun x => f x * G x) from hf.mul hg),even_split hf,← hh]
  apply intervalIntegral.integral_congr
  intro x _
  change f x * G x + f (-x) * G (-x) = G x * (f x + f (-x))
  rw [he]
  ring

#print axioms center_cut

end Gravity.QEI

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
variable {T : Profile} {w : ℝ → ℝ} {D : ℝ}

/-- The ordinary symmetric truncations have nonnegative upper limit. -/
def Recurrent (T : Profile) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ t, A ≤ t ∧ -ε ≤ ∫ x in -t..t, T x 0

theorem Often.recurrent (h : Often T patch) (hc : ProfileContinuous T) :
    Recurrent T := by
  intro ε A he ha
  obtain ⟨R,hR,hh⟩ := h ε (2*A) he (by positivity)
  obtain ⟨t,ht,ht'⟩ := center_cut hc (lt_of_lt_of_le (by positivity) hR)
  exact ⟨t,by linarith [ht.1],hh.trans_eq ht'⟩

theorem Recurrent.limit (h : Recurrent T)
    (hl : Tendsto (fun t => ∫ x in -t..t, T x 0) atTop (𝓝 D)) : 0 ≤ D := by
  by_contra! hD
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hl.eventually
    (gt_mem_nhds (show D < D/2 by linarith)))
  obtain ⟨t,ht,he⟩ := h (-D/2) (max A 1) (by linarith) (by positivity)
  have he' : (∫ x in -t..t, T x 0) < D/2 := hA t ((le_max_left _ _).trans ht)
  linarith

theorem Recurrent.integral (h : Recurrent T)
    (hi : Integrable (fun x => T x 0)) : 0 ≤ nullRead T 0 := by
  exact h.limit (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)

theorem Thin.recurrent (h : Thin w) (hk : 0 < K) (hc : ProfileContinuous T)
    (hb : Controlled w T) (hq : Local K T) : Recurrent T :=
  (h.often hk hc hb hq patch_fixture).recurrent hc

theorem Thin.anec (h : Thin w) (hk : 0 < K) (hc : ProfileContinuous T)
    (hb : Controlled w T) (hq : Local K T) (hi : Integrable (fun x => T x 0)) :
    0 ≤ nullRead T 0 :=
  (h.recurrent hk hc hb hq).integral hi

#print axioms Thin.recurrent
#print axioms Thin.anec

end Gravity.QEI
