import Gpt.RootFlashGrowth

/-!
Quantitative spatial control of the same field with zero complete
timelike integrals. The annulus has fixed width and its volume is
a quadratic polynomial for |t| ≥ 2.
-/

noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Metric
open scoped ContDiff

def band (r : ℝ) :=
  closedBall (0:Space) (r+2) \ closedBall (0:Space) (r-2)

theorem volume_band {r : ℝ} (hr : 2 ≤ r) :
    volume.real (band r) = (12*r^2+16) * volume.real (ball (0:Space) 1) := by
  have B : closedBall (0:Space) (r-2) ⊆ closedBall (0:Space) (r+2) :=
    closedBall_subset_closedBall (by linarith)
  rw [band,measureReal_sdiff B measurableSet_closedBall (measure_closedBall_lt_top.ne),
    Measure.addHaar_real_closedBall volume _ (by linarith : 0 ≤ r+2),
    Measure.addHaar_real_closedBall volume _ (by linarith : 0 ≤ r-2)]
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [dim]
  ring

theorem band_mem {x : Space} {t : ℝ} (hx : (t,x) ∈ shell) : x ∈ band |t| := by
  change abs (‖x‖ - |t|) ≤ 3/2 at hx
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  simp only [band,mem_sdiff,mem_closedBall,dist_zero_right]
  exact ⟨by linarith,by linarith⟩

def Total (S : Field) :=
  ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ |t| →
    (∫ x : Space, |S (t,x) u w|) ≤ C*t^2

theorem total_bound {S : Field} (h : Separates S)
    (hs : ∀ p ∉ shell, ∀ u w, S p u w = 0)
    (hc : ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |S p u w| ≤ C) :
    Total S := by
  intro u w
  obtain ⟨C,hC,hb⟩ := hc u w
  let V := volume.real (ball (0:Space) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨16*V*C,by positivity,?_⟩
  intro t ht
  let g (x : Space) := |S (t,x) u w|
  have hg : Continuous g := ((h.smooth u w).continuous.comp
    (continuous_const.prodMk continuous_id)).abs
  have hf : IntegrableOn g (band |t|) :=
    (hg.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Space) (|t|+2))).mono_set sdiff_subset
  have hm : volume (band |t|) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset (measure_closedBall_lt_top.ne)
  have he : (∫ x in band |t|, g x) = ∫ x, g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have H : (t,x) ∉ shell := fun hmem => hx (band_mem hmem)
    simp only [g,hs (t,x) H,abs_zero]
  calc
    _ = ∫ x in band |t|, g x := he.symm
    _ ≤ ∫ _ in band |t|, C :=
      setIntegral_mono_on hf (integrableOn_const hm)
        (measurableSet_closedBall.diff measurableSet_closedBall) (fun x _ => hb _)
    _ = (12*|t|^2+16) * V * C := by rw [setIntegral_const,smul_eq_mul,volume_band ht]
    _ ≤ (16*|t|^2)*V*C := by
      gcongr
      nlinarith
    _ = _ := by rw [sq_abs];ring

theorem bounded_open : IsOpen patch ∧ (0 : Event) ∈ patch ∧
    ∃ S : Field, Separates S ∧ Total S ∧ (∀ p ∉ shell, ∀ u w, S p u w = 0) ∧
      (∀ t : ℝ, ∀ u w, HasCompactSupport (fun x : Space => S (t,x) u w)) ∧
      ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |S p u w| ≤ C := by
  obtain ⟨O,Z,S,h,hs,hk,hb⟩ := shell_separation
  exact ⟨O,Z,S,h,total_bound h hs hb,hs,hk,hb⟩

#print axioms bounded_open
end Gravity.Flash
