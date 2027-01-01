import Gpt.RootWindowShoot
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Switch on the shear smoothly just before the observing interval.
The strict Lyapunov bound is stable under this change. Data at and
to the right of the left endpoint are unchanged.
-/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set intervalIntegral Filter Topology
open scoped ContDiff

variable {a b c : ℝ} {v q : ℝ → ℝ}

theorem extend_left (hq : Continuous q) (hs : (b-a)*(∫ t in a..b,q t) < 4) :
    ∃ c < a, (b-c)*(∫ t in c..b,q t) < 4 := by
  have hc : Continuous (fun x => ∫ y in b..x, q y) :=
    continuous_primitive (fun l r => hq.intervalIntegrable l r) b
  have hd : Continuous (fun x => (b-x)*(-(∫ y in b..x,q y))) :=
    (continuous_const.sub continuous_id).mul hc.neg
  have h : (b-a)*(-(∫ y in b..a,q y)) < 4 := by rw [← integral_symm]; exact hs
  have he : ∀ᶠ c : ℝ in 𝓝[<] a, (b-c)*(-(∫ y in b..c,q y)) < 4 :=
    hd.continuousWithinAt.eventually (gt_mem_nhds h)
  obtain ⟨c,hc',h'⟩ := (eventually_mem_nhdsWithin.and he).exists
  rw [← integral_symm] at h'
  exact ⟨c,hc',h'⟩

def ramp (a c : ℝ) (t : ℝ) := Real.smoothTransition ((t-c)/(a-c))

theorem ramp_regular (a c : ℝ) {m : ℕ∞} : ContDiff ℝ m (ramp a c) :=
  (Real.smoothTransition.contDiff (n:=m)).comp
    ((contDiff_id.sub contDiff_const).div_const _)

theorem switch (hab : a < b) (hv : ContDiff ℝ 3 v) (hv' : ∀ t, 0 < v t)
    (hs : (b-a)*(∫ t in a..b, v t^2) < 4) :
    ∃ c < a, ∃ w : ℝ → ℝ, ContDiff ℝ 3 w ∧
      (∀ t, c < t → 0 < w t) ∧ (∀ t, t ≤ c → w t = 0) ∧ (∀ t, a ≤ t → w t = v t) ∧
      Lyapunov (fun t => w t ^ 2) c b := by
  have h₂ : Continuous (fun t => v t^2) := hv.continuous.pow 2
  obtain ⟨c,hc,h⟩ := extend_left h₂ hs
  let w := fun t => ramp a c t * v t
  have hw : ContDiff ℝ 3 w := (ramp_regular (m:=3) a c).mul hv
  refine ⟨c,hc,w,hw,?_,?_,?_,?_⟩
  · intro t ht
    exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr ht)
      (sub_pos.mpr hc))) (hv' t)
  · intro t ht
    have hu := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hc.le)
    simp [w,ramp,Real.smoothTransition.zero_of_nonpos hu]
  · intro t ht
    have hu := (one_le_div (sub_pos.mpr hc)).mpr (by linarith : a-c ≤ t-c)
    simp [w,ramp,Real.smoothTransition.one_of_one_le hu]
  intro p r hp hu hr
  have cap : (∫ t in p..r,w t ^ 2) ≤ ∫ t in c..b, v t^2 := by
    refine le_trans (integral_mono_on hu.le
      ((hw.continuous.pow 2).intervalIntegrable p r) (h₂.intervalIntegrable p r) ?_)
      (integral_mono_interval hp.le hu.le hr.le (Eventually.of_forall (fun t => sq_nonneg _))
        (h₂.intervalIntegrable c b))
    intro t _
    unfold w
    rw [mul_pow]
    have hlo : 0 ≤ ramp a c t := Real.smoothTransition.nonneg _
    have hhi : ramp a c t ≤ 1 := Real.smoothTransition.le_one _
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr (hc.trans hab).le)) h

#print axioms switch
end Gravity.Windows
