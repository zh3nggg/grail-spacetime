import Gpt.RootWindowObservatory

/-!
Past and future switches. The profile of the plane wave will have
compact support in the affine coordinate. Positivity on the opening
ramp is needed only up to the end of the observation slab.
-/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set Plane MeasureTheory intervalIntegral Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b c R : ℝ} {w v y : ℝ → ℝ}

theorem gate (hab : a < b) (hv : ContDiff ℝ ∞ v) (hp : ∀ t, 0 < v t)
    (hs : (b-a)*(∫ t in a..b, v t^2) < 4) :
    ∃ c < a, ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ t ∈ Ioc c b, 0 < w t) ∧ (∀ t, t ≤ c → w t = 0) ∧ EqOn w v (Icc a b) ∧
      Lyapunov (fun t => w t ^ 2) c b := by
  have h₂ : Continuous (fun t => v t^2) := hv.continuous.pow 2
  obtain ⟨c,hc,h⟩ := extend_left h₂ hs
  let w := fun t => ramp a c t * v t * Real.smoothTransition (b+1-t)
  have hw : ContDiff ℝ ∞ w := ((ramp_regular (m:=⊤) a c).mul hv).mul
    ((Real.smoothTransition.contDiff (n:=⊤)).comp (contDiff_const.sub contDiff_id))
  have before (t : ℝ) (ht : t ≤ c) : w t = 0 := by
    have hu := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hc.le)
    simp [w,ramp,Real.smoothTransition.zero_of_nonpos hu]
  have early (t : ℝ) (ht : t ≤ b) : w t = ramp a c t * v t := by
    simp [w,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ b+1-t)]
  refine ⟨c,hc,w,hw,?_,?_,before,?_,?_⟩
  · apply HasCompactSupport.intro (K:=Icc c (b+1)) isCompact_Icc
    intro t ht
    rcases not_and_or.mp (show ¬(c ≤ t ∧ t ≤ b+1) from ht) with hh|hh
    · exact before t (by linarith)
    · simp [w,Real.smoothTransition.zero_of_nonpos (by linarith : b+1-t ≤ 0)]
  · intro t ht
    rw [early t ht.2]
    exact mul_pos (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr ht.1)
      (sub_pos.mpr hc))) (hp t)
  · intro t ht
    have hu := (one_le_div (sub_pos.mpr hc)).mpr (by linarith [ht.1] : a-c ≤ t-c)
    rw [early t ht.2,ramp,Real.smoothTransition.one_of_one_le hu,one_mul]
  intro p r hp' hu hr
  have cap : (∫ t in p..r,w t ^ 2) ≤ ∫ t in c..b, v t^2 := by
    refine le_trans (integral_mono_on hu.le
      ((hw.continuous.pow 2).intervalIntegrable p r) (h₂.intervalIntegrable p r) ?_)
      (integral_mono_interval hp'.le hu.le hr.le (Eventually.of_forall (fun t => sq_nonneg _))
        (h₂.intervalIntegrable c b))
    intro t ht
    rw [early t (ht.2.trans hr.le),mul_pow]
    have hlo : 0 ≤ ramp a c t := Real.smoothTransition.nonneg _
    have hhi : ramp a c t ≤ 1 := Real.smoothTransition.le_one _
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr (hc.trans hab).le)) h

theorem gated_slope (h : c < b) (hw : Continuous w)
    (hp : ∀ t ∈ Ioc c b, 0 < w t)
    (hy : ContDiff ℝ 2 y) (ha : y c = 1) (hb : y b = 1)
    (hz : ∀ t, HasDerivAt (deriv y) (-(w t ^ 2 * y t)) t)
    (hl : ∀ t ∈ Icc c b, 1 ≤ y t) :
    0 < deriv y c := by
  obtain ⟨s,hs,eq⟩ := exists_deriv_eq_slope y h hy.continuous.continuousOn
    (hy.differentiable (by decide)).differentiableOn
  rw [ha,hb,sub_self,zero_div] at eq
  have hc : Continuous (fun t => w t ^ 2 * y t) := (hw.pow 2).mul hy.continuous
  have hn (t : ℝ) (ht : t ∈ Ioc c s) : 0 < w t ^ 2 * y t :=
    mul_pos (pow_pos (hp t ⟨ht.1,ht.2.trans hs.2.le⟩) _) (zero_lt_one.trans_le (hl t ⟨ht.1.le,ht.2.trans hs.2.le⟩))
  have hi := integral_pos hs.1 hc.continuousOn (fun t ht => (hn t ht).le)
    ⟨s,⟨hs.1.le,le_rfl⟩,hn s ⟨hs.1,le_rfl⟩⟩
  have he := integral_eq_sub_of_hasDerivAt (fun t _ => hz t) (hc.neg.intervalIntegrable c s)
  rw [intervalIntegral.integral_neg,eq] at he
  linarith

theorem gated_vertex (h : c < b) (hw : Continuous w)
    (hp : ∀ t ∈ Ioc c b, 0 < w t) (hf : ∀ x, x ≤ c → w x = 0)
    (hy : ContDiff ℝ 2 y) (ha : y c = 1) (hb : y b = 1)
    (hz : ∀ t, HasDerivAt (deriv y) (-(w t ^ 2 * y t)) t)
    (hl : ∀ t ∈ Icc c b, 1 ≤ y t) :
    ∃ o < c, y o = 0 ∧ 0 < deriv y o ∧ ∀ t ∈ Ioc o b, 0 < y t := by
  have hs := gated_slope h hw hp hy ha hb hz hl
  let o := c - 1 / deriv y c
  have ho : o < c := sub_lt_self _ (by positivity)
  obtain ⟨hd,he⟩ := before_flat hw hf hy ha hz ho.le
  have hv : y o = 0 := by
    rw [he]
    unfold o
    field_simp
    ring
  refine ⟨o,ho,hv,hd.symm ▸ hs,?_⟩
  intro t ht
  rcases le_total c t with hu|hu
  · exact zero_lt_one.trans_le (hl t ⟨hu,ht.2⟩)
  rw [(before_flat hw hf hy ha hz hu).2]
  linarith [mul_lt_mul_of_pos_right ht.1 hs]

theorem sandwich_source (hr : 0 < R) (hv : ContDiff ℝ ∞ v) (hp : ∀ t, 0 < v t)
    (small : (2*R)*(∫ t in (-R)..R, v t^2) < 4) :
    ∃ o y w, Source R o y w ∧ ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ EqOn w v (Icc (-R) R) := by
  obtain ⟨c,hc,w,hw,hk,hpw,hz,he,h⟩ := gate (a:=-R) (b:=R) (by linarith) hv hp
    (by rw [show R - -R = 2*R by ring];exact small)
  have hc' : c < R := by linarith
  obtain ⟨y,hy,ha,hb,hd,hl⟩ := h.shooting hc' (hw.continuous.pow 2) (fun _ => sq_nonneg _)
  obtain ⟨o,ho,h₀,hs,hy'⟩ := gated_vertex hc' hw.continuous hpw hz hy ha hb hd hl
  refine ⟨o,y,w,⟨ho.trans hc,hw.of_le (by decide),hy,hd,h₀,hs,hy',?_,?_⟩,hw,hk,he⟩
  · exact fun t ht => hl t ⟨hc.le.trans ht.1,ht.2⟩
  · exact fun t ht hn => hl t ⟨le_of_not_ge (fun hu => hn (hz t hu)),ht⟩

#print axioms gate
#print axioms sandwich_source
end Gravity.Windows
