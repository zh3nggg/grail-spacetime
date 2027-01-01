import Gpt.GravityCausalArc

/-!
The transverse dilation multiplies the metric by c², including
the degenerate value c = 0 which collapses to the axis. These
statements do not require a continuous curvature profile.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {p q : Point n}

private def stretch (n : ℕ) (c : ℝ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (p u) (c^2*p v) (c • trans p)
    map_add' := by intro x y; funext i; cases i <;> simp [co,trans,mul_add]
    map_smul' := by intro a x; funext i; cases i <;> simp [co,trans,mul_left_comm] }

private theorem stretch_apply (p : Point n) (c b : ℝ) :
    stretch n c p + co 0 b 0 = co (p u) (c^2*p v+b) (c • trans p) := by
  change co (p u) (c^2*p v) (c • trans p) + co 0 b 0 = _
  funext i
  cases i <;> simp [co]

theorem Reach.dilate (h : Reach (g D) p q) (c b : ℝ) :
    Reach (g D) (co (p u) (c^2*p v+b) (c • trans p))
      (co (q u) (c^2*q v+b) (c • trans q)) := by
  obtain ⟨a,r,Y,har,rfl,rfl,hY,ht⟩ := h
  let Z (t : ℝ) := stretch n c (Y t) + co 0 b 0
  have h₀ : ContDiff ℝ 1 (fun _ : ℝ => co 0 b (0 : FieldVec n)) := contDiff_const
  have hc : AbsolutelyContinuousOnInterval Z a r :=
    ((stretch n c).lipschitzWith.comp_absolutelyContinuousOnInterval hY).add
      h₀.contDiffOn.absolutelyContinuousOnInterval
  refine ⟨a,r,Z,har,stretch_apply _ _ _,stretch_apply _ _ _,hc,?_⟩
  filter_upwards [ht] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  refine ⟨stretch n c k,(((stretch n c).hasFDerivAt).comp_hasDerivAt t hk).add_const _,
    hv.1,?_,fun hu => mul_nonneg (sq_nonneg c) (hv.2.2 hu)⟩
  have he : pair (g D) (Z t) (stretch n c k) (stretch n c k) =
      c^2 * pair (g D) (Y t) k k := by
    change pair (g D) (stretch n c (Y t) + co 0 b 0)
      (co (k u) (c^2*k v) (c • trans k)) (co (k u) (c^2*k v) (c • trans k)) = _
    rw [stretch_apply]
    simp only [pair_formula,profile,co,trans_co,Matrix.mulVec_smul,dotProduct_smul,
      smul_dotProduct,smul_eq_mul]
    ring
  exact he.le.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hv.2.1)

theorem reach_translate (p q : Point n) (b : ℝ) :
    Reach (g D) p q ↔ Reach (g D) (co (p u) (p v+b) (trans p)) (co (q u) (q v+b) (trans q)) := by
  constructor
  · intro h
    simpa only [one_pow,one_mul,one_smul] using h.dilate 1 b
  · intro h
    have hh := h.dilate 1 (-b)
    simp only [one_pow,one_mul,one_smul,trans_co,co,add_neg_cancel_right] at hh
    rwa [co_trans,co_trans] at hh

theorem origin_saturate {s t v w : ℝ}
    (h : Reach (g D) (co s v 0) (co t w 0)) (hvw : w < v) (a b : ℝ) :
    Reach (g D) (co s a 0) (co t b 0) := by
  rcases le_or_gt a b with hab|hab
  · have hst : s ≤ t := h.u_le
    let P (r : ℝ) : Point n := co (s+(t-s)*r) (a+(b-a)*r) 0
    have hp : ContDiff ℝ 1 P := c1_co
      (contDiff_const.add (contDiff_const.mul contDiff_id))
      (contDiff_const.add (contDiff_const.mul contDiff_id)) contDiff_const
    have hr : Reach (g D) (P 0) (P 1) := by
      apply reach_of_curve zero_le_one hp
      intro r
      refine ⟨co (t-s) (b-a) 0,point_rate_iff.mpr ⟨?_,?_,hasDerivAt_const r (0 : FieldVec n)⟩,
        sub_nonneg.mpr hst,?_,fun _ => sub_nonneg.mpr hab⟩
      · change HasDerivAt (fun z : ℝ => s + (t-s)*z) (t-s) r
        exact (((hasDerivAt_id' r).const_mul (t-s)).const_add s).congr_deriv (mul_one _)
      · change HasDerivAt (fun z : ℝ => a + (b-a)*z) (b-a) r
        exact (((hasDerivAt_id' r).const_mul (b-a)).const_add a).congr_deriv (mul_one _)
      · simp only [P,pair_formula,profile,co,trans_co,zero_dotProduct]
        nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hab)]
    simpa [P] using hr
  · let c := Real.sqrt ((a-b)/(v-w))
    have hc : c^2 * (v-w) = a-b := by
      rw [show c^2 = (a-b)/(v-w) from Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le)
        (sub_nonneg.mpr hvw.le)),div_mul_cancel₀ _ (sub_pos.mpr hvw).ne']
    have hr := h.dilate c (a-c^2*v)
    simp only [co,trans_co,smul_zero] at hr
    rw [show c^2*v+(a-c^2*v) = a by ring,show c^2*w+(a-c^2*v) = b by linarith] at hr
    exact hr

end Gravity.Plane
