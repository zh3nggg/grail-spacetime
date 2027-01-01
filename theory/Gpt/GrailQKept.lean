import Gpt.GrailQSeal
import Gpt.GrailQAdjust

/-! The central integral and every translated axial integral remain
finite after cutting off the v derivatives of the optical example. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}
open Beam

variable {c : ℝ}

def tail (a u : ℝ) := 3*a*(1+u^2)⁻¹
def kept (a c : ℝ) := capped (adjusted a c) (tail a)

lemma tail_smooth (a : ℝ) : ContDiff ℝ ∞ (tail a) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).inv
    (fun x => (show (0:ℝ) < 1+x^2 by positivity).ne'))

lemma tail_int (a : ℝ) : Integrable (tail a) :=
  integrable_inv_one_add_sq.const_mul _

lemma tail_decay (ha : 0 < a) (u : ℝ) :
    (1+|u|)*|tail a u| ≤ 6*a := by
  have he : 1+|u| ≤ 2*(1+u^2) := by
    have hh := sq_nonneg (|u|-1)
    rw [sub_sq,sq_abs] at hh
    nlinarith
  rw [tail,abs_of_pos (by positivity : 0 < 3*a*(1+u^2)⁻¹),
    ← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he ha.le]

lemma adjusted_tail (ha : 0 < a) (hc : 0 < c) (u v : ℝ)
    (hv : 1/2 < |v|) : adjusted a c u v ≤ tail a u := by
  have hh : √|v| ≤ 2*|v| := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hl : rise u v ≤ 2*(1+u^2)⁻¹ := by
    refine (rise_bound u v).trans ?_
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+u^2 by positivity)]
  unfold adjusted witness tail
  linarith only [mul_le_mul_of_nonneg_left hl ha.le,spare_upper ha hc u,
    mul_nonneg ha.le (mul_nonneg (pulse_pos u) (pulse_pos v))]

lemma kept_core (a c u : ℝ) : kept a c u 0 = adjusted a c u 0 :=
  seal_core _ _ _ (by norm_num)

lemma kept_control (hc : Controlled w (witness a)) (c : ℝ) : Controlled w (kept a c) :=
  seal_control (adjusted_control hc c) _

lemma kept_ready (ha : 0 < a) (hk : a ≤ constant) (hc : 0 < c) (hc' : c ≤ 1) :
    Input (witness a) (kept a c) (spare a c) (6*a) := by
  refine ⟨(witness_smooth _).continuous,witness_timelike ha hk,
    seal_smooth (adjusted_smooth _ _) (tail_smooth _),seal_stall _ _,
    spare_smooth _ _,spare_pos ha hc',seal_dominates (adjusted_tail ha hc),
    by positivity,?_,?_⟩
  · intro u v
    refine seal_bound ?_ (tail_decay ha u)
    unfold adjusted
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 1+|u|)).trans ?_
    linarith only [witness_decay ha u v,spare_decay ha hc hc' u,ha]
  intro u
  have he := spare_decay ha hc hc' u
  rw [abs_of_pos (spare_pos ha hc' _)] at he
  linarith only [ha,he]

lemma kept_regular (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1)
    (hu : UniformContinuous (fun z : ℝ × ℝ => kept a c z.1 z.2)) : Regular (kept a c) :=
  seal_regular (adjusted_regular ha hc hc') (tail_smooth _) (tail_int a) hu (tail_decay ha)

lemma kept_neighbors (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) (hv : v ≠ 0) :
    0 < nullRead (kept a c) v := by
  have hr := adjusted_regular ha hc hc'
  refine (adjusted_neighbors ha hc hc' hv).trans_le ?_
  exact integral_mono (hr.finite v) (seal_integrable hr (tail_int _) v)
    (fun u => seal_dominates (adjusted_tail ha hc) u v)

lemma kept_time (ha : 0 < a) (hk : a ≤ K) (hc : 0 < c) (hc' : c ≤ 1) :
    Timelike K (kept a c) := by
  intro b δ hd g hg
  have he (u : ℝ) : witness a u (b+δ*u) ≤ kept a c u (b+δ*u) :=
    (le_add_of_nonneg_right (spare_pos ha hc' _).le).trans (seal_dominates (adjusted_tail ha hc) _ _)
  have ht : ProfileContinuous (kept a c) :=
    (seal_smooth (adjusted_smooth a c) (tail_smooth a)).continuous
  refine (witness_timelike ha hk b δ hd g hg).trans ?_
  have hh : ProfileContinuous (witness a) := (witness_smooth _).continuous
  refine integral_mono (hg.weighted (hh.line b δ)) (hg.weighted (ht.line b δ)) ?_
  intro u
  exact mul_le_mul_of_nonneg_right (he u) (sq_nonneg _)

#print axioms kept_ready
#print axioms kept_regular
#print axioms kept_neighbors
#print axioms kept_time

end Tube
end Gravity.QEI
