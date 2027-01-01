import Gpt.GrailQMinkowski
import Mathlib.Analysis.Real.Pi.Bounds

/-! A strictly positive but integrably small margin for completing the
tensor squares. Its mass is strictly smaller than the central deficit. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}
variable {w : ℝ → ℝ}

def margin (a u : ℝ) := a/100000000 * (1+u^2)⁻¹

def enhanced (a : ℝ) : Profile := fun u v => witness a u v + margin a u

lemma margin_pos (ha : 0 < a) (u : ℝ) : 0 < margin a u := by unfold margin; positivity

lemma margin_smooth (a : ℝ) : ContDiff ℝ ∞ (margin a) := by
  unfold margin
  exact contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).inv
    (by intro x; exact (show 0 < 1+x^2 by positivity).ne'))

lemma margin_uniform (a : ℝ) : UniformContinuous (margin a) := by
  have he : margin a = fun x => (16*a/100000000)*ρ x := by
    funext x
    unfold margin ρ
    field_simp
  have hl : LipschitzWith 1 ρ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using floor_lip x y
  rw [he]
  exact (@Real.uniformContinuous_const_mul (16*a/100000000)).comp hl.uniformContinuous

lemma margin_decay (ha : 0 < a) (u : ℝ) :
    (1+|u|)*|margin a u| ≤ a := by
  rw [abs_of_pos (margin_pos ha _),margin,← div_eq_mul_inv,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have he : 1+|u| ≤ 2*(1+u^2) := by
    have hh := sq_nonneg (|u|-1)
    rw [sub_sq,sq_abs] at hh
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right he ha.le,ha,
    mul_nonneg ha.le (sq_nonneg u)]

lemma margin_int (a : ℝ) : Integrable (margin a) := by
  exact integrable_inv_one_add_sq.const_mul _

lemma margin_mass (a : ℝ) : (∫ x, margin a x) = a/100000000 * π := by
  unfold margin
  rw [integral_const_mul,integral_univ_inv_one_add_sq]

lemma pulse_one : 1 ≤ ∫ x, pulse x := by
  have hh : (∫ _ in Icc (-(1:ℝ)/2) (1/2), (1:ℝ)) ≤ ∫ x, pulse x := by
    refine (setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
      pulse_int.integrableOn measurableSet_Icc ?_).trans
        (setIntegral_le_integral pulse_int (Eventually.of_forall pulse_pos))
    intro x hx
    exact (pulse_core (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)).ge
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num : -(1:ℝ)/2 ≤ 1/2),
    smul_eq_mul] at hh
  linarith

lemma enhanced_smooth (a : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => enhanced a z.1 z.2) :=
  (witness_smooth a).add ((margin_smooth a).comp contDiff_fst)

lemma enhanced_controlled (h : Controlled w (witness a)) : Controlled w (enhanced a) := by
  obtain ⟨r,hr,hf⟩ := h
  refine ⟨r,hr,?_⟩
  intro t ht hs u v hv
  simpa [enhanced] using hf t ht hs u v hv

lemma enhanced_int (a v : ℝ) : Integrable (fun x => enhanced a x v) :=
  (witness_integrable a v).add (margin_int a)

lemma enhanced_mass (a v : ℝ) :
    nullRead (enhanced a) v = nullRead (witness a) v + a/100000000 * π := by
  unfold nullRead enhanced
  rw [integral_add (witness_integrable a v) (margin_int a),margin_mass]

theorem enhanced_central (ha : 0 < a) : nullRead (enhanced a) 0 < 0 := by
  rw [enhanced_mass,witness_read,pulse_zero]
  have he : nullRead rise 0 = 0 := by simp [nullRead,rise_center]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left pulse_one ha.le,
    mul_lt_mul_of_pos_left Real.pi_lt_four ha,ha]

lemma enhanced_neighbors (ha : 0 < a) (hv : v ≠ 0) : 0 < nullRead (enhanced a) v := by
  rw [enhanced_mass]
  exact add_pos (off_good ha hv) (by positivity)

lemma enhanced_bound (ha : 0 < a) (v : ℝ) :
    (∫ x, |enhanced a x v|) ≤ a*(π+3) := by
  have hi := (witness_integrable a v).abs.add (margin_int a)
  refine (integral_mono (enhanced_int a v).abs hi ?_).trans ?_
  · intro x
    simpa [enhanced,abs_of_pos (margin_pos ha x)] using abs_add_le (witness a x v) (margin a x)
  simp only [Pi.add_apply]
  rw [integral_add (witness_integrable a v).abs (margin_int a),margin_mass]
  linarith only [uniform_rays ha v,mul_lt_mul_of_pos_left Real.pi_lt_four ha,ha]

theorem enhanced_regular (ha : 0 < a) : Regular (enhanced a) := by
  refine ⟨enhanced_smooth a,(witness_uniform ha).add
    ((margin_uniform a).comp uniformContinuous_fst),enhanced_int a,
    a*(π+3),by positivity,?_,enhanced_bound ha⟩
  intro u v
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 1+|u|)).trans ?_
  linarith only [witness_decay ha u v,margin_decay ha u,mul_pos ha Real.pi_pos]

#print axioms enhanced_central
#print axioms enhanced_regular

end Flat
end Gravity.QEI
