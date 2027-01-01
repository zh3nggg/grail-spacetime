import Gpt.GrailQBend

/-! Regularity of the adjusted test profile on the entire null strip. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Beam
variable {T : Profile} {m α : ℝ} {w θ Q F : ℝ → ℝ}
open Flat

variable {c : ℝ}

lemma spare_smooth (a c : ℝ) : ContDiff ℝ ∞ (spare a c) :=
  contDiff_const.mul ((contDiff_const.mul pulse_smooth).add (curve_smooth c))

lemma spare_uniform (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) :
    UniformContinuous (spare a c) := by
  apply (spare_smooth a c).continuous.uniformContinuous_of_tendsto_cocompact (x := 0)
  have he : Tendsto (fun u : ℝ => 1+u^2) (cocompact ℝ) atTop := by
    refine tendsto_atTop_mono ?_ tendsto_norm_cocompact_atTop
    intro u
    rw [Real.norm_eq_abs]
    have hh := sq_nonneg (|u|-1)
    rw [sub_sq,sq_abs] at hh
    nlinarith
  have hh : Tendsto (fun u : ℝ => a*(1+u^2)⁻¹) (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp he).const_mul a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun u => (spare_pos ha hc' u).le) (spare_upper ha hc)

lemma spare_int (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) :
    Integrable (spare a c) := by
  apply (integrable_inv_one_add_sq.const_mul a).mono'
    (spare_smooth a c).continuous.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (spare_pos ha hc' x)]
  exact spare_upper ha hc x

lemma spare_mass (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) :
    (∫ x, spare a c x) ≤ a*π := by
  refine (integral_mono (spare_int ha hc hc') (integrable_inv_one_add_sq.const_mul a)
    (spare_upper ha hc)).trans_eq ?_
  rw [integral_const_mul,integral_univ_inv_one_add_sq]

lemma spare_decay (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) (u : ℝ) :
    (1+|u|)*|spare a c u| ≤ 2*a := by
  rw [abs_of_pos (spare_pos ha hc' u)]
  refine (mul_le_mul_of_nonneg_left (spare_upper ha hc u) (by positivity : 0 ≤ 1+|u|)).trans ?_
  rw [← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : 1+|u| ≤ 2*(1+u^2) := by
    have hh := sq_nonneg (|u|-1)
    rw [sub_sq,sq_abs] at hh
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right he ha.le]

def adjusted (a c : ℝ) : Profile := fun u v => witness a u v + spare a c u

lemma adjusted_smooth (a c : ℝ) : smooth2 (adjusted a c) :=
  (witness_smooth a).add ((spare_smooth a c).comp contDiff_fst)

lemma adjusted_control (hc : Controlled w (witness a)) (c : ℝ) :
    Controlled w (adjusted a c) := by
  obtain ⟨r,hr,hf⟩ := hc
  refine ⟨r,hr,?_⟩
  intro t ht hs u v hv
  simpa [adjusted] using hf t ht hs u v hv

lemma adjusted_regular (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) :
    Regular (adjusted a c) := by
  have hi (v : ℝ) : Integrable (fun x => adjusted a c x v) :=
    (witness_integrable a v).add (spare_int ha hc hc')
  refine ⟨adjusted_smooth a c,(witness_uniform ha).add
    ((spare_uniform ha hc hc').comp uniformContinuous_fst),hi,
    a*(2*π+4),by positivity,?_,?_⟩
  · intro u v
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 1+|u|)).trans ?_
    linarith only [witness_decay ha u v,spare_decay ha hc hc' u,mul_pos ha Real.pi_pos,ha]
  intro v
  have hp := (witness_integrable a v).abs.add (spare_int ha hc hc')
  refine (integral_mono (hi v).abs hp ?_).trans ?_
  · intro x
    simpa [adjusted,abs_of_pos (spare_pos ha hc' x)] using
      abs_add_le (witness a x v) (spare a c x)
  simp only [Pi.add_apply]
  rw [integral_add (witness_integrable a v).abs (spare_int ha hc hc')]
  linarith only [uniform_rays ha v,spare_mass ha hc hc',ha]

lemma adjusted_neighbors (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1) (hv : v ≠ 0) :
    0 < nullRead (adjusted a c) v := by
  unfold nullRead adjusted
  rw [integral_add (witness_integrable a v) (spare_int ha hc hc')]
  exact add_pos_of_pos_of_nonneg (off_good ha hv)
    (integral_nonneg (fun _ => (spare_pos ha hc' _).le))

lemma adjusted_center (a c u : ℝ) :
    adjusted a c u 0 = a/100000000 * curve c u := by
  rw [adjusted,witness_center,spare]
  ring

lemma adjusted_match (hm : 0 < m) (α a u : ℝ) :
    isoR m (bend (α*a/100000000)) u =
      α * adjusted a (2*(α*a/100000000)/m) u 0 := by
  rw [bend_curve hm,adjusted_center]
  ring

#print axioms adjusted_regular
#print axioms adjusted_neighbors
#print axioms adjusted_match

end Beam
end Gravity.QEI
