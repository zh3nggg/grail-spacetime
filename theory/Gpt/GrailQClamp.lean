import Gpt.GrailQWidthCore

/-! Compactify the unused y coordinate and the already constant v tails
before appealing to uniform continuity at spatial infinity. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

lemma envelope {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hc : Continuous f) (h : ∀ x, (1+‖x‖)*|f x| ≤ C) :
    UniformContinuous f := by
  apply hc.uniformContinuous_of_tendsto_cocompact (x := 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  have he : Tendsto (fun u : E => 1+‖u‖) (cocompact E) atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      tendsto_norm_cocompact_atTop
  have hh : Tendsto (fun u : E => C*(1+‖u‖)⁻¹) (cocompact E) (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp he).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => abs_nonneg _) ?_
  intro u
  change |f u| ≤ C * (1+‖u‖)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h u

def clip (v : ℝ) : ℝ := max (-2) (min v 2)
def restrict (p : Space) : Space := ![p 0,clip (p 1),p 2,0]

lemma clip_bound (v : ℝ) : |clip v| ≤ 2 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

lemma Stall.clip_eq (h : Stall F) (u v : ℝ) : F u (clip v) = F u v := by
  rcases le_or_gt |v| 2 with hv|hv
  · have hh := abs_le.mp hv
    rw [clip,min_eq_left hh.2,max_eq_right hh.1]
  rw [h u v (by linarith)]
  apply h
  rcases lt_abs.mp hv with hh|hh
  · rw [clip,min_eq_right hh.le,max_eq_right (by norm_num)]
    norm_num
  rw [clip,min_eq_left (by linarith),max_eq_left (by linarith)]
  norm_num

lemma coord_uniform (i : Axis) : UniformContinuous (fun p : Space => p i) :=
  uniformContinuous_pi.mp (show UniformContinuous (fun p : Space => p) from uniformContinuous_id) i

lemma restriction_uniform : UniformContinuous restrict := by
  have hh : UniformContinuous (fun v : ℝ => min v 2) :=
    lipschitzWith_min.uniformContinuous.comp (uniformContinuous_id.prodMk
      (show UniformContinuous (fun _ : ℝ => (2:ℝ)) from uniformContinuous_const))
  have he : UniformContinuous clip :=
    lipschitzWith_max.uniformContinuous.comp
      ((show UniformContinuous (fun _ : ℝ => (-2:ℝ)) from uniformContinuous_const).prodMk hh)
  apply uniformContinuous_pi.mpr
  intro i
  fin_cases i
  · exact coord_uniform 0
  · exact he.comp (coord_uniform 1)
  · exact coord_uniform 2
  · exact uniformContinuous_const

def mask (p : Space) := pulse (p 1/4) * pulse (p 3)

lemma mask_core (p : Space) : mask (restrict p) = 1 := by
  have hh : |clip (p 1)/4| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [clip_bound (p 1)]
  change pulse (clip (p 1)/4) * pulse 0 = 1
  rw [pulse_core hh,pulse_zero,mul_one]

lemma mask_range (p : Space) : 0 ≤ mask p ∧ mask p ≤ 1 :=
  ⟨mul_nonneg (pulse_pos _) (pulse_pos _),
    (mul_le_of_le_one_left (pulse_pos _) (pulse_top _)).trans (pulse_top _)⟩

lemma mask_norm {p : Space} (h : mask p ≠ 0) :
    1+‖p‖ ≤ 5*((1+|p 0|)*(1+(p 2)^2)) := by
  have hv := pulse_location (left_ne_zero_of_mul h)
  have hy := pulse_location (right_ne_zero_of_mul h)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at hv
  have hx := sq_nonneg (|p 2|-1)
  rw [sub_sq,sq_abs] at hx
  have he : ‖p‖ ≤ 4+|p 0|+(p 2)^2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs] <;> nlinarith [abs_nonneg (p 0)]
  linarith only [he,abs_nonneg (p 0),sq_nonneg (p 2),mul_nonneg (abs_nonneg (p 0)) (sq_nonneg (p 2))]

lemma compactify {f : Space → ℝ} (hf : Continuous f) (he : ∀ p, f (restrict p) = f p)
    (hc : 0 ≤ C) (h : ∀ p, (1+|p 0|)*((1+(p 2)^2)*|f p|) ≤ C) :
    UniformContinuous f := by
  let k := fun p => mask p * f p
  have hm : Continuous mask := by
    unfold mask
    have hh := pulse_smooth.continuous
    fun_prop
  have hk : UniformContinuous k := by
    refine envelope (C := 5*C) (hm.mul hf) ?_
    intro p
    change (1+‖p‖)*|mask p * f p| ≤ _
    by_cases hz : mask p = 0
    · simp [hz,hc]
    rw [abs_mul,abs_of_nonneg (mask_range p).1]
    refine (mul_le_mul (mask_norm hz) (mul_le_of_le_one_left (abs_nonneg _) (mask_range p).2)
      (by exact mul_nonneg (mask_range p).1 (abs_nonneg _)) (by positivity)).trans ?_
    linarith only [h p]
  have hh : f = k ∘ restrict := by
    funext p
    simp only [Function.comp_apply,k,mask_core,one_mul,he]
  rw [hh]
  exact hk.comp restriction_uniform

#print axioms envelope
#print axioms compactify

end Tube
end Gravity.QEI
