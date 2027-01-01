import Gpt.GrailQEnvelope

/-! Uniform continuity is obtained for all sixteen entries, including
the two transverse stress terms. No derivative bound is asserted. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

def Uniform (S : Tensor) : Prop :=
  ∀ i j : Axis, UniformContinuous (fun p => S p i j)

lemma restrict_face (hs : Stall F) (B L : ℝ → ℝ) (p : Space) :
    face F B L (restrict p) = face F B L p := by
  simp [face,restrict,atUV,hs.clip_eq]

lemma restrict_side (hf : smooth2 F) (hs : Stall F) (L : ℝ → ℝ) (p : Space) :
    side F L (restrict p) = side F L p := by
  simp [side,restrict,atUV,(hs.diff hf).clip_eq]

lemma restrict_pressure (hf : smooth2 F) (hs : Stall F) (q L : ℝ → ℝ) (p : Space) :
    pressure F q L (restrict p) = pressure F q L p := by
  simp [pressure,restrict,atUV,((hs.diff hf).diff hf.diff).clip_eq]

lemma Input.face_uniform (h : Input T F q C) (hl : Width F q L) :
    UniformContinuous (face F (roof C) L) := by
  have hc : Continuous (face F (roof C) L) :=
    ((shell_smooth h.smooth (roof_smooth C) h.spare hl 0 0) 0 0).continuous
  have hb : UniformContinuous (fun p : Space => roof C (p 0)) :=
    h.roof_uniform.comp (coord_uniform 0)
  have he : UniformContinuous (fun p : Space => face F (roof C) L p - roof C (p 0)) := by
    refine compactify (hc.sub hb.continuous) ?_
      (mul_nonneg (by norm_num) h.budget.le) (h.face_bound hl)
    intro p
    rw [restrict_face h.stall]
    rfl
  simpa only [sub_add_cancel] using he.add hb

lemma Input.side_uniform (h : Input T F q C) (hl : Width F q L) :
    UniformContinuous (side F L) := by
  have hc : Continuous (side F L) :=
    ((shell_smooth h.smooth (roof_smooth C) h.spare hl 0 0) 0 2).continuous
  refine compactify hc (restrict_side h.smooth h.stall L) h.budget.le ?_
  intro p
  exact (mul_le_mul_of_nonneg_left (side_bound hl p)
    (by positivity : 0 ≤ 1+|p 0|)).trans (h.bound _)

lemma Input.pressure_uniform (h : Input T F q C) (hl : Width F q L) :
    UniformContinuous (pressure F q L) := by
  have hc : Continuous (pressure F q L) := by
    simpa [shell,plate] using ((shell_smooth h.smooth (roof_smooth C) h.spare hl 0 0) 2 2).continuous
  have hb : UniformContinuous (fun p : Space => 2*q (p 0)) :=
    (@Real.uniformContinuous_const_mul 2).comp (h.spare_uniform.comp (coord_uniform 0))
  have he : UniformContinuous (fun p : Space => pressure F q L p - 2*q (p 0)) := by
    refine compactify (hc.sub hb.continuous) ?_ h.budget.le ?_
    · intro p
      rw [restrict_pressure h.smooth h.stall]
      rfl
    intro p
    exact (mul_le_mul_of_nonneg_left (pressure_bound hl p)
      (by positivity : 0 ≤ 1+|p 0|)).trans (h.bound _)
  simpa only [sub_add_cancel] using he.add hb

lemma plate_uniform {U V J : Space → ℝ} (hu : UniformContinuous U)
    (hv : UniformContinuous V) (hj : UniformContinuous J) (C ξ : ℝ) :
    Uniform (plate U V J C ξ) := by
  have ha : UniformContinuous (fun p => ξ*C+J p) := uniformContinuous_const.add hj
  have hb : UniformContinuous (fun p => ξ*(C-J p)) :=
    (@Real.uniformContinuous_const_mul ξ).comp (uniformContinuous_const.sub hj)
  intro i j
  fin_cases i <;> fin_cases j <;> first
    | exact uniformContinuous_const
    | exact hu
    | exact hv
    | exact ha
    | exact hb

theorem Input.uniform (h : Input T F q C) (hl : Width F q L) (ξ : ℝ) :
    Uniform (shell F (roof C) q L (3*C) ξ) :=
  plate_uniform (h.face_uniform hl) (h.side_uniform hl) (h.pressure_uniform hl) _ _

#print axioms Input.uniform

end Tube
end Gravity.QEI
