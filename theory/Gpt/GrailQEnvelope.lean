import Gpt.GrailQBounds
import Gpt.GrailQClamp

/-! A decaying upper envelope independent of v. The variable entries
of the completed tensor vanish at spatial infinity after clamping v. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

def roof (C u : ℝ) : ℝ := C/√(1+u^2)

lemma roof_smooth (C : ℝ) : ContDiff ℝ ∞ (roof C) := by
  have hh : ContDiff ℝ ∞ (fun x : ℝ => √(1+x^2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun x => (show (0:ℝ) < 1+x^2 by positivity).ne')
  exact contDiff_const.div hh (fun x => (show (0:ℝ) < √(1+x^2) by positivity).ne')

lemma roof_cover (h : (1+|u|)*|x| ≤ C) : x ≤ roof C u := by
  have hp : √(1+u^2) ≤ 1+|u| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [add_sq,sq_abs]
    linarith [abs_nonneg u]
  refine (le_abs_self x).trans ?_
  rw [roof,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans h

lemma roof_decay (hc : 0 < C) (u : ℝ) : (1+|u|)*|roof C u| ≤ 2*C := by
  have he : 1+|u| ≤ 2*√(1+u^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hh := sq_nonneg (|u|-1)
    rw [sub_sq,sq_abs] at hh
    rw [add_sq,sq_abs]
    nlinarith
  rw [roof,abs_of_pos (by positivity : 0 < C/√(1+u^2)),← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he hc.le]

structure Input (T F : Profile) (q : ℝ → ℝ) (C : ℝ) : Prop where
  continuous : ProfileContinuous T
  test : Timelike constant T
  smooth : smooth2 F
  stall : Stall F
  spare : ContDiff ℝ ∞ q
  pos : ∀ u, 0 < q u
  margin : ∀ u v, T u v + q u ≤ F u v
  budget : 0 < C
  decay : ∀ u v, (1+|u|)*|F u v| ≤ C
  bound : ∀ u, (1+|u|)*q u ≤ C

lemma Input.cover (h : Input T F q C) (u v : ℝ) : F u v ≤ roof C u :=
  roof_cover (h.decay u v)

lemma Input.diff_bound (h : Input T F q C) (u v : ℝ) :
    (1+|u|)*|F u v-roof C u| ≤ 3*C := by
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ 1+|u|)).trans ?_
  linarith only [h.decay u v,roof_decay h.budget u]

lemma Input.face_bound (h : Input T F q C) (hl : Width F q L) (p : Space) :
    (1+|p 0|)*((1+(p 2)^2)*|face F (roof C) L p - roof C (p 0)|) ≤ 9*C := by
  refine (mul_le_mul_of_nonneg_left (Tube.face_bound hl (roof C) p)
    (by positivity : 0 ≤ 1+|p 0|)).trans ?_
  linarith only [h.diff_bound (p 0) (p 1)]

lemma Input.face_decay (h : Input T F q C) (hl : Width F q L) (p : Space) :
    (1+|p 0|)*|face F (roof C) L p| ≤ 11*C := by
  have hb : (1+|p 0|)*|face F (roof C) L p - roof C (p 0)| ≤ 9*C :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _)
      (by nlinarith : 1 ≤ 1+(p 2)^2)) (by positivity)).trans (h.face_bound hl p)
  have he := abs_add_le (face F (roof C) L p - roof C (p 0)) (roof C (p 0))
  rw [sub_add_cancel] at he
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+|p 0|),
    hb,roof_decay h.budget (p 0)]

lemma Input.spare_uniform (h : Input T F q C) : UniformContinuous q := by
  apply envelope (C := C) h.spare.continuous
  intro u
  rw [Real.norm_eq_abs,abs_of_pos (h.pos _)]
  exact h.bound u

lemma Input.roof_uniform (h : Input T F q C) : UniformContinuous (roof C) := by
  apply envelope (C := 2*C) (roof_smooth _).continuous
  intro u
  rw [Real.norm_eq_abs]
  exact roof_decay h.budget u

#print axioms Input.face_decay
#print axioms Input.spare_uniform

end Tube
end Gravity.QEI
