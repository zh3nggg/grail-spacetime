import Gpt.GrailQShell

/-! The derivative costs of the bounded completion are absorbed by the
strict margin between the timelike witness and its axial value. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

lemma side_bound (hL : Width F q L) (p : Space) :
    (1+(p 2)^2) * |side F L p| ≤ q (p 0) := by
  let z := p 2/L (p 0)
  have he : (1+(p 2)^2)*|mid z| ≤ 1 :=
    (mul_le_mul_of_nonneg_right (narrow (hL.pos _) (hL.small _) _) (abs_nonneg _)).trans
      (mid_decay _)
  rw [side,atUV,abs_mul,abs_mul,abs_of_pos (hL.pos _),mul_left_comm]
  exact (mul_le_of_le_one_right (mul_nonneg (hL.pos _).le (abs_nonneg _)) he).trans
    (hL.first _ _)

lemma pressure_bound (hL : Width F q L) (p : Space) :
    (1+(p 2)^2) * |pressure F q L p - 2*q (p 0)| ≤ q (p 0) := by
  let z := p 2/L (p 0)
  have he : (1+(p 2)^2)*|low z| ≤ 1 :=
    (mul_le_mul_of_nonneg_right (narrow (hL.pos _) (hL.small _) _) (abs_nonneg _)).trans
      (low_decay _)
  rw [pressure,add_sub_cancel_left,atUV,abs_mul,abs_mul,abs_pow,abs_of_pos (hL.pos _),
    mul_left_comm]
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (abs_nonneg _)) he).trans
    (hL.second _ _)

lemma face_bound (hl : Width F q L) (B : ℝ → ℝ) (p : Space) :
    (1+(p 2)^2) * |face F B L p - B (p 0)| ≤
      |F (p 0) (p 1) - B (p 0)| * 3 := by
  rw [face,add_sub_cancel_left,abs_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_right (narrow (hl.pos _) (hl.small _) _) (abs_nonneg _)).trans
    (high_decay _)

lemma side_abs (hl : Width F q L) (p : Space) : |side F L p| ≤ q (p 0) :=
  (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith : 1 ≤ 1+(p 2)^2)).trans (side_bound hl p)

lemma pressure_range (hl : Width F q L) (p : Space) :
    q (p 0) ≤ pressure F q L p ∧ pressure F q L p ≤ 3*q (p 0) := by
  have hh := abs_le.mp ((le_mul_of_one_le_left (abs_nonneg _)
    (by nlinarith : 1 ≤ 1+(p 2)^2)).trans (pressure_bound hl p))
  constructor <;> linarith

lemma face_ge (hb : ∀ u v, F u v ≤ B u) (L : ℝ → ℝ) (p : Space) :
    F (p 0) (p 1) ≤ face F B L p := by
  unfold face atUV
  linarith only [mul_nonneg (sub_nonneg.mpr (hb (p 0) (p 1)))
    (sub_nonneg.mpr (high_le (p 2/L (p 0))))]

lemma cross_nonneg (x y : ℝ) (h : |z| ≤ a) : 0 ≤ a*x^2+2*x*y*z+a*y^2 := by
  have he := abs_le.mp h
  linarith only [mul_nonneg (sub_nonneg.mpr he.2) (sq_nonneg (x-y)),
    mul_nonneg (by linarith : 0 ≤ a+z) (sq_nonneg (x+y))]

lemma shell_lower (hl : Width F q L) (hb : ∀ u v, F u v ≤ B u)
    (ht : ∀ u v, T u v + q u ≤ F u v) (hc : 0 ≤ C) (hq : ∀ u, 3*q u ≤ C)
    (hx : 0 ≤ ξ) (p X : Space) (hn : flat X X ≤ 0) :
    (X 0)^2*T (p 0) (p 1) ≤ contract (shell F B q L C ξ) p X := by
  rw [shell_contract]
  have hu := (ht _ _).trans (face_ge hb L p)
  have hi := pressure_range hl p
  have hd : 0 ≤ C-pressure F q L p := sub_nonneg.mpr (hi.2.trans (hq _))
  have he : 0 ≤ 2*X 0*X 1+(X 2)^2 := by
    unfold flat at hn
    linarith only [hn,sq_nonneg (X 2),sq_nonneg (X 3)]
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg hx (add_nonneg (mul_nonneg hc he) (mul_nonneg hd (sq_nonneg _)))))
  linarith only [cross_nonneg (X 0) (X 2) (side_abs hl p),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (X 0)),
    mul_le_mul_of_nonneg_right hi.1 (sq_nonneg (X 2))]

#print axioms pressure_range
#print axioms shell_lower

end Tube
end Gravity.QEI
