import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Cartesian rather than null coordinates. The stress tensor is the
imaginary part of a rational function. Its poles do not reach the upper
half parameter plane of a future timelike straight line. -/

noncomputable section
namespace Gravity.QEI.Cone

open Set Filter Bornology
open scoped ENNReal Topology ContDiff

variable {f : ℂ → ℂ} {R A t s x y z : ℝ}

abbrev Pt := Fin 4 → ℝ
abbrev Cpt := Fin 4 → ℂ
abbrev Tensor := Pt → Fin 4 → Fin 4 → ℝ

def sq (p : Pt) : ℝ := ∑ i : Fin 3, (p i.succ)^2
def csq (Z : Cpt) : ℂ := ∑ i : Fin 3, (Z i.succ)^2
def den (Z : Cpt) := (Z 0)^2 - csq Z
def Future (U : Pt) : Prop := 0 < U 0 ∧ sq U < (U 0)^2
def Light (X : Pt) : Prop := X 0 ≠ 0 ∧ sq X = (X 0)^2
def affine (p U : Pt) (τ : ℝ) : Pt := fun i => p i + τ*U i
def realPoint (p : Pt) : Cpt := fun i => (p i : ℂ)
def event (p : Pt) : Cpt := fun i => p i + if i = 0 then Complex.I else 0
def jet (p U : Pt) (ζ : ℂ) : Cpt := fun i => event p i + ζ * U i

def Safe (Z : Cpt) : Prop := (∑ i : Fin 3, (Z i.succ).im^2) < (Z 0).im^2

variable {p U X b : Pt} {Z : Cpt} {ζ : ℂ} {i j : Fin 3}

lemma event_time (p : Pt) : event p 0 = (p 0:ℂ)+Complex.I := by simp [event]

lemma event_space (p : Pt) (i : Fin 3) : event p i.succ = (p i.succ:ℂ) := by
  simp [event]

lemma jet_real (p U : Pt) (τ : ℝ) : jet p U τ = event (affine p U τ) := by
  funext i
  simp [event,jet,affine]
  ring

lemma point_sq (p : Pt) : csq (realPoint p) = (sq p:ℂ) := by
  simp [csq,realPoint,sq]

lemma event_sq (p : Pt) : csq (event p) = (sq p:ℂ) := by
  simp [csq,event_space,sq]

lemma point_safe (p : Pt) : Safe (event p) := by
  simp [Safe,event_time,event_space]

lemma Future.point (hu : Future U) : den (realPoint U) ≠ 0 := by
  rw [den,point_sq]
  change ((U 0 : ℂ)^2 - sq U) ≠ 0
  exact sub_ne_zero.mpr (by exact_mod_cast hu.2.ne')

lemma Future.safe (hu : Future U) (p : Pt) (hζ : 0 ≤ ζ.im) : Safe (jet p U ζ) := by
  have he (i : Fin 3) : (jet p U ζ i.succ).im = ζ.im * U i.succ := by
    simp [jet,event_space]
  have ht : (jet p U ζ 0).im = 1+ζ.im*U 0 := by simp [jet,event_time]
  simp only [Safe,he,ht,mul_pow,← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left hu.2.le (sq_nonneg ζ.im)
  unfold sq at hh
  linarith only [hh,mul_nonneg hζ hu.1.le]

lemma norm_split (Z : Cpt) :
    (den Z).re = (Z 0).re^2 - (Z 0).im^2 -
      ∑ i : Fin 3, ((Z i.succ).re^2 - (Z i.succ).im^2) := by
  simp [den,csq,pow_two,Complex.re_sum]

lemma inner_split (Z : Cpt) :
    (den Z).im = 2*(Z 0).re*(Z 0).im -
      ∑ i : Fin 3, (2*(Z i.succ).re*(Z i.succ).im) := by
  simp only [den,csq,pow_two,Complex.sub_im,Complex.mul_im,Complex.im_sum]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

theorem Safe.ne (h : Safe Z) : den Z ≠ 0 := by
  intro hz
  have hr := norm_split Z
  have hi := inner_split Z
  rw [hz,Complex.zero_re,Finset.sum_sub_distrib] at hr
  rw [hz,Complex.zero_im] at hi
  unfold Safe at h
  have hh : (∑ i : Fin 3, (Z i.succ).re^2) < (Z 0).re^2 := by linarith only [hr,h]
  have hp : 0 < (Z 0).im^2 := lt_of_le_of_lt (by positivity) h
  have he : 0 ≤ ∑ i : Fin 3, ((Z 0).im*(Z i.succ).re - (Z 0).re*(Z i.succ).im)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : (∑ i : Fin 3, ((Z 0).im*(Z i.succ).re - (Z 0).re*(Z i.succ).im)^2) =
      (Z 0).im^2*(∑ i : Fin 3, (Z i.succ).re^2) -
      (Z 0).im*(Z 0).re*(∑ i : Fin 3, 2*(Z i.succ).re*(Z i.succ).im) +
      (Z 0).re^2*(∑ i : Fin 3, (Z i.succ).im^2) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hx] at he
  linarith only [he,mul_lt_mul_of_pos_left hh hp,
    mul_le_mul_of_nonneg_left h.le (sq_nonneg (Z 0).re),
    congrArg (fun t => (Z 0).im*(Z 0).re*t) hi]

#print axioms Future.safe
#print axioms Safe.ne

end Gravity.QEI.Cone
