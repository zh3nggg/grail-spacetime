import Gpt.RootFlashOne
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
Minkowski coordinates and the two transforms of the unsmoothed pulse.
The timelike reading has no dependence on the impact parameter. The
null transform is applied after removal of a constant background.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Event := ℝ × Space

def line (v b : Space) (t : ℝ) : Event := (t,b+t • v)
def raw (p : Event) : ℝ := signal p.1 (‖p.2‖^2)
def shifted (p : Event) : ℝ := raw p + 1

variable {b v : Space} {t : ℝ}

@[fun_prop] theorem continuous_line (v b : Space) : Continuous (line v b) := by
  unfold line
  fun_prop

theorem square_line (v b : Space) (t : ℝ) :
    ‖b+t • v‖^2 = square (‖v‖^2) ⟪b,v⟫ (‖b‖^2) t := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold square
  ring

theorem raw_time (hv : ‖v‖ < 1) (b : Space) :
    Integrable (fun t => raw (line v b t)) ∧
      (∫ t, raw (line v b t)) = -4/(1-‖v‖^2) := by
  have hm : ‖v‖^2 < 1 := by nlinarith [norm_nonneg v]
  have hq : ∀ t, 0 ≤ square (‖v‖^2) ⟪b,v⟫ (‖b‖^2) t :=
    fun t => by rw [← square_line]; exact sq_nonneg _
  have hz : ∀ t, square (‖v‖^2) ⟪b,v⟫ (‖b‖^2) t = 0 → ⟪b,v⟫ = -(‖v‖^2)*t := by
    intro t ht
    rw [← square_line,sq_eq_zero_iff,norm_eq_zero] at ht
    have hh := congrArg (fun x : Space => ⟪x,v⟫) ht
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      inner_zero_left] at hh
    linarith
  simpa only [raw,line,square_line] using time_integral hm hq hz

theorem raw_null (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1) :
    Integrable (fun t => shifted (line v b t)) ∧
      (∫ t, shifted (line v b t)) = exposure ⟪b,v⟫ (‖b‖^2) := by
  have hp : ⟪b,v⟫^2 ≤ ‖b‖^2 := by
    rw [← sq_abs]
    have g : |⟪b,v⟫| ≤ ‖b‖ := by simpa only [hv,mul_one] using abs_real_inner_le_norm b v
    exact pow_le_pow_left₀ (abs_nonneg ⟪b,v⟫) g 2
  simpa only [shifted,raw,line,square_line,hv,one_pow] using null_integral hb hp

theorem raw_bound (p : Event) : ‖raw p‖ ≤ 2 := by
  have h (w t q : ℝ) : 0 ≤ count w t q ∧ count w t q ≤ 2 := by
    unfold count
    split_ifs <;> norm_num
  rw [Real.norm_eq_abs]
  unfold raw signal
  exact abs_le.mpr ⟨by linarith [(h (-1) p.1 (‖p.2‖^2)).1,(h 1 p.1 (‖p.2‖^2)).2],
    by linarith [(h (-1) p.1 (‖p.2‖^2)).2,(h 1 p.1 (‖p.2‖^2)).1]⟩

@[fun_prop] theorem raw_measurable : Measurable raw := by
  have h (w : ℝ) : Measurable (fun p : Event => count w p.1 (‖p.2‖^2)) := by
    unfold count
    apply Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    · apply Measurable.add measurable_const
      apply Measurable.ite _ measurable_const measurable_const
      exact measurableSet_lt measurable_const (by fun_prop)
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (by fun_prop) measurable_const
  exact (h (-1)).sub (h 1)

#print axioms raw_time
#print axioms raw_null
#print axioms raw_measurable
end Gravity.Flash
