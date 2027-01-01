import Gpt.RootWindowDefect

/-!
Prescribing the exact short-window mass by a strictly positive smooth
density. Both two-window faces may be attained. The two saturation
faces (zero or all the mass of a containing window) must be excluded.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory intervalIntegral
open scoped ContDiff

def Allowed (W : Widths) (t z : ℝ) :=
  0 < z ∧ z < (1+W.e)*W.L ∧
  (1-W.e)*t-2*W.e*W.L ≤ z ∧ z ≤ (1+W.e)*t+2*W.e*W.L

def Achieved (W : Widths) (t z : ℝ) :=
  ∃ f, W.Reads f ∧ ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧ (∫ y in (0:ℝ)..t,f y) = z

variable {W : Widths} {L t z b P : ℝ} {f : ℝ → ℝ}

theorem mixture (A : Step t) (B : Step (W.L-t))
    (hf : ∀ x, 0 < b+P*Step.pulse A B x)
    (test : ∀ h d, W.L ≤ h → -1 ≤ d → d ≤ 0 →
      (1-W.e)*h ≤ b*h+P*d ∧ b*h+P*d ≤ (1+W.e)*h) :
    W.Achieved t (b*t+P) := by
  let f := fun x => b+P*Step.pulse A B x
  have hc := Step.pulse_smooth A B
  have hr : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul hc)
  have he (x y : ℝ) : (∫ u in x..y, f u) = b*(y-x)+P*(∫ u in x..y, Step.pulse A B u) := by
    unfold f
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun u => P*Step.pulse A B u) from continuous_const.mul hc.continuous).intervalIntegrable x y),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,mul_comm b]
  refine ⟨f,⟨hr.continuous,fun x => (hf x).le,?_⟩,hr,hf,?_⟩
  · intro h hm x
    have hl := W.least hm
    obtain ⟨h₁,h₂⟩ := Step.long A B hl x
    obtain ⟨u,v⟩ := test h _ hl h₁ h₂
    rw [he,add_sub_cancel_left,abs_le]
    constructor <;> linarith
  rw [he,sub_zero,Step.short,mul_one]

theorem raise (ht : 0 < t) (hs : t < W.L) (hz : W.Allowed t z)
    (he : (1+W.e)*t ≤ z) : W.Achieved t z := by
  let P := z-(1+W.e)*t
  have hp : 0 ≤ P := sub_nonneg.mpr he
  have hb : 0 < 1+W.e := by linarith [W.lo]
  obtain ⟨A⟩ := any_step ht
  obtain ⟨B,hB⟩ := step_exists (sub_pos.mpr hs) hb hp (by unfold P; linarith [hz.2.1])
  rw [show z = (1+W.e)*t+P by unfold P; ring]
  apply mixture A B (Step.pulse_low A B hp hB)
  intro h d hl hd hu
  have hm := mul_le_mul_of_nonneg_left hl W.lo
  have hc := hz.2.2.2
  have hlo := mul_le_mul_of_nonneg_left hd hp
  have hhi := mul_nonpos_of_nonneg_of_nonpos hp hu
  unfold P at *
  constructor <;> linarith

theorem lower (ht : 0 < t) (hs : t < W.L) (hz : W.Allowed t z)
    (he : z ≤ (1-W.e)*t) : W.Achieved t z := by
  let P := (1-W.e)*t-z
  have hp : 0 ≤ P := sub_nonneg.mpr he
  have hb : 0 < 1-W.e := pos_of_mul_pos_left (hz.1.trans_le he) ht.le
  obtain ⟨A,hA⟩ := step_exists ht hb hp (by unfold P; linarith [hz.1])
  obtain ⟨B⟩ := any_step (sub_pos.mpr hs)
  rw [show z = (1-W.e)*t+ -P by unfold P; ring]
  apply mixture A B
  · intro x
    have h := mul_le_mul_of_nonneg_left (Step.pulse_high A B x) hp
    linarith [hA x]
  intro h d hl hd hu
  have hm := mul_le_mul_of_nonneg_left hl W.lo
  have hc := hz.2.2.1
  have hlo := mul_le_mul_of_nonneg_left hd hp
  have hhi := mul_nonpos_of_nonneg_of_nonpos hp hu
  unfold P at *
  constructor <;> linarith

theorem attain (ht : 0 < t) (hs : t < W.L) (hz : W.Allowed t z) : W.Achieved t z := by
  by_cases hu : (1+W.e)*t ≤ z
  · exact raise ht hs hz hu
  by_cases hl : z ≤ (1-W.e)*t
  · exact lower ht hs hz hl
  have h₁ : 1-W.e ≤ z/t := (le_div_iff₀ ht).mpr (by linarith)
  have h₂ : z/t ≤ 1+W.e := (div_le_iff₀ ht).mpr (by linarith)
  have hp := div_pos hz.1 ht
  refine ⟨fun _ => z/t,⟨continuous_const,fun _ => hp.le,?_⟩,contDiff_const,fun _ => hp,?_⟩
  · intro h hm x
    have h₀ := (W.pos.trans_le (W.least hm)).le
    rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ h₀,mul_le_mul_of_nonneg_left h₂ h₀]
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_div_cancel₀ _ ht.ne']

#print axioms raise
#print axioms lower
#print axioms attain
end Gravity.Windows.Widths
