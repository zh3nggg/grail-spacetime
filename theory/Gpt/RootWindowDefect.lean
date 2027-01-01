import Gpt.RootWindowStep

/-!
One rise between two identical drops a distance L apart.
Every increment of length at least L belongs to [-1,0].
The chosen short increment is exactly 1.
-/
noncomputable section
namespace Gravity.Windows.Step
open Set MeasureTheory intervalIntegral
open scoped ContDiff

variable {L t h : ℝ} (A : Step t) (B : Step (L-t))

def defect (x : ℝ) := A.F x - B.F (x+(L-t)) - B.F (x-t)

def pulse (x : ℝ) := A.f x - B.f (x+(L-t)) - B.f (x-t)

theorem pulse_smooth : ContDiff ℝ ∞ (pulse A B) :=
  (A.smooth.sub (B.smooth.comp (contDiff_id.add contDiff_const))).sub
    (B.smooth.comp (contDiff_id.sub contDiff_const))

theorem defect_deriv (x : ℝ) : HasDerivAt (defect A B) (pulse A B x) x := by
  have h₁ := (B.rate (x+(L-t))).comp x ((hasDerivAt_id' x).add_const (L-t))
  have h₂ := (B.rate (x-t)).comp x ((hasDerivAt_id' x).sub_const t)
  exact (((A.rate x).sub h₁).sub h₂).congr_deriv (by simp [pulse])

theorem pulse_sum (a b : ℝ) :
    (∫ x in a..b, pulse A B x) = defect A B b - defect A B a :=
  integral_eq_sub_of_hasDerivAt (fun x _ => defect_deriv A B x)
    ((pulse_smooth A B).continuous.intervalIntegrable a b)

theorem before {x : ℝ} (h : x ≤ 0) : defect A B x = -B.F (x+(L-t)) := by
  simp [defect,(A.past _ h).1,(B.past (x-t) (by linarith [A.pos])).1]

theorem inside {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ t) : defect A B x = A.F x - 1 := by
  simp [defect,(B.future (x+(L-t)) (by linarith)).1,(B.past (x-t) (by linarith)).1]

theorem after {x : ℝ} (h : t ≤ x) : defect A B x = -B.F (x-t) := by
  simp [defect,(A.future _ h).1,(B.future (x+(L-t)) (by linarith [A.pos])).1]

theorem range (x : ℝ) : -1 ≤ defect A B x ∧ defect A B x ≤ 0 := by
  rcases le_total x 0 with hx|hx
  · rw [before A B hx]
    exact ⟨neg_le_neg (B.hi _),neg_nonpos.mpr (B.lo _)⟩
  rcases le_total t x with ht|ht
  · rw [after A B ht]
    exact ⟨neg_le_neg (B.hi _),neg_nonpos.mpr (B.lo _)⟩
  rw [inside A B hx ht]
  constructor <;> linarith [A.lo x,A.hi x]

theorem long (hh : L ≤ h) (x : ℝ) :
    -1 ≤ (∫ y in x..x+h,pulse A B y) ∧ (∫ y in x..x+h,pulse A B y) ≤ 0 := by
  rw [pulse_sum]
  have hL : t < L := sub_pos.mp B.pos
  refine ⟨by linarith [(range A B (x+h)).1,(range A B x).2],sub_nonpos.mpr ?_⟩
  by_cases hx : x+(L-t) ≤ 0
  · rw [before A B (by linarith : x ≤ 0),(B.past _ hx).1,neg_zero]
    exact (range A B (x+h)).2
  rw [after A B (by linarith : t ≤ x+h)]
  rcases le_total x 0 with h'|h'
  · rw [before A B h']
    exact neg_le_neg (B.mono (by linarith))
  rw [(B.future (x+h-t) (by linarith)).1]
  exact (range A B x).1

theorem short : (∫ y in (0:ℝ)..t,pulse A B y) = 1 := by
  rw [pulse_sum,inside A B A.pos.le le_rfl,inside A B le_rfl A.pos.le,
    (A.future t le_rfl).1,(A.past 0 le_rfl).1]
  norm_num

theorem pulse_high (x : ℝ) : pulse A B x ≤ A.f x := by
  unfold pulse
  linarith [B.nonneg (x+(L-t)),B.nonneg (x-t)]

theorem pulse_low {b P : ℝ} (hp : 0 ≤ P) (hs : ∀ t, P*B.f t < b) (x : ℝ) :
    0 < b+P*pulse A B x := by
  have h := mul_nonneg hp (A.nonneg x)
  unfold pulse
  rcases le_total x t with he|he
  · rw [(B.past (x-t) (by linarith)).2]
    linarith [hs (x+(L-t))]
  rw [(B.future (x+(L-t)) (by linarith [A.pos])).2]
  linarith [hs (x-t)]

#print axioms long
#print axioms short
#print axioms pulse_low
end Gravity.Windows.Step
