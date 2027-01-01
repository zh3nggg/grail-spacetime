import Gpt.RootWindowDual

/-!
A family of positive observation lengths with least element L.
Each translated integral is known with the same relative tolerance.
-/
noncomputable section
namespace Gravity.Windows
open Set MeasureTheory

structure Widths where
  S : Set ℝ
  L : ℝ
  pos : 0 < L
  first : L ∈ S
  least : ∀ {h}, h ∈ S → L ≤ h
  e : ℝ
  lo : 0 ≤ e
  hi : e ≤ 1

namespace Widths
variable (W : Widths)

def tests : Tests where
  step h c := (h ∈ W.S ∧ c = (1+W.e)*h) ∨ (-h ∈ W.S ∧ c = (1-W.e)*h)
  baseline := by
    rintro h c (⟨hs,rfl⟩|⟨hs,rfl⟩)
    · nlinarith [mul_nonneg W.lo (W.pos.trans_le (W.least hs)).le]
    · nlinarith [mul_nonneg W.lo (W.pos.trans_le (W.least hs)).le]
  anchor := ⟨W.L,_,W.pos,.inl ⟨W.first,rfl⟩⟩

def Reads (f : ℝ → ℝ) :=
  Continuous f ∧ (∀ t, 0 ≤ f t) ∧ ∀ h ∈ W.S, ∀ x,
  |(∫ y in x..x+h,f y)-h| ≤ W.e*h

variable {W} {f : ℝ → ℝ} {a b h : ℝ}

theorem plus (hS : h ∈ W.S) : W.tests.step h ((1+W.e)*h) := Or.inl ⟨hS,rfl⟩

theorem minus (hS : h ∈ W.S) : W.tests.step (-h) ((1-W.e)*(-h)) :=
  Or.inr ⟨by simpa only [neg_neg] using hS,rfl⟩

theorem reads_iff : W.Reads f ↔ Density W.tests f := by
  constructor
  · intro r
    refine ⟨r.1,r.2.1,?_⟩
    rintro h c (⟨hs,rfl⟩|⟨hs,rfl⟩) x
    · linarith [(abs_le.mp (r.2.2 h hs x)).2]
    · have hq := (abs_le.mp (r.2.2 (-h) hs (x+h))).1
      rw [add_neg_cancel_right,intervalIntegral.integral_symm] at hq
      linarith
  · intro r
    refine ⟨r.1,r.2.1,fun h hs x => abs_le.mpr ⟨?_,?_⟩⟩
    · have hq := r.2.2 (minus hs) (x+h)
      rw [add_neg_cancel_right,intervalIntegral.integral_symm] at hq
      linarith
    · linarith [r.2.2 (plus hs) x]

theorem totals (w : Walk W.tests a b) :
    ∃ P N : ℝ, (P = 0 ∨ W.L ≤ P) ∧ (N = 0 ∨ W.L ≤ N) ∧
      a = P-N ∧ b = (1+W.e)*P - (1-W.e)*N := by
  induction w with
  | start => exact ⟨0,0,.inl rfl,.inl rfl,by simp,by simp⟩
  | @add a b h c _ hs ih =>
    obtain ⟨P,N,hp,hn,rfl,rfl⟩ := ih
    rcases hs with ⟨mem,rfl⟩|⟨mem,rfl⟩
    · have hp₀ : 0 ≤ P := hp.elim (fun h => h.ge) (fun h => W.pos.le.trans h)
      exact ⟨P+h,N,.inr ((W.least mem).trans (le_add_of_nonneg_left hp₀)),hn,
        by ring,by ring⟩
    · have hn₀ : 0 ≤ N := hn.elim (fun h => h.ge) (fun h => W.pos.le.trans h)
      exact ⟨P,N+(-h),hp,.inr ((W.least mem).trans (le_add_of_nonneg_left hn₀)),
        by ring,by ring⟩

theorem one_up (hS : h ∈ W.S) : Walk W.tests h ((1+W.e)*h) := by
  simpa only [zero_add] using (Walk.start (T := W.tests)).add (plus hS)

theorem one_down (hS : h ∈ W.S) : Walk W.tests (-h) ((1-W.e)*(-h)) := by
  simpa only [zero_add] using (Walk.start (T := W.tests)).add (minus hS)

#print axioms reads_iff
#print axioms totals
end Widths
end Gravity.Windows
