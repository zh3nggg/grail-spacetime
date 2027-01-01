import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
Windows on the affine line. A signed step (h,c) asks for F(x+h)-F(x) ≤ c
at every translate. Reversing h converts a lower bound into an upper one.
The identity is an admissible reference profile. We allow all step sets,
without any discreteness, countability, or symmetry assumption.
-/
noncomputable section
namespace Gravity.Windows
open Set

structure Tests where
  step : ℝ → ℝ → Prop
  baseline : ∀ {h c}, step h c → h ≤ c
  anchor : ∃ h c, 0 < h ∧ step h c

variable (T : Tests)

def Fits (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ ∀ {h c}, T.step h c → ∀ x, F (x+h) ≤ F x + c

inductive Walk : ℝ → ℝ → Prop
  | start : Walk 0 0
  | add {a b h c} : Walk a b → T.step h c → Walk (a+h) (b+c)

def bills (t : ℝ) : Set ℝ := {b | ∃ a, t ≤ a ∧ Walk T a b}
def envelope (t : ℝ) : ℝ := sInf (bills T t)

variable {T} {a b h c s t : ℝ} {F : ℝ → ℝ}

theorem Walk.baseline (w : Walk T a b) : a ≤ b := by
  induction w with
  | start => exact le_rfl
  | add _ g ih => exact add_le_add ih (T.baseline g)

theorem Walk.iterate (g : T.step h c) (n : ℕ) : Walk T (n*h) (n*c) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul] using Walk.start (T := T)
  | succ n ih =>
    simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add g

theorem Walk.bound (w : Walk T a b) (p : Fits T F) (x : ℝ) : F (x+a) ≤ F x + b := by
  induction w with
  | start => simp
  | @add a b h c _ g ih =>
    rw [← add_assoc,← add_assoc (F x)]
    exact (p.2 g (x+a)).trans (add_le_add_left ih c)

theorem bills_ne (T : Tests) (t : ℝ) : (bills T t).Nonempty := by
  obtain ⟨h,c,hp,g⟩ := T.anchor
  obtain ⟨n,hn⟩ := exists_nat_gt (t/h)
  exact ⟨n*c,n*h,((div_lt_iff₀ hp).mp hn).le,Walk.iterate g n⟩

theorem bills_bdd (T : Tests) (t : ℝ) : BddBelow (bills T t) := by
  refine ⟨t,?_⟩
  rintro b ⟨a,hs,w⟩
  exact hs.trans w.baseline

theorem envelope_le (w : Walk T a b) (hs : t ≤ a) : envelope T t ≤ b :=
  csInf_le (bills_bdd T t) ⟨a,hs,w⟩

theorem le_envelope (H : ∀ {a b}, t ≤ a → Walk T a b → c ≤ b) : c ≤ envelope T t := by
  refine le_csInf (bills_ne T t) ?_
  rintro b ⟨a,ha,w⟩
  exact H ha w

theorem identity_le (T : Tests) (t : ℝ) : t ≤ envelope T t :=
  le_envelope fun h w => h.trans w.baseline

@[simp] theorem envelope_zero (T : Tests) : envelope T 0 = 0 :=
  (envelope_le Walk.start le_rfl).antisymm (identity_le T 0)

theorem envelope_fits (T : Tests) : Fits T (envelope T) := by
  constructor
  · intro s t h
    exact le_envelope fun ht w => envelope_le w (h.trans ht)
  · intro h c g x
    rw [← sub_le_iff_le_add]
    refine le_envelope ?_
    intro a b hs w
    exact sub_le_iff_le_add.mpr (envelope_le (w.add g) (add_le_add_left hs h))

theorem Fits.bound (p : Fits T F) (x t : ℝ) : F (x+t)-F x ≤ envelope T t := by
  refine le_envelope ?_
  intro a b h w
  rw [sub_le_iff_le_add']
  exact (p.1 (add_le_add_right h x)).trans (w.bound p x)

theorem sharp_mono (T : Tests) (t c : ℝ) :
    (∀ F, Fits T F → ∀ x, F (x+t)-F x ≤ c) ↔ envelope T t ≤ c := by
  refine ⟨fun h => ?_,fun h _ p x => (p.bound x t).trans h⟩
  simpa only [zero_add,envelope_zero,sub_zero] using h _ (envelope_fits T) 0

#print axioms envelope_fits
#print axioms sharp_mono
end Gravity.Windows
