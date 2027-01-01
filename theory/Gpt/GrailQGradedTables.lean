import Gpt.GrailQGradedGrowth
import Gpt.GrailQGradedScreen
import Gpt.GrailQGradedDust

/-! The two budgets at real weights. "Initial" and "Expanding" are
the universal tests defined in GrailQBandTheorem. -/

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)
open Gravity.QEI.Band

variable {P : Tensor → Prop}

lemma no_linear (hw : Tiny S σ) (hb : Bound S σ) (hp : 0 ∈ Patch S)
    (h₁ : Outer S (1/2) 0) (h₂ : C1 S) (h₃ : Symmetric S) (h₄ : Conserved S)
    (h₅ : 0 < amount S 0 0) :
    ¬ Expanding (fun T => Tiny T σ ∧ Bound T σ) n := by
  intro hn
  have he := hn S _ _ h₁ (by norm_num) le_rfl h₂ h₃ h₄ ⟨hw,hb⟩ 0 hp 0 0 (Nat.zero_le _)
  exact h₅.ne' (by simpa only [M,amount,pow_zero,one_mul] using he)

lemma nonnegative_weight (ht : Expanding (fun T => Tiny T σ ∧ Bound T σ) n) :
    0 ≤ σ := by
  by_contra! hσ
  obtain ⟨β,hb,hu,hw,hh,hp,_⟩ := opening hσ
  exact no_linear hh hw hp (front_outer β) (front_c1 _) (front_symm _)
    (front_conserved _) (single hb hu.le 0) ht

lemma linear_upper (ht : Expanding (fun T => Bound T σ) n) :
    0 ≤ σ ∧ n ≤ ⌈σ⌉₊+2 := by
  refine ⟨nonnegative_weight (n:=n) (σ:=σ) ?_, (Border.bounded_iff ⌈σ⌉₊ n).mp ?_⟩
  · intro T c L ho hp hl h hs hc hw
    exact ht T c L ho hp hl h hs hc hw.2
  intro T c L ho hp hl h hs hc hw
  exact ht T c L ho hp hl h hs hc ((bound_nat.mpr hw).mono (Nat.le_ceil σ))

lemma linear_long (hσ : 0 ≤ σ) (hn : n ≤ ⌈σ⌉₊+2) :
    Expanding (fun T => Long T σ) n := by
  intro T c L ho hp hl h hs hc hw
  rcases hσ.eq_or_lt with he|hs'
  · subst σ
    exact (Border.budget_iff n).mpr (by simpa using hn) T c L ho hp hl h hs hc
      (long_zero.mp hw)
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hs').ne'
  have hu : (d:ℝ) < σ := Nat.lt_ceil.mp (by omega)
  exact (Band.expanding_iff d n).mpr (by omega) T c L ho hp hl h hs hc
    (tiny_nat.mp (hw.tiny h ho hp hu))

lemma long_bound (ht : Expanding (fun T => Long T σ) n) :
    Expanding (fun T => Bound T σ) n := by
  intro T c L ho hp hl h hs hc hw
  exact ht T c L ho hp hl h hs hc (hw.long h ho hp)

theorem expanding_long_iff (σ : ℝ) (n : ℕ) :
    Expanding (fun T => Long T σ) n ↔ 0 ≤ σ ∧ n ≤ ⌈σ⌉₊+2 :=
  ⟨fun ht => linear_upper (long_bound ht),fun he => linear_long he.1 he.2⟩

theorem expanding_bound_iff (σ : ℝ) (n : ℕ) :
    Expanding (fun T => Bound T σ) n ↔ 0 ≤ σ ∧ n ≤ ⌈σ⌉₊+2 :=
  ⟨linear_upper,fun he => long_bound (linear_long he.1 he.2)⟩

theorem expanding_tiny_iff (σ : ℝ) (n : ℕ) :
    Expanding (fun T => Tiny T σ) n ↔ 0 ≤ σ ∧ n ≤ ⌊σ⌋₊+3 := by
  constructor
  · intro ht
    refine ⟨nonnegative_weight (n:=n) (σ:=σ) ?_,?_⟩
    · intro T c L ho hp hl h hs hc hw
      exact ht T c L ho hp hl h hs hc hw.1
    have hu : Expanding (fun T => Order T (⌊σ⌋₊+1)) n := by
      intro T c L ho hp hl h hs hc hw
      have hh := (bound_nat.mpr hw).long h ho hp
      exact ht T c L ho hp hl h hs hc (hh.tiny h ho hp (by
        push_cast; exact Nat.lt_floor_add_one σ))
    simpa [Nat.add_assoc] using (Border.bounded_iff _ _).mp hu
  rintro ⟨hσ,hn⟩ T c L ho hp hl h hs hc hw
  exact (Band.expanding_iff _ _).mpr hn T c L ho hp hl h hs hc
    (tiny_nat.mp (hw.mono (Nat.floor_le hσ)))

theorem expanding_free_iff (σ : ℝ) (n : ℕ) :
    Expanding (fun T => Free T σ) n ↔ 0 ≤ σ ∧ n ≤ ⌊σ⌋₊+3 := by
  rw [←expanding_tiny_iff]
  constructor <;> intro ht T c L ho hp hl h hs hc hw
  · exact ht T c L ho hp hl h hs hc (hw.free h ho hp)
  exact ht T c L ho hp hl h hs hc (hw.tiny h ho hp)

end Gravity.QEI.Graded

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)
open Gravity.QEI.Band

variable {P : Tensor → Prop}

lemma no_shell (ht : Initial P n) (hu : norm3 u = 1) (hw : P (dust u)) : False := by
  have he := ht (dust u) _ (dust_band hu) (C1.smooth (dust_smooth u)) (dust_symm _)
    (dust_conserved _) hw 0 (dust_patch hu (by norm_num [a2])) 0 0 (Nat.zero_le _)
  exact (dust_strict hu).ne' (by simpa only [M,amount,pow_zero,one_mul] using he)

lemma fixed_radius : norm3 (ek 0) = 1 := by
  norm_num [norm3,a2,Fin.sum_univ_three,ek,Pi.single_apply]

lemma shell_upper (ht : Initial (fun T => Bound T σ) n) :
    -1 < σ ∧ n ≤ 2*⌈σ⌉₊+6 := by
  constructor
  · by_contra! hσ
    exact no_shell ht fixed_radius ((dust_bound fixed_radius).mono hσ)
  apply (Band.bounded_iff _ _).mp
  intro T L hw h hs hc ho
  exact ht T L hw h hs hc ((bound_nat.mpr ho).mono (Nat.le_ceil _))

lemma shell_long (hσ : -1 < σ) (hn : n ≤ 2*⌈σ⌉₊+6) :
    Initial (fun T => Long T σ) n := by
  intro T L hw h hs hc ho
  cases hd : ⌈σ⌉₊ with
  | zero =>
    intro u hu b k hk
    exact width_endpoint hw h hs hc (ho.tiny h hw.outer zero_le_one hσ) (by omega) hu b
  | succ d =>
    have hu : (d:ℝ) < σ := Nat.lt_ceil.mp (by omega)
    exact (Band.small_iff d n).mpr (by omega) T L hw h hs hc
      (tiny_nat.mp (ho.tiny h hw.outer zero_le_one hu))

lemma shell_bound (ht : Initial (fun T => Long T σ) n) :
    Initial (fun T => Bound T σ) n := by
  intro T L hw h hs hc ho
  exact ht T L hw h hs hc (ho.long h hw.outer zero_le_one)

theorem initial_long_iff (σ : ℝ) (n : ℕ) :
    Initial (fun T => Long T σ) n ↔ -1 < σ ∧ n ≤ 2*⌈σ⌉₊+6 :=
  ⟨fun ht => shell_upper (shell_bound ht),fun he => shell_long he.1 he.2⟩

theorem initial_bound_iff (σ : ℝ) (n : ℕ) :
    Initial (fun T => Bound T σ) n ↔ -1 < σ ∧ n ≤ 2*⌈σ⌉₊+6 :=
  ⟨shell_upper,fun he => shell_bound (shell_long he.1 he.2)⟩

theorem initial_tiny_iff (σ : ℝ) (n : ℕ) :
    Initial (fun T => Tiny T σ) n ↔ -1 ≤ σ ∧ n ≤ 2*⌊σ+1⌋₊+6 := by
  constructor
  · intro ht
    constructor
    · by_contra! hσ
      have hw := (dust_band fixed_radius).outer
      have h := C1.smooth (dust_smooth (ek 0))
      exact no_shell ht fixed_radius
        (((dust_bound fixed_radius).long h hw zero_le_one).tiny h hw zero_le_one hσ)
    apply (Band.bounded_iff _ _).mp
    intro T L hw h hs hc ho
    have hu := (bound_nat.mpr ho).long h hw.outer zero_le_one
    exact ht T L hw h hs hc (hu.tiny h hw.outer zero_le_one
      (show σ < (⌊σ+1⌋₊:ℝ) by linarith [Nat.lt_floor_add_one (σ+1)]))
  rintro ⟨hσ,hn⟩ T L hw h hs hc ho
  cases hd : ⌊σ+1⌋₊ with
  | zero =>
    intro u hu b k hk
    exact width_endpoint hw h hs hc (ho.mono hσ) (by omega) hu b
  | succ d =>
    have hu : (d:ℝ) ≤ σ := by
      have he := Nat.floor_le (show 0 ≤ σ+1 by linarith)
      rw [hd,Nat.cast_succ] at he
      linarith
    exact (Band.small_iff d n).mpr (by omega) T L hw h hs hc (tiny_nat.mp (ho.mono hu))

theorem initial_free_iff (σ : ℝ) (n : ℕ) :
    Initial (fun T => Free T σ) n ↔ -1 ≤ σ ∧ n ≤ 2*⌊σ+1⌋₊+6 := by
  rw [←initial_tiny_iff]
  constructor <;> intro ht T L hw h hs hc ho
  · exact ht T L hw h hs hc (ho.free h hw.outer zero_le_one)
  exact ht T L hw h hs hc (ho.tiny h hw.outer zero_le_one)

end Gravity.QEI.Graded
