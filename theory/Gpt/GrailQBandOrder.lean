import Gpt.GrailQBandPrice

/-! The retained moment order in a fixed-width neighborhood of the double cone. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

def Brief (S : Tensor) (m : ℕ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∀ T : ℝ,
    ∃ R : ℝ, T ≤ R ∧ R^m * window S A R < ε * R^4

lemma Brief.mono (hw : Brief S m) (hn : n ≤ m) : Brief S n := by
  intro A hA ε hε T
  obtain ⟨R,hR,hr⟩ := hw A hA ε hε (max T 1)
  obtain ⟨ht,hg⟩ := max_le_iff.mp hR
  exact ⟨R,ht,(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg hn)
    (window_nonneg _ _ _)).trans_lt hr⟩

lemma brief_vanishing (hw : Vanishing S d) : Brief S (d+4) := by
  intro A hA ε hε T
  obtain ⟨R,hR,hr⟩ := hw A hA ε hε (max T 1)
  obtain ⟨ht,hg⟩ := max_le_iff.mp hR
  refine ⟨R,ht,?_⟩
  rw [pow_add,mul_right_comm]
  exact mul_lt_mul_of_pos_right hr (pow_pos (zero_lt_one.trans_le hg) _)

lemma brief_order (hw : Order S d) : Brief S (d+3) := by
  intro A hA ε hε T
  obtain ⟨R,hR,hr⟩ := hw.below A hA ε hε (max T 1)
  obtain ⟨ht,hg⟩ := max_le_iff.mp hR
  refine ⟨R,ht,?_⟩
  rw [show d+3=d+2+1 from rfl,pow_succ,mul_right_comm,
    show ε*R^4=ε*R^3*R by ring]
  exact mul_lt_mul_of_pos_right hr (zero_lt_one.trans_le hg)

lemma price_algebra (j k : ℕ) {P C W : ℝ} (hr : 0 < R)
    (h : |(4*R)^3 * (P / (4*R)^(2*j))| ≤ C*R^k/R^(j+1) * W) :
    4^3 * |P| * R^4 ≤ (4^(2*j)*C) * (R^(j+k)*W) := by
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < (4*R)^3),
    abs_of_pos (by positivity : 0 < (4*R)^(2*j)),←mul_div_assoc,
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)] at h
  apply le_of_mul_le_mul_right _ (pow_pos hr j)
  convert h using 1 <;> ring

lemma Brief.force (hw : Brief S (j₀+k₀)) (hA : 1 < A) {P C : ℝ} (hc : 0 < C)
    (hb : ∀ {R : ℝ}, 0 < R → B ≤ R →
      |(4*R)^3 * (P / (4*R)^(2*j₀))| ≤ C*R^k₀/R^(j₀+1) * window S A R) :
    P = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hn
  obtain ⟨R,hR,hr⟩ := hw A hA (4^3*|P|/(4^(2*j₀)*C)) (by positivity) (max B 1)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hR
  have ht := zero_lt_one.trans_le h₂
  rw [div_mul_eq_mul_div,lt_div_iff₀' (by positivity)] at hr
  exact hr.not_ge (price_algebra _ _ ht (hb ht h₁))

lemma Width.next (hw : Width S L) (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (j k : ℕ) (hn : 2 < 2*(j+1)+k) (hh : Brief S (j+1+k))
    (hz : ∀ i < 2*(j+1)+k, ZeroRay S i) :
    ZeroRay S (2*(j+1)+k) := by
  intro v hv a
  obtain ⟨C,hC,hb⟩ := hw.main_price h hc hv a (j+1) k hz
  have hu : 0 < test v (j+1) k :=
    div_pos (pow_pos (defect_pos hv.1.1) _) (by positivity)
  have he : mass v (iteratedDeriv (j+1) (screen (j+1) k)) ≠ 0 :=
    sensor_mass hv.1.1 hn
  refine (mul_eq_zero.mp (show mass v (iteratedDeriv (j+1) (screen (j+1) k)) *
    rayMoment S (2*(j+1)+k) v a = 0 from ?_)).resolve_left he
  refine (mul_eq_zero.mp (show test v (j+1) k * _ = 0 from ?_)).resolve_left hu.ne'
  apply hh.force (B := width a L) (factor hv.1.1) hC
  intro R hr ha
  have hp := hb hr ha
  rw [principal_main h hs hc hv a j k hz (by positivity),div_mul_eq_mul_div] at hp
  exact hp

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma Width.extend (hw : Width S L) (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (hh : Brief S m) (hz : ∀ i ≤ 2, ZeroRay S i) :
    ∀ n ≤ 2*m, ZeroRay S n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h₀ : n ≤ 2
    · exact hz n h₀
    let j := n/2-1
    let k := n%2
    have he : n = 2*(j+1)+k := by unfold j k; omega
    have hf : Brief S (j+1+k) := hh.mono (by unfold j k; omega)
    rw [he]
    exact hw.next h hs hc j k (by omega) hf (fun i hi => ih i (by omega) (by omega))

theorem small_annuli (hw : Width S L) (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (hh : Vanishing S d) (hn : n ≤ 2*d+8) (hv : v ∈ Patch S) (b : Vel) :
    M S n v b = 0 := by
  have hz (i : ℕ) (hi : i ≤ 2) : ZeroRay S i := by
    intro w hu a
    rw [←read_power h hu.1]
    exact Both.tested h hs hc hw.outer zero_le_one hw.positive hh (by omega) hu a
  rw [M,read_power h hv.1]
  exact hw.extend h hs hc (brief_vanishing hh) hz n (by omega) v hv b

theorem cost (hw : Width S L) (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (hn : n ≤ 2*d+8) (hv : v ∈ Patch S) (hz : M S n v b ≠ 0) : Cost S d :=
  Classical.byContradiction fun he => hz (small_annuli hw h hs hc (price.mpr he) hn hv b)

theorem bounded_zero (hw : Width S L) (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (hh : Order S d) (he : ∀ u ∈ Patch S, ∀ b, amount S u b = 0)
    (hn : n ≤ 2*d+6) (hv : v ∈ Patch S) (b : Vel) : M S n v b = 0 := by
  have hz (i : ℕ) (hi : i ≤ 2) : ZeroRay S i := by
    intro w hu a
    rw [← read_power h hu.1]
    exact finite_order h hs hc hw.outer zero_le_one hw.positive (patch_open _)
      inter_subset_left he hh.below (by omega) hu a
  rw [M,read_power h hv.1]
  exact hw.extend h hs hc (brief_order hh) hz n (by omega) v hv b

end Gravity.QEI.Band
