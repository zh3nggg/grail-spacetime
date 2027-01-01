import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The criterion uses all offsets in the null coordinate. For a profile
of positive apertures, it asks whether long affine segments fit with
unbounded product of slope and cubed half-length.
-/
noncomputable section
namespace Gravity.Tube
open Set

variable {W η : ℝ → ℝ} {β δ R : ℝ}

def Fits (W : ℝ → ℝ) (β δ R : ℝ) : Prop :=
  ∀ t ∈ Icc (-R) R, |β + δ*t| < W t

def Wide (W : ℝ → ℝ) : Prop :=
  ∀ K > 0, ∃ R ≥ 1, ∃ δ > 0, ∃ β : ℝ, K ≤ δ*R^3 ∧ Fits W β δ R

def Fast (η : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → δ*(b-a) ≤ η b - η a

theorem Fast.insert (h : Fast η δ) (hc : Continuous η) (hd : 0 < δ)
    (hr : 0 ≤ R) (hw : ∀ t ∈ Icc (-R) R, |η t| < W t) :
    ∃ β, Fits W β δ R := by
  have ha : -R ≤ R := neg_le_self hr
  obtain ⟨z,_,hl,hu⟩ : ∃ z ∈ Icc (-R) R, (η z ≤ 0 ∨ z = -R) ∧ (0 ≤ η z ∨ z = R) := by
    rcases le_total 0 (η (-R)) with hp|hp
    · exact ⟨-R,left_mem_Icc.mpr ha,Or.inr rfl,Or.inl hp⟩
    rcases le_total (η R) 0 with hn|hn
    · exact ⟨R,right_mem_Icc.mpr ha,Or.inl hn,Or.inr rfl⟩
    obtain ⟨z,hz,h₀⟩ := intermediate_value_Icc ha hc.continuousOn
      (show (0:ℝ) ∈ Icc (η (-R)) (η R) from ⟨hp,hn⟩)
    exact ⟨z,hz,Or.inl h₀.le,Or.inl h₀.ge⟩
  refine ⟨η z - δ*z,fun t ht => lt_of_le_of_lt ?_ (hw t ht)⟩
  rcases lt_trichotomy t z with ht'|rfl|ht'
  · have hh := hl.resolve_right (fun he => ht'.not_ge (he.le.trans ht.1))
    have hn : η z - δ*z + δ*t ≤ 0 := by linarith [mul_le_mul_of_nonneg_left ht'.le hd.le]
    rw [abs_of_nonpos hn]
    linarith [h t z ht'.le,neg_le_abs (η t)]
  · rw [sub_add_cancel]
  · have hh := hu.resolve_right (fun he => ht'.not_ge (ht.2.trans he.ge))
    have hp : 0 ≤ η z - δ*z + δ*t := by linarith [mul_le_mul_of_nonneg_left ht'.le hd.le]
    rw [abs_of_nonneg hp]
    linarith [h z t ht'.le,le_abs_self (η t)]

theorem Fits.bound (h : Fits W β δ R) (hr : 0 ≤ R) :
    2*(δ*R) < W (-R) + W R := by
  have h₁ := (abs_lt.mp (h (-R) (left_mem_Icc.mpr (neg_le_self hr)))).1
  have h₂ := (abs_lt.mp (h R (right_mem_Icc.mpr (neg_le_self hr)))).2
  linarith

theorem wide_of_floor {m : ℝ} (hm : 0 < m) (hw : ∀ t, m ≤ W t) : Wide W := by
  intro K hK
  let R := max 1 (2*K/m)
  have hr : 1 ≤ R := le_max_left _ _
  have hp : 0 < R := zero_lt_one.trans_le hr
  let δ := m/(2*R)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*R = m/2 := by unfold δ; field_simp
  refine ⟨R,hr,δ,hd,0,?_,?_⟩
  · have hk : 2*K ≤ R*m := (div_le_iff₀ hm).mp (le_max_right _ _)
    calc
      K ≤ δ*R*R := by rw [he]; linarith
      _ ≤ δ*R*R*R := le_mul_of_one_le_right (by positivity) hr
      _ = δ*R^3 := by ring
  · intro t ht
    rw [zero_add,abs_mul,abs_of_pos hd]
    have hh := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hd.le
    linarith [hw t]

theorem wide_iff_symmetric (he : ∀ t, W (-t) = W t)
    (hm : ∀ r ≥ 1, ∀ t ∈ Icc (-r) r, W r ≤ W t) :
    Wide W ↔ ∀ K > 0, ∃ R ≥ 1, K ≤ W R * R^2 := by
  constructor
  · intro h K hK
    obtain ⟨R,hr,δ,_,β,hk,hf⟩ := h K hK
    have hh := hf.bound (zero_le_one.trans hr)
    rw [he] at hh
    refine ⟨R,hr,hk.trans ?_⟩
    calc
      δ*R^3 = δ*R*R^2 := by ring
      _ ≤ W R * R^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro h K hK
    obtain ⟨R,hr,h₁⟩ := h (2*K) (by positivity)
    have hp : 0 < R := zero_lt_one.trans_le hr
    have hw : 0 < W R := pos_of_mul_pos_left (show 0 < W R * R^2 by linarith) (sq_nonneg _)
    let δ := W R / (2*R)
    have hd : 0 < δ := by unfold δ; positivity
    have heq : δ*R = W R/2 := by unfold δ; field_simp
    refine ⟨R,hr,δ,hd,0,?_,?_⟩
    · rw [show δ*R^3 = δ*R*R^2 by ring,heq]
      linarith
    · intro t ht
      rw [zero_add,abs_mul,abs_of_pos hd]
      have hh := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hd.le
      linarith [hm R hr t ht]

theorem narrow_of_inverse_square {C : ℝ} (hc : 0 < C)
    (hw : ∀ t : ℝ, 1 ≤ |t| → W t * t^2 ≤ C) : ¬ Wide W := by
  intro h
  obtain ⟨R,hr,δ,_,β,hk,hf⟩ := h (2*C) (by positivity)
  have hp : 0 < R := zero_lt_one.trans_le hr
  have h₁ := hw (-R) (by rw [abs_neg,abs_of_pos hp]; exact hr)
  have h₂ := hw R (by rw [abs_of_pos hp]; exact hr)
  rw [neg_sq] at h₁
  have hh := mul_lt_mul_of_pos_right (hf.bound hp.le) (sq_pos_of_pos hp)
  linarith

end Gravity.Tube
