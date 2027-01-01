import Gpt.GravityOriginPairTransfer
import Gpt.GravityPairNecessary

/-!
Prescribed readings for the positive set A, the weak set B and an outer
null Fσ cover Z. The same schedule is used throughout.
-/
noncomputable section
namespace Gravity

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Operator Topology ContDiff

variable {A B Z : Set ℝ} {a b : ℝ}

namespace Parallel

def OriginTable (A B Z : Set ℝ) (a b : ℝ) (f : ℝ × ℝ → EReal) : Prop :=
  ∀ x : ℝ,
    (x ∈ A → Tendsto f (cutFilter (translated Origin.schedule x)) (𝓝 (a:EReal)) ∧
      liminf f (cutFilter (translated Origin.schedule x)) = (a:EReal)) ∧
    (x ∈ B → x ∉ A → liminf f (cutFilter (translated Origin.schedule x)) = 0) ∧
    (x ∉ B → (b:EReal) ≤ liminf f (cutFilter (translated Origin.schedule x)) ∧
      liminf f (cutFilter (translated Origin.schedule x)) < 0) ∧
    (x ∉ Z → liminf f (cutFilter (translated Origin.schedule x)) = (b:EReal))

theorem OriginTable.loci {f : ℝ × ℝ → EReal}
    (ht : OriginTable A B Z a b f) (_hab : A ⊆ B) (ha : 0 < a) :
    A = {x | 0 < liminf f (cutFilter (translated Origin.schedule x))} ∧
    B = {x | 0 ≤ liminf f (cutFilter (translated Origin.schedule x))} := by
  have hp (x : ℝ) (hx : x ∈ A) :
      0 < liminf f (cutFilter (translated Origin.schedule x)) := by
    rw [((ht x).1 hx).2]
    exact EReal.coe_pos.mpr ha
  constructor
  · ext x
    refine ⟨hp x,fun hh => by_contra fun hx => ?_⟩
    by_cases h : x ∈ B
    · exact (ne_of_gt hh) ((ht x).2.1 h hx)
    · exact (not_lt.mpr ((ht x).2.2.1 h).2.le) hh
  · ext x
    constructor
    · intro hx
      by_cases h : x ∈ A
      · exact (hp x h).le
      · exact ((ht x).2.1 hx h).ge
    · intro hh
      exact by_contra fun hx => not_le.mpr ((ht x).2.2.1 hx).2 hh

end Parallel

namespace Origin

open Parallel

/-- Smooth inputs to the integral calibration, before passing to the Riccati field. -/
structure PairSelector (A B Z : Set ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  integrable : Integrable (fun t => f t ^ 2)
  cost_lt : (∫ t, f t ^ 2) < -b/(a-b)^2
  bounds : ∀ t, f t ∈ Icc (0:ℝ) 1
  vanish : ∀ t ≤ 0, f t = 0
  one : f 1 = 1
  samples : ∀ x : ℝ,
    (x ∈ A → ∀ᶠ i in atTop, (a-b) * f (center i - x) = a-b) ∧
    (x ∈ B → x ∉ A → liminf (fun i => (a-b) * f (center i - x)) atTop = -b) ∧
    (x ∉ B → liminf (fun i => (a-b) * f (center i - x)) atTop < -b) ∧
    (x ∉ Z → liminf (fun i => (a-b) * f (center i - x)) atTop = 0)

/-- Realize the three signs and both levels by a single scalar profile. -/
theorem PairSelector.table {f : ℝ → ℝ} (g : PairSelector A B Z a b f)
    (ha : 0 < a) (hb : b < 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ a ≤ cut (isoR 1 θ) 1 2 ∧
      cut (isoR 1 θ) 0 2 < 0 ∧ deficit (isoQ 1 θ) = (b:EReal) ∧
      OriginTable A B Z a b (fun p => (cut (isoR 1 θ) p.1 p.2 : EReal)) := by
  have hd := sub_pos.mpr (hb.trans ha)
  obtain ⟨θ,ht,hi,he,h₁,hz,hl,hzero,hpos⟩ :=
    compensate g.smooth g.integrable g.bounds g.vanish g.one hd g.cost_lt
  have ho := shear_free zero_lt_one ht
  refine ⟨θ,ht,?_,compensation_cut ht hzero hpos (hz 2 le_rfl),?_,?_⟩
  · have hu := cut_bound hi ho.nonneg (u := 1) (v := 2) (by norm_num) (by norm_num)
    rw [ho.cut_formula,h₁,hz 2 le_rfl]
    linarith
  · rw [deficit_integrable hi ho.nonneg,he,neg_neg]
  · intro x
    let w : ℕ → ℝ := fun i => (a-b) * f (center i - x)
    have hw (i : ℕ) : w i ∈ Icc 0 (a-b) :=
      ⟨mul_nonneg hd.le (g.bounds _).1,mul_le_of_le_one_right hd.le (g.bounds _).2⟩
    have hs : ∀ᶠ i in atTop, θ (-(center i - x)) = w i := by
      obtain ⟨k,hk⟩ := exists_nat_ge x
      filter_upwards [eventually_ge_atTop k] with i hi'
      exact hl _ (sub_nonneg.mpr (hk.trans
        ((by exact_mod_cast hi' : (k:ℝ) ≤ i).trans (center_large i))))
    have hc : (cutFilter (translated schedule x)).NeBot :=
      cut_neBot_iff_cofinal.mpr (schedule_cofinal.translated x)
    have eq := schedule_liminf ho hi he hz x w hw hs
    obtain ⟨hA,hB,hN,hZ⟩ := g.samples x
    refine ⟨?_,?_,?_,?_⟩
    · intro hx
      have hh : ∀ᶠ p in cutFilter (translated schedule x), θ (-p.1) = a-b :=
        (schedule_eventually x).mpr ((hs.and (hA hx)).mono fun _ hh => hh.1.trans hh.2)
      have hh' := hit_limit ho hi he hz hh
      exact ⟨hh',hh'.liminf_eq⟩
    · intro hx hy
      have h' : liminf w atTop = -b := hB hx hy
      rw [eq,h',neg_add_cancel,EReal.coe_zero]
    · intro hx
      have h' : liminf w atTop < -b := hN hx
      have h'' : 0 ≤ liminf w atTop :=
        le_liminf_of_le (isCoboundedUnder_ge_of_le _ (fun i => (hw i).2))
          (Eventually.of_forall fun i => (hw i).1)
      rw [eq]
      exact ⟨EReal.coe_le_coe_iff.mpr (by linarith),by exact_mod_cast (show liminf w atTop + b < 0 by linarith)⟩
    · intro hx
      have h' : liminf w atTop = 0 := hZ hx
      rw [eq,h',zero_add]

end Origin
end Gravity
