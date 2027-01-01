import Gpt.GrailQWidthCore
import Mathlib.Geometry.Manifold.SmoothApprox

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

def bill (F : Profile) (u v : ℝ) := |dv F u v| + |dv (dv F) u v|

def cap (F : Profile) (u : ℝ) := sSup (bill F u '' Icc (-1) 1)

lemma bill_cont (hf : smooth2 F) :
    Continuous (fun z : ℝ × ℝ => bill F z.1 z.2) :=
  hf.diff.continuous.abs.add hf.diff.diff.continuous.abs

lemma cap_cont (hf : smooth2 F) : Continuous (cap F) :=
  isCompact_Icc.continuous_sSup (f := bill F) (bill_cont hf)

lemma continuous_slice {f : Profile} (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) (u : ℝ) :
    Continuous (f u) :=
  hf.comp (show Continuous (fun t : ℝ => (u,t)) by fun_prop)

lemma bill_sub (hf : smooth2 F) (u : ℝ) (hv : |v| ≤ 1) :
    bill F u v ≤ cap F u := by
  have hh := continuous_slice (f := bill F) (bill_cont hf) u
  exact le_csSup (isCompact_Icc.image hh).bddAbove ⟨v,abs_le.mp hv,rfl⟩

lemma cap_nonneg (hf : smooth2 F) (u : ℝ) : 0 ≤ cap F u :=
  (show 0 ≤ bill F u 0 by unfold bill; positivity).trans (bill_sub hf u (by norm_num))

lemma Stall.bill_bound (h : Stall F) (hf : smooth2 F) (u v : ℝ) :
    bill F u v ≤ cap F u := by
  rcases le_or_gt |v| 1 with hv|hv
  · exact bill_sub hf u hv
  simpa [bill,h.first hf u v hv,h.second hf u v hv] using cap_nonneg hf u

lemma below (hf : Continuous q) (hp : ∀ u, 0 < q u) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ ∀ u, 0 < L u ∧ L u ≤ q u := by
  let m := fun u => q u/2
  have hm : Continuous m := hf.div_const 2
  obtain ⟨L,hL,hb,_⟩ := hm.exists_contDiff_approx ⊤ hm (fun x => half_pos (hp x))
  refine ⟨L,hL,?_⟩
  intro u
  have hh := hb u
  rw [Real.dist_eq,abs_lt] at hh
  unfold m at hh
  constructor <;> linarith

theorem width_exists (hf : smooth2 F) (hs : Stall F)
    (hq : Continuous q) (hp : ∀ u, 0 < q u) : ∃ L, Width F q L := by
  let m := fun u => min 1 (q u / (1+cap F u))
  have ha (u : ℝ) : 0 < 1+cap F u := add_pos_of_pos_of_nonneg one_pos (cap_nonneg hf u)
  have hc : Continuous m :=
    continuous_const.min (hq.div (continuous_const.add (cap_cont hf)) (fun u => (ha u).ne'))
  obtain ⟨L,hL,hl⟩ := below hc (fun u => lt_min one_pos (div_pos (hp u) (ha u)))
  have ht (u : ℝ) : L u ≤ 1 := (hl u).2.trans (min_le_left _ _)
  have he (u v : ℝ) : L u * bill F u v ≤ q u := by
    have hh : L u * (1+cap F u) ≤ q u :=
      (le_div_iff₀ (ha u)).mp ((hl u).2.trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left ((hs.bill_bound hf u v).trans
      (le_add_of_nonneg_left zero_le_one)) (hl u).1.le).trans hh
  refine ⟨L,hL,fun u => (hl u).1,ht,?_,?_⟩
  · intro u v
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (hl u).1.le).trans (he u v)
  intro u v
  have hh : (L u)^2 ≤ L u := by rw [sq]; exact mul_le_of_le_one_left (hl u).1.le (ht u)
  exact (mul_le_mul hh (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
      (hl u).1.le).trans (he u v)

#print axioms cap_cont
#print axioms width_exists

end Tube
end Gravity.QEI
