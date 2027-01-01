import Gpt.GravitySheetAxis
import Gpt.GravityAuditDilation

/-!
A strict drop in the second coordinate would saturate all vertical
levels between the two origin phases. The resulting order interval
cannot be order-isomorphic to a compact real interval. This is the
step where long focused pairs are excluded without assuming
closedness of the full causal relation.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {s t a b : ℝ} {p q : Label}

theorem origin_lower (h : onSheet D 0 p q) (ha : a ≤ p.2) :
    onSheet D 0 (p.1,a) q := by
  rcases le_or_gt p.2 q.2 with he|he
  · exact origin_product D (Reach.u_le h) (ha.trans he)
  · exact origin_saturate h he _ _

theorem origin_not_decrease (h : ChartSegment (onSheet D 0) p q) : p.2 ≤ q.2 := by
  by_contra! hq
  let A : Set Label := {z | z.1 = p.1 ∧ p.2 ≤ z.2}
  have hA (z : Label) (hz : z ∈ A) : onSheet D 0 p z ∧ onSheet D 0 z q := by
    refine ⟨origin_product D hz.1.ge hz.2,?_⟩
    change Reach (g D) (co z.1 z.2 0) (co q.1 q.2 0)
    rw [hz.1]
    exact origin_saturate h.rel hq _ _
  obtain ⟨x,_,hx,hb,hl⟩ := h.complete A ⟨p,rfl,le_rfl⟩ hA
  let z : Label := (p.1,max p.2 x.2+1)
  have hz : z ∈ A := ⟨rfl,(le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hh : x.2 < z.2 := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  let y : Label := (x.1,x.2-1)
  have hs : ∀ a b, Reach (g D) (co p.1 a 0) (co x.1 b 0) :=
    origin_saturate (hb z hz) hh
  have hL : onSheet D 0 p y := hs _ _
  have hR : onSheet D 0 y q := origin_lower hx (sub_le_self _ zero_le_one)
  have hy : ∀ u ∈ A, onSheet D 0 u y := by
    intro u hu
    change Reach (g D) (co u.1 u.2 0) (co x.1 y.2 0)
    rw [hu.1]
    exact hs _ _
  have he : x.2 ≤ x.2-1 := (vertical_iff_all D 0 x.1 _ _).mp (hl y hL hR hy)
  linarith

theorem origin_axes (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : ChartSegment (onSheet D 0) p q) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ (p.1 = q.1 ∨ p.2 = q.2) := by
  have hu : p.1 ≤ q.1 := Reach.u_le h.rel
  have hv := origin_not_decrease h
  refine ⟨hu,hv,?_⟩
  exact hu.eq_or_lt.imp_right (fun hl => le_antisymm hv (origin_not_both_increase hd hs h hl))

end Gravity.Plane
