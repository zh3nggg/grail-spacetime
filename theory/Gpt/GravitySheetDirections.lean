import Gpt.GravitySheetSaturation

/-!
Only the event order on the origin sheet is used. Vertical lines
give complete real intervals. Horizontal lines do so locally. The
axis choice on intersecting intervals has to be complementary.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {s t : ℝ} {F : Label ≃ Label}

def PointAxis (p q : Label) : Prop := p.1 = q.1 ∨ p.2 = q.2
def Upright (F : Label ≃ Label) (s : ℝ) : Prop := ∀ a b, (F (s,a)).1 = (F (s,b)).1
def LevelLine (F : Label ≃ Label) (s : ℝ) : Prop := ∀ a b, (F (s,a)).2 = (F (s,b)).2

theorem PointAxis.symm {p q : Label} (h : PointAxis p q) : PointAxis q p :=
  h.imp Eq.symm Eq.symm

theorem PointAxis.comparable {p q : Label} (h : PointAxis p q) (D : ℝ → Mat n) :
    onSheet D 0 p q ∨ onSheet D 0 q p := by
  rcases h with hu|hv
  · exact (le_total p.2 q.2).imp (origin_product D hu.le) (origin_product D hu.ge)
  · exact (le_total p.1 q.1).imp (fun h => origin_product D h hv.le)
      (fun h => origin_product D h hv.ge)

theorem axes_exclusive (hu : Upright F s) (hv : LevelLine F s) : False := by
  have hh : F (s,0) = F (s,1) := Prod.ext (hu _ _) (hv _ _)
  exact zero_ne_one (congrArg Prod.snd (F.injective hh))

theorem axes_alternative (h : ∀ a b, PointAxis (F (s,a)) (F (s,b))) :
    Upright F s ∨ LevelLine F s := by
  by_cases hu : Upright F s
  · exact Or.inl hu
  right
  unfold Upright at hu
  push Not at hu
  obtain ⟨a,b,hab⟩ := hu
  have he := (h a b).resolve_left hab
  have ht (r : ℝ) : (F (s,r)).2 = (F (s,a)).2 := by
    rcases h r a with ha|ha
    · exact ((h r b).resolve_left (fun e => hab (ha.symm.trans e))).trans he.symm
    · exact ha
  exact fun v w => (ht v).trans (ht w).symm

theorem SheetMatch.vertical_axes (h : SheetMatch D E T)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (s : ℝ) :
    Upright (T (origin n)) s ∨ LevelLine (T (origin n)) s := by
  apply axes_alternative
  have hh (a b : ℝ) (hab : a ≤ b) : PointAxis (T (origin n) (s,a)) (T (origin n) (s,b)) :=
    (origin_axes he ht (h.segment (origin n) (vertical_segment D 0 s hab))).2.2
  intro a b
  rcases le_total a b with hl|hl
  · exact hh a b hl
  · exact (hh b a hl).symm

theorem SheetMatch.crossing (h : SheetMatch D E T) (hst : s < t)
    (hseg : ∀ a : ℝ, ChartSegment (onSheet D 0) (s,a) (t,a))
    (hw : ∀ a b : ℝ, onSheet D 0 (s,a) (t,b) → a ≤ b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (v : ℝ) :
    (Upright (T (origin n)) s ∧ Upright (T (origin n)) t ∧
        (T (origin n) (s,v)).2 = (T (origin n) (t,v)).2) ∨
    (LevelLine (T (origin n)) s ∧ LevelLine (T (origin n)) t ∧
        (T (origin n) (s,v)).1 = (T (origin n) (t,v)).1) := by
  let F := T (origin n)
  have hc : ∀ a b, onSheet D 0 a b ↔ onSheet E 0 (F a) (F b) := h (origin n) (origin n)
  have no (a b : ℝ) (hab : b < a) : ¬ PointAxis (F (s,a)) (F (t,b)) := by
    intro hx
    rcases hx.comparable E with h₁|h₁
    · exact hab.not_ge (hw a b ((hc _ _).mpr h₁))
    · exact hst.not_ge (Reach.u_le ((hc _ _).mpr h₁))
  have hl := no (v+1) v (by linarith)
  have hr := no v (v-1) (by linarith)
  have hs' := h.vertical_axes he ht s
  have ht' := h.vertical_axes he ht t
  rcases (origin_axes he ht (h.segment (origin n) (hseg v))).2.2 with hu|hv
  · exact Or.inr ⟨hs'.resolve_left (fun hn => hl (Or.inl ((hn _ _).trans hu))),
      ht'.resolve_left (fun hn => hr (Or.inl (hu.trans (hn _ _)))),hu⟩
  · exact Or.inl ⟨hs'.resolve_right (fun hn => hl (Or.inr ((hn _ _).trans hv))),
      ht'.resolve_right (fun hn => hr (Or.inr (hv.trans (hn _ _)))),hv⟩

end Gravity.Plane
