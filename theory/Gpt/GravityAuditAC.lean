import Gpt.GravityCausalCurve
import Mathlib.Order.Interval.Set.Disjoint

/-!
Glue two absolutely continuous curves by constant extension and a
translation of the parameter. This argument uses the definition by
disjoint intervals, hence applies to all normed target spaces.
-/
noncomputable section
namespace Gravity.Plane.PathGlue
open Set MeasureTheory Filter AbsolutelyContinuousOnInterval
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X]
  {P Q : ℝ → X} {a b c d : ℝ}

theorem reparametrize (hp : AbsolutelyContinuousOnInterval P a b)
    {f : ℝ → ℝ} (hf : Monotone f) (hl : ∀ s t, dist (f s) (f t) ≤ dist s t)
    (hi : MapsTo f (uIcc c d) (uIcc a b)) :
    AbsolutelyContinuousOnInterval (P ∘ f) c d := by
  rw [absolutelyContinuousOnInterval_iff] at hp ⊢
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := hp ε he
  refine ⟨δ,hd,?_⟩
  rintro ⟨n,I⟩ hI hlen
  let J (i : ℕ) := (f (I i).1,f (I i).2)
  have hj : (n,J) ∈ disjWithin a b := by
    refine ⟨fun i h => ⟨hi (hI.1 i h).1,hi (hI.1 i h).2⟩,?_⟩
    intro i hi j hj hij
    have hh := hI.2 hi hj hij
    change Disjoint (uIoc (I i).1 (I i).2) (uIoc (I j).1 (I j).2) at hh
    change Disjoint (uIoc (J i).1 (J i).2) (uIoc (J j).1 (J j).2)
    simp only [uIoc,Ioc_disjoint_Ioc] at hh ⊢
    simpa only [J,hf.map_min,hf.map_max] using hf hh
  exact hδ (n,J) hj (lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => hl _ _)) hlen)

def splice (P Q : ℝ → X) (b c t : ℝ) : X :=
  P (min t b) + Q (max t b + (c-b)) - Q c

theorem left {t : ℝ} (ht : t ≤ b) : splice P Q b c t = P t := by
  simp [splice,min_eq_left ht,max_eq_right ht]

theorem right (h : P b = Q c) {t : ℝ} (ht : b ≤ t) :
    splice P Q b c t = Q (t + (c-b)) := by
  rw [splice,min_eq_right ht,max_eq_left ht,h]
  abel

theorem ac [NormedSpace ℝ X] (hp : AbsolutelyContinuousOnInterval P a b)
    (hq : AbsolutelyContinuousOnInterval Q c d) (hab : a ≤ b) (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (splice P Q b c) a (d-(c-b)) := by
  have he : b ≤ d-(c-b) := by linarith
  have h₁ : AbsolutelyContinuousOnInterval (P ∘ fun t => min t b) a (d-(c-b)) := by
    apply reparametrize hp (fun _ _ h => min_le_min_right b h)
    · intro s t
      simp only [Real.dist_eq]
      rcases le_total s b with hs|hs <;> rcases le_total t b with ht|ht <;>
        simp only [min_eq_left,min_eq_right,hs,ht] <;>
        apply abs_le.mpr <;> constructor <;>
        linarith [neg_le_abs (s-t),le_abs_self (s-t),abs_nonneg (s-t)]
    · rw [uIcc_of_le (hab.trans he),uIcc_of_le hab]
      exact fun _ ht => ⟨le_min ht.1 hab,min_le_right _ _⟩
  have h₂ : AbsolutelyContinuousOnInterval (Q ∘ fun t => max t b + (c-b)) a (d-(c-b)) := by
    apply reparametrize hq (fun _ _ h => add_le_add_left (max_le_max_right b h) _)
    · intro s t
      simp only [Real.dist_eq,add_sub_add_right_eq_sub]
      rcases le_total s b with hs|hs <;> rcases le_total t b with ht|ht <;>
        simp only [max_eq_left,max_eq_right,hs,ht] <;>
        apply abs_le.mpr <;> constructor <;>
        linarith [neg_le_abs (s-t),le_abs_self (s-t),abs_nonneg (s-t)]
    · rw [uIcc_of_le (hab.trans he),uIcc_of_le hcd]
      intro t ht
      exact ⟨by linarith [le_max_right t b],by linarith [max_le ht.2 he]⟩
  have hc : AbsolutelyContinuousOnInterval (fun _ => Q c) a (d-(c-b)) :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => Q c) (uIcc a (d-(c-b))) from
      contDiffOn_const).absolutelyContinuousOnInterval
  exact (h₁.add h₂).sub hc

end Gravity.Plane.PathGlue
