import Gpt.RootWindowLocal

/-!
Sharpness holds at every prescribed location, with fixed reference
intensity, in the class of geodesically complete vacuum plane waves.
The slab and scale are fixed before the proposed bound. The witnesses
meet all contained observations, even at unrequested lengths ≥ L.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Parallel Matrix Set Plane MeasureTheory intervalIntegral
open scoped Matrix.Norms.Operator ContDiff

variable {W : Widths} {α R t a b : ℝ} {D B : ℝ → Mat 2} {f : ℝ → ℝ}

theorem shift_reads (g : W.Reads f) (x : ℝ) : W.Reads (fun y => f (y-x)) := by
  refine ⟨g.1.comp (continuous_id.sub continuous_const),fun _ => g.2.1 _,?_⟩
  intro h hm z
  rw [integral_comp_sub_right f,show z+h-x = z-x+h by ring]
  exact g.2.2 h hm (z-x)

theorem vacuum_counter (hα : 0 < α) (hr : W.L ≤ 2*R) (hs : 16*α*R^2 ≤ 1) (x : ℝ)
    (h : ¬ Controls W.allLong.tests t b) :
    ∃ B D, VacuumSlab R B D ∧ W.Admits R (measured α B) ∧
      b < ∫ y in x..x+t, measured α B y := by
  obtain ⟨f,g,hf,hp,hc⟩ := positive_counter 3 h
  have g' := shift_reads (reads_iff.mpr g) x
  have h₃ : ContDiff ℝ 3 f := by simpa using hf
  obtain ⟨B,D,s,eq⟩ := realize_long hα hr hs g' (h₃.comp (contDiff_id.sub contDiff_const))
    (fun _ => hp _)
  refine ⟨B,D,s,?_⟩
  rw [eq,integral_comp_sub_right f,sub_self,show x+t-x = t by ring]
  exact ⟨long_admits g',hc⟩

theorem vacuum_sharp (hα : 0 < α) (scale : 16*α*R^2 ≤ 1)
    (ht : 0 < t) (hs : t < W.L) (hm : W.L+t ∈ W.S)
    (hr : 2*W.L+t ≤ 2*R) (x : ℝ) (ha : -R ≤ x) (hb : x+t ≤ R) (lo hi : ℝ) :
    (∀ B D, VacuumSlab R B D → W.Admits R (measured α B) →
      lo ≤ (∫ y in x..x+t,measured α B y) ∧ (∫ y in x..x+t,measured α B y) ≤ hi) ↔
      lo ≤ max 0 ((1-W.e)*t-2*W.e*W.L) ∧
        min ((1+W.e)*W.L) ((1+W.e)*t+2*W.e*W.L) ≤ hi := by
  have hr' : W.L ≤ 2*R := by linarith
  have hmem : W.allLong.L+t ∈ W.allLong.S :=
    mem_Ici.mpr (show W.L ≤ W.L+t by linarith)
  have he : W.allLong.reversePrice (-t) = -max 0 ((1-W.e)*t-2*W.e*W.L) := by
    change W.reversePrice (-t) = _
    unfold reversePrice
    simp only [min_def,max_def]
    split_ifs <;> linarith
  constructor
  · intro j
    constructor
    · rw [← neg_le_neg_iff,← he,← reverse_iff (W:=W.allLong) hs hmem]
      by_contra hn
      obtain ⟨B,D,s,g,hf⟩ := vacuum_counter hα hr' scale (x+t) hn
      rw [add_neg_cancel_right,integral_symm] at hf
      exact hf.not_ge (neg_le_neg (j B D s g).1)
    · change W.allLong.leftPrice t ≤ hi
      rw [← forward_iff (W:=W.allLong) ht hs.le hmem]
      by_contra hn
      obtain ⟨B,D,s,g,hf⟩ := vacuum_counter hα hr' scale x hn
      exact hf.not_ge (j B D s g).2
  · rintro ⟨l,u⟩ B D s g
    obtain ⟨hl,hu⟩ := measured_bounds s hα g ht hs hm ha hb hr
    exact ⟨l.trans hl,hu.trans u⟩

#print axioms vacuum_counter
#print axioms vacuum_sharp
end Gravity.Windows.Widths
