import Gpt.RootMarkForce

/-!
For the full range of long windows, exact interpolation of interior
marks is equivalent to a Boolean feasibility problem. A marked slope is
replaced by the upper endpoint unless it is forced to be the lower one.
This operation preserves equality of slopes across a saturated length-L
edge. It never gives 0 on admissible data, even at tolerance 1.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Parallel Matrix Set Plane MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {ι : Type*} {W : Widths} {v u t z α R : ℝ} {X Y V : ι → ℝ}

def roundSlope (W : Widths) (x : ℝ) : ℝ := if x = 1-W.e then 1-W.e else 1+W.e

@[simp] theorem roundSlope_lower (W : Widths) : W.roundSlope (1-W.e) = 1-W.e := by
  simp [roundSlope]

@[simp] theorem roundSlope_upper (W : Widths) : W.roundSlope (1+W.e) = 1+W.e := by
  unfold roundSlope
  split <;> first | rfl | exact Eq.symm ‹_›

theorem Contacts.rounded (p : W.Contacts t z u v) :
    W.Contacts t z (W.roundSlope u) (W.roundSlope v) := by
  refine ⟨p.pos,p.short,?_,?_,p.long,?_,?_⟩
  · intro h e
    obtain ⟨rfl,rfl⟩ := p.shortLo h e
    simp
  · intro h e
    obtain ⟨rfl,rfl⟩ := p.shortHi h e
    simp
  · intro h e
    obtain ⟨h₁,h₂⟩ := p.bottom h e
    exact ⟨congrArg W.roundSlope h₁,fun k => by rw [h₂ k,roundSlope_lower]⟩
  · intro h e
    obtain ⟨h₁,h₂⟩ := p.top h e
    exact ⟨congrArg W.roundSlope h₁,fun k => by rw [h₂ k,roundSlope_upper]⟩

def paint (W : Widths) (a : ι → Bool) (i : ι) := if a i then 1-W.e else 1+W.e

theorem Tangent.painted (h : W.Tangent X Y V) :
    ∃ a : ι → Bool, W.Tangent X Y (W.paint a) := by
  let a := fun i => decide (V i = 1-W.e)
  have he : W.paint a = fun i => W.roundSlope (V i) := by
    funext i
    simp [paint,a,roundSlope]
  refine ⟨a,?_⟩
  rw [he]
  refine ⟨?_,fun i j e => ⟨(h.same i j e).1,congrArg W.roundSlope (h.same i j e).2⟩,
    fun i j e => (h.contact i j e).rounded⟩
  intro i
  unfold roundSlope
  split
  · rename_i h₀
    rw [← h₀]
    exact h.range i
  exact ⟨by linarith [W.lo],by linarith [W.lo],le_rfl⟩

theorem continuous_measured {B D : ℝ → Mat 2} (s : Sandwich R B D) (α : ℝ) :
    Continuous (measured α B) := by
  apply Continuous.div_const
  apply continuous_iff_continuousAt.mpr
  intro t
  have d := (s.smoothB.differentiable (by simp) t).hasDerivAt
  exact ((trace_deriv (d.fun_mul d)).sub
    (((trace_deriv d).pow 2).div_const 2)).continuousAt

theorem Records.paint (h : W.allLong.Records α R X Y)
    (ha : 0 < α) (hR : 3*W.L ≤ 2*R) (hx : ∀ i, X i ∈ Ioo (-R) R) :
    ∃ a : ι → Bool, W.Tangent X Y (W.paint a) := by
  obtain ⟨_,_,s,g,e⟩ := h
  exact (force hR g (continuous_measured s α)
    (fun t ht => div_pos (s.positivePower t ht) ha) hx e).painted

theorem exact_iff [Finite ι] [Nonempty ι]
    (ha : 0 < α) (hR : 3*W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2)
    (hx : ∀ i, X i ∈ Ioo (-R) R) :
    W.allLong.Records α R X Y ↔ ∃ a : ι → Bool, W.Tangent X Y (W.paint a) := by
  refine ⟨fun h => h.paint ha hR hx,?_⟩
  rintro ⟨a,p⟩
  exact Records.of_smooth ha (by change W.L ≤ 2*R;linarith [W.pos]) hs
    (fun i => Ioo_subset_Icc_self (hx i)) p.realize

#print axioms Tangent.painted
#print axioms continuous_measured
#print axioms exact_iff
end Gravity.Windows.Widths
