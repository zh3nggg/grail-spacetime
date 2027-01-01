import Gpt.RootWindowAllowed
import Gpt.RootWindowOptimal
import Gpt.RootWindowSandwich

/-!
The exact set of integrals for smooth vacuum sandwich waves, from a
common vertex and at any prescribed target location with room on
one side. Either boundary of the observing interval may be used.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Parallel Matrix Set Plane MeasureTheory intervalIntegral
open scoped Matrix.Norms.Operator ContDiff

def Realizable (W : Widths) (α R x t z : ℝ) :=
  ∃ B D, Sandwich R B D ∧ W.Admits R (measured α B) ∧
    (∫ y in x..x+t, measured α B y) = z

variable {W : Widths} {α R x t z : ℝ} {D B : ℝ → Mat 2} {f : ℝ → ℝ}

theorem long_smooth (ha : 0 < α) (hr : W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2)
    (g : W.allLong.Reads f) (hf : ContDiff ℝ ∞ f) (hp : ∀ t, 0 < f t) :
    ∃ B D, Sandwich R B D ∧ EqOn (measured α B) f (Icc (-R) R) := by
  have hR : 0 < R := by linarith [W.pos]
  apply smooth_realize ha hR hf hp
  have h := (abs_le.mp (g.2.2 (2*R) (mem_Ici.mpr hr) (-R))).2
  rw [show -R + 2*R = R by ring] at h
  change _ ≤ W.e*(2*R) at h
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ R*α by positivity)]

theorem realize_all (ha : 0 < α) (hr : W.L ≤ 2*R) (scale : (1+W.e)*α*R^2 < 2)
    (ht : 0 < t) (hs : t < W.L) (hx : -R ≤ x) (hx' : x+t ≤ R)
    (hz : W.Allowed t z) : W.allLong.Realizable α R x t z := by
  obtain ⟨f,g,hf,hp,hz⟩ := attain (W:=W.allLong) ht hs hz
  have g' := shift_reads g x
  obtain ⟨B,D,s,eq⟩ := long_smooth ha hr scale g' (hf.comp (contDiff_id.sub contDiff_const))
    (fun _ => hp _)
  refine ⟨B,D,s,?_,?_⟩
  · intro l hl u h₁ h₂
    have hh := W.pos.trans_le (W.allLong.least hl)
    rw [intervalIntegral.integral_congr (eq.mono (uIcc_subset_Icc
      (show u ∈ Icc (-R) R from ⟨h₁,by linarith⟩) (show u+l ∈ Icc (-R) R from ⟨by linarith,h₂⟩)))]
    exact g'.2.2 l hl u
  rw [intervalIntegral.integral_congr (eq.mono (uIcc_subset_Icc
      (show x ∈ Icc (-R) R from ⟨hx,by linarith⟩) (show x+t ∈ Icc (-R) R from ⟨by linarith,hx'⟩))),
    integral_comp_sub_right f,sub_self,show x+t-x = t by ring]
  exact hz

theorem sandwich_iff (hα : 0 < α) (scale : (1+W.e)*α*R^2 < 2)
    (ht : 0 < t) (hs : t < W.L) (hm : W.L+t ∈ W.S)
    (hx : -R ≤ x) (hx' : x+t ≤ R) (side : -R ≤ x-W.L ∨ x+t+W.L ≤ R) :
    W.Realizable α R x t z ↔ W.Allowed t z := by
  constructor
  · rintro ⟨B,D,s,g,rfl⟩
    exact allowed g (s.toVacuumSlab.power_cont.div_const α)
      (fun u hu => div_pos (s.positivePower u hu) hα) ht hs hm hx hx' side
  · intro hz
    obtain ⟨B,D,s,g,he⟩ := realize_all hα (by rcases side with h|h <;> linarith)
      scale ht hs hx hx' hz
    exact ⟨B,D,s,fun l hl => g l (mem_Ici.mpr (W.least hl)),he⟩

theorem exact_range (hα : 0 < α) (scale : (1+W.e)*α*R^2 < 2)
    (ht : 0 < t) (hs : t < W.L) (hm : W.L+t ∈ W.S)
    (hr : 2*W.L+t ≤ 2*R) (hx : -R ≤ x) (hx' : x+t ≤ R) :
    (∃ B D, Sandwich R B D ∧ W.Admits R (measured α B) ∧
      (∫ y in x..x+t, measured α B y) = z) ↔
      0 < z ∧ z < (1+W.e)*W.L ∧ (1-W.e)*t-2*W.e*W.L ≤ z ∧ z ≤ (1+W.e)*t+2*W.e*W.L := by
  apply sandwich_iff hα scale ht hs hm hx hx'
  by_cases h : -R ≤ x-W.L
  · exact Or.inl h
  · exact Or.inr (by linarith)

#print axioms long_smooth
#print axioms realize_all
#print axioms sandwich_iff
#print axioms exact_range
end Gravity.Windows.Widths
