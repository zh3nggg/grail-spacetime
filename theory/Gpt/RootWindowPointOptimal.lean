import Gpt.RootWindowObservatory
import Gpt.RootWindowAmplification

/-!
Sharp transfer for beams from a point. The observers may be fixed first,
including their reference power. Only contained windows are tested.
The witnesses are normalized Jacobi maps from a common earlier vertex.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Parallel Matrix Set Plane MeasureTheory intervalIntegral
open scoped Matrix.Norms.Operator ContDiff

def PointCap (W : Widths) (α R x t c : ℝ) :=
  ∀ B D, PointSlab R B D → W.Admits R (measured α B) →
    |(∫ y in x..x+t, measured α B y)/t-1| ≤ c

variable {W : Widths} {α R t a b x c : ℝ} {D B : ℝ → Mat 2} {f : ℝ → ℝ}

theorem point_long (ha : 0 < α) (hr : W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2)
    (g : W.allLong.Reads f) (hf : ContDiff ℝ 3 f) (hp : ∀ t, 0 < f t) :
    ∃ B D, PointSlab R B D ∧ EqOn (measured α B) f (Icc (-R) R) := by
  have hR : 0 < R := by linarith [W.pos]
  apply point_realize ha hR hf hp
  have h := (abs_le.mp (g.2.2 (2*R) (mem_Ici.mpr hr) (-R))).2
  rw [show -R + 2*R = R by ring] at h
  change _ ≤ W.e*(2*R) at h
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ R*α by positivity)]

theorem point_counter (hα : 0 < α) (hr : W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2)
    (x : ℝ) (hx : x ∈ Icc (-R) R) (hx' : x+t ∈ Icc (-R) R)
    (h : ¬ Controls W.allLong.tests t b) :
    ∃ B D, PointSlab R B D ∧ W.Admits R (measured α B) ∧
      b < ∫ y in x..x+t, measured α B y := by
  obtain ⟨f,g,hf,hp,hc⟩ := positive_counter 3 h
  have g' := shift_reads (reads_iff.mpr g) x
  have h₃ : ContDiff ℝ 3 f := by simpa using hf
  obtain ⟨B,D,s,eq⟩ := point_long hα hr hs g' (h₃.comp (contDiff_id.sub contDiff_const))
    (fun _ => hp _)
  refine ⟨B,D,s,?_,?_⟩
  · intro l hl z h₁ h₂
    have hh := W.pos.trans_le (W.least hl)
    rw [intervalIntegral.integral_congr (eq.mono (uIcc_subset_Icc
      (show z ∈ Icc (-R) R from ⟨h₁,by linarith⟩) (show z+l ∈ Icc (-R) R from ⟨by linarith,h₂⟩)))]
    exact long_admits g' l hl z h₁ h₂
  rw [intervalIntegral.integral_congr (eq.mono (uIcc_subset_Icc hx hx')),
    integral_comp_sub_right f,sub_self,show x+t-x = t by ring]
  exact hc

theorem point_sharp (hα : 0 < α) (scale : (1+W.e)*α*R^2 < 2)
    (ht : 0 < t) (hs : t < W.L) (hm : W.L+t ∈ W.S)
    (hr : 2*W.L+t ≤ 2*R) (x : ℝ) (ha : -R ≤ x) (hb : x+t ≤ R) (lo hi : ℝ) :
    (∀ B D, PointSlab R B D → W.Admits R (measured α B) →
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
      obtain ⟨B,D,s,g,hf⟩ := point_counter hα hr' scale (x+t) ⟨by linarith,hb⟩ ⟨by linarith,by linarith⟩ hn
      rw [add_neg_cancel_right,integral_symm] at hf
      exact hf.not_ge (neg_le_neg (j B D s g).1)
    · change W.allLong.leftPrice t ≤ hi
      rw [← forward_iff (W:=W.allLong) ht hs.le hmem]
      by_contra hn
      obtain ⟨B,D,s,g,hf⟩ := point_counter hα hr' scale x ⟨ha,by linarith⟩ ⟨by linarith,hb⟩ hn
      exact hf.not_ge (j B D s g).2
  · rintro ⟨l,u⟩ B D s g
    obtain ⟨hl,hu⟩ := measured_bounds s.toVacuumSlab hα g ht hs hm ha hb hr
    exact ⟨l.trans hl,hu.trans u⟩

theorem point_transfer (hα : 0 < α) (scale : (1+W.e)*α*R^2 < 2) (ht : 0 < t)
    (hs : t < W.L) (hm : W.L+t ∈ W.S) (hr : 2*W.L+t ≤ 2*R)
    (ha : -R ≤ x) (hb : x+t ≤ R) :
    W.PointCap α R x t c ↔ W.DeviatesAtMost t c := by
  have eq (z : ℝ) : |z/t-1| ≤ c ↔ (1-c)*t ≤ z ∧ z ≤ (1+c)*t := by
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ ht,div_le_iff₀ ht]
    rw [add_comm c,add_comm (-c),← sub_eq_add_neg]
  unfold PointCap DeviatesAtMost
  simp only [eq]
  rw [point_sharp hα scale ht hs hm hr x ha hb,two_windows ht hs hm]

theorem point_amplification (hα : 0 < α) (scale : (1+W.e)*α*R^2 < 2) (ht : 0 < t)
    (hs : t < W.L) (hm : W.L+t ∈ W.S) (hr : 2*W.L+t ≤ 2*R)
    (ha : -R ≤ x) (hb : x+t ≤ R) :
    W.PointCap α R x t c ↔ W.amplification t ≤ c := by
  rw [point_transfer hα scale ht hs hm hr ha hb,amplification_iff ht hs hm]

theorem point_rate (hα : 0 < α) (scale : (1+W.e)*α*R^2 < 2) (ht : 0 < t)
    (hs : 2*t ≤ W.L) (he : 3*W.e ≤ 1) (hm : W.L+t ∈ W.S)
    (hr : 2*W.L+t ≤ 2*R) (ha : -R ≤ x) (hb : x+t ≤ R) :
    W.PointCap α R x t c ↔ W.e*(1+2*W.L/t) ≤ c := by
  rw [point_transfer hα scale ht (by linarith) hm hr ha hb,error_iff ht hs he hm]

#print axioms point_counter
#print axioms point_sharp
#print axioms point_amplification
#print axioms point_rate
end Gravity.Windows.Widths
