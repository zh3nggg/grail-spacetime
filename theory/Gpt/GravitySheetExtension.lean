import Gpt.GravitySheetRigidity

/-!
Each order match on the marked sheets extends to a smooth bijection
on the entire chart with smooth inverse. We verify its derivative,
the full bilinear metric, and the reachability relation.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {c d b : ℝ}

def ChartExtension (D E : ℝ → Mat n) (T : SheetMap n) (F : Point n ≃ Point n)
    (L : Point n →L[ℝ] Point n) : Prop :=
  (∀ (x : Station n) p, F (atLabel x p) = atLabel x (T x p)) ∧
  ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
  (∀ p, HasFDerivAt F L p) ∧
  (∀ p x y, pair (g E) (F p) (L x) (L y) = pair (g D) p x y) ∧
  ∀ p q, Reach (g D) p q ↔ Reach (g E) (F p) (F q)

def clockEquiv (n : ℕ) (hc : 0 < c) (d b : ℝ) : Point n ≃ Point n where
  toFun := clockEvent c d b
  invFun := clockEvent c⁻¹ (-(c⁻¹*d)) (-(c*b))
  left_inv := clockEvent_left hc d b
  right_inv := clockEvent_right hc d b

def swapEquiv (n : ℕ) : Point n ≃ Point n where
  toFun := swapNull n
  invFun := swapNull n
  left_inv := swapNull_involutive n
  right_inv := swapNull_involutive n

theorem StandardMap.extension (h : StandardMap T c d b) (hc : 0 < c)
    (hz : D = changeClock c d E) :
    ChartExtension D E T (clockEquiv n hc d b) (clockLinear n c) := by
  refine ⟨?_,clockEvent_smooth n c d b,clockEvent_smooth n c⁻¹ _ _,
    clockEvent_deriv c d b,clockEvent_pair hc hz b,clockEvent_reach hc hz b⟩
  rintro x ⟨s,v⟩
  rw [h]
  rfl

theorem SwappedMap.extension (h : SwappedMap T c d b) (hc : 0 < c) :
    ChartExtension 0 0 T ((swapEquiv n).trans (clockEquiv n hc d b))
      ((clockLinear n c).comp (swapNull n)) := by
  have hz : (0 : ℝ → Mat n) = changeClock c d 0 := by funext t; simp [changeClock]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro x ⟨s,v⟩
    rw [h]
    rfl
  · exact (clockEvent_smooth n c d b).comp (swapNull n).contDiff
  · exact (swapNull n).contDiff.comp (clockEvent_smooth n c⁻¹ (-(c⁻¹*d)) (-(c*b)))
  · intro p
    exact (clockEvent_deriv c d b (swapNull n p)).comp p (swapNull n).hasFDerivAt
  · intro p x y
    exact (clockEvent_pair hc hz b (swapNull n p) (swapNull n x) (swapNull n y)).trans
      (swapNull_pair p x y)
  · intro p q
    exact (swapNull_reach p q).trans (clockEvent_reach hc hz b _ _)

theorem sheet_extension_iff (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    SheetMatch D E T ↔ ∃ F L, ChartExtension D E T F L := by
  constructor
  · intro h
    obtain ⟨c,d,b,hc,⟨hz,hw⟩|⟨rfl,rfl,hw⟩⟩ := (sheet_rigidity i hd hs he ht).mp h
    · exact ⟨_,_,hw.extension hc hz⟩
    · exact ⟨_,_,hw.extension hc⟩
  · rintro ⟨F,L,h₁,_,_,_,_,hr⟩ x y p q
    rw [hr,h₁,h₁]

end Gravity.Plane
