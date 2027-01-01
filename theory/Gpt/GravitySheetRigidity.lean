import Gpt.GravitySheetStraight
import Gpt.GravitySheetFlat
import Gpt.GravitySheetFlip

/-!
Sharp classification for the entire labelled sheets 0, e₁, …, eₙ
of a continuous symmetric Brinkmann wave. The input is just a
bijection of the event set at each transverse label and preservation
of the binary causal relation on their union. Vertical fibers,
coordinates, topology and regularity of maps are not inputs.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n}

def SwappedMap (T : SheetMap n) (c d b : ℝ) : Prop :=
  ∀ (x : Station n) s v, T x (s,v) = (c*v+d,c⁻¹*s+b)

theorem SwappedMap.iff_standard {c d b : ℝ} :
    SwappedMap T c d b ↔ StandardMap (switchInputs T) c d b :=
  ⟨fun h x s v => h x v s,fun h x s v => h x v s⟩

theorem sheet_rigidity (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    SheetMatch D E T ↔
    ∃ c d b : ℝ, 0 < c ∧
      ((D = changeClock c d E ∧ StandardMap T c d b) ∨
       (D = 0 ∧ E = 0 ∧ SwappedMap T c d b)) := by
  constructor
  · intro h
    obtain ⟨φ,ψ,hφ|hφ⟩ := h.origin_law hd hs he ht
    · obtain ⟨c,d,b,hc,hz,hw⟩ := hφ.standard h i hd hs he ht
      exact ⟨c,d,b,hc,Or.inl ⟨hz,hw⟩⟩
    · obtain ⟨rfl,rfl⟩ := hφ.flat h hd hs he ht
      obtain ⟨c,d,b,hc,_,hw⟩ := hφ.switch.standard (switchInputs_iff.mpr h) i hd hs he ht
      exact ⟨c,d,b,hc,Or.inr ⟨rfl,rfl,SwappedMap.iff_standard.mpr hw⟩⟩
  · rintro ⟨c,d,b,hc,⟨hz,hw⟩|⟨rfl,rfl,hw⟩⟩
    · exact hw.match_sheet hc hz
    · exact switchInputs_iff.mp ((SwappedMap.iff_standard.mp hw).match_sheet hc
        (by funext t; simp [changeClock]))

theorem SheetMatch.profile (h : SheetMatch D E T) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ c d : ℝ, 0 < c ∧ D = changeClock c d E := by
  obtain ⟨c,d,b,hc,⟨hz,_⟩|⟨rfl,rfl,_⟩⟩ := (sheet_rigidity i hd hs he ht).mp h
  · exact ⟨c,d,hc,hz⟩
  · exact ⟨c,d,hc,by funext t; simp [changeClock]⟩

theorem SheetMatch.values (h : SheetMatch D E T) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hf : ∀ a b, ¬ Conjugate E a b) :
    ∃ c d : ℝ, 0 < c ∧ D = changeClock c d E ∧
      (∀ x, canonical D x = (c : EReal) * canonical E x) ∧
      ∀ j, canonicalLevel hd hs j = (c : EReal) * canonicalLevel he ht j := by
  obtain ⟨c,d,hc,hz⟩ := h.profile i hd hs he ht
  exact ⟨c,d,hc,hz,by simpa only [abs_of_pos hc] using affine_values he ht hf hd hs hz⟩

end Gravity.Plane
