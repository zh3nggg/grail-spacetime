import Gpt.GravitySheetSweep
import Gpt.GravityAuditStationLocal

/-!
A swept vertical line attains all its earliest arrivals on the
target sheet. Thus every short self-station jump can be relayed
through any intermediate phase, forcing the tidal operator to
annihilate that station at every phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {φ ψ : ℝ ≃o ℝ}
  {f : ℝ → ℝ} {a b s : ℝ} {x : FieldVec n}

theorem Sweep.threshold (h : Sweep E x f) (hab : a < b) (hf : FiniteFlight E a b) :
    flight (Reach (g E)) a b x x = f b - f a := by
  refine le_antisymm ((hf x x _ _).mp (h a b hab).1) ?_
  have hh := (h a b hab).2 (f a + flight (Reach (g E)) a b x x)
    ((hf x x _ _).mpr (by linarith))
  linarith

theorem Sweep.via (h : Sweep E x f) (h₁ : a < s) (h₂ : s < b)
    (hu : FiniteFlight E a s) (hv : FiniteFlight E s b) (hw : FiniteFlight E a b) :
    Via (Reach (g E)) x a s b := by
  intro v w h₀
  rw [hw,h.threshold (h₁.trans h₂) hw] at h₀
  refine ⟨v + f s - f a,?_,?_⟩
  · rw [hu,h.threshold h₁ hu]
    linarith
  · rw [hv,h.threshold h₂ hv]
    linarith

theorem Sweep.vanish (h : Sweep E x f) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (r : ℝ) : E r *ᵥ x = 0 := by
  obtain ⟨U,hu,hU⟩ := finite_flight_near he ht r
  obtain ⟨l,u,hr,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨m,v,hm,hv,hh⟩ := short_window he ht r
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hr.1 hm)
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr.2 hv)
  have hl := max_lt_iff.mp ha
  have ht' := lt_min_iff.mp hb'
  have hw : Icc a b ⊆ U := (Icc_subset_Ioo hl.1 ht'.1).trans hi
  have hab := ha'.trans hb
  have hu' := hw (left_mem_Icc.mpr hab.le)
  have hv' := hw (right_mem_Icc.mpr hab.le)
  have hr' : RelayWindow (Reach (g E)) x a b := by
    intro s hs
    have hs' := hw (Ioo_subset_Icc_self hs)
    exact h.via hs.1 hs.2 (hU a hu' s hs' hs.1) (hU s hs' b hv' hs.2) (hU a hu' b hv' hab)
  exact (hh a b hl.2 hab ht'.2 x).mp hr' r ⟨ha',hb⟩

theorem Interchanged.flat_target (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : E = 0 := by
  funext t
  ext i j
  obtain ⟨f,hf⟩ := h₀.sweep h he (marker j) 0
  have hh : E t *ᵥ (Pi.single j 1) = 0 := hf.vanish he ht t
  simpa [Matrix.mulVec_single] using congrFun hh i

theorem Interchanged.flat (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : D = 0 ∧ E = 0 :=
  ⟨h₀.symm.flat_target h.symm hd hs,h₀.flat_target h he ht⟩

end Gravity.Plane
