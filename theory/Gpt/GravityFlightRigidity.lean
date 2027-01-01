import Gpt.GravityFlightNetworkDecoder
import Gpt.GravityFlightTransport

/-!
Arbitrary stationwise bijections of phase labels and independent
bijections of the vertical coordinates must obey a single clock law.
No continuity, synchronization or scale is postulated for them.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {P : Station n → ℝ ≃ ℝ}
  {W : Station n → ℝ → ℝ ≃ ℝ}

theorem Rescaled.refl (F : Times n) : Rescaled F F (OrderIso.refl ℝ) 1 :=
  fun a b _ => by simp

theorem network_calibrated (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (i : Fin n) :
    clockRead (flight (Reach (g D))) i = id ∧
    networkCut (flight (Reach (g D))) i = mCut D ∧
    networkTide (flight (Reach (g D))) i = D := by
  have hr := Rescaled.refl (flight (Reach (g D)))
  have ht : changeClock 1 ((OrderIso.refl ℝ) 0) D = D := by funext t; simp [changeClock]
  refine ⟨?_,?_,?_⟩
  · funext t
    simpa using hr.clock_eq one_pos hd hs ha i t
  · funext u v
    exact (hr.cut_eq one_pos hd hs ha i u v).trans (by rw [ht])
  · exact (hr.tide_eq one_pos hd hs ha i).trans ht

theorem FiberMatch.parameters (h : FiberMatch (stations n) D E P W) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : ∀ a b, ¬ Conjugate E a b) :
    ∃ c d : ℝ, 0 < c ∧ D = changeClock c d E ∧
      (∀ x s, P x s = c*s+d) ∧ (∀ x s v, W x s v = c⁻¹*v+W x s 0) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  obtain ⟨C,hc⟩ := (whole_iff_disconjugate he ht).mpr hf
  obtain ⟨φ,Z,hP,hW,hR⟩ := h.ordered (stations_nonempty n) hd hb ha he hc hf
  have hL := transports_of_order hd hb ha he hc hf hR
  obtain ⟨A,hA,hZ⟩ := hL.affine i hd hs hb ha
  have hr := hL.rescaled hA hZ
  obtain ⟨hclock,_,htide⟩ := network_calibrated hd hs ha i
  refine ⟨A⁻¹,φ 0,inv_pos.mpr hA,htide.symm.trans (hr.tide_eq (inv_pos.mpr hA) he ht hf i),?_,?_⟩
  · intro x s
    have hu := hr.clock_eq (inv_pos.mpr hA) he ht hf i s
    rw [hclock,id_eq,inv_inv] at hu
    have hz := congrArg (A⁻¹ * ·) hu
    rw [inv_mul_cancel_left₀ hA.ne'] at hz
    rw [hP]
    exact sub_eq_iff_eq_add.mp hz.symm
  · intro x s v
    rw [hW,hW,inv_inv,hZ]

end Gravity.Plane
