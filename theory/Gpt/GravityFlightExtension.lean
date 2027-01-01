import Gpt.GravityCausalAffine
import Gpt.GravityFlightRigidity
import Gpt.GravityAffineSpectrum

/-!
For disconjugate profiles the station relation fixes even the
zero offsets, up to a common translation in each null direction.
A matching of labelled fibers is the restriction of a global
Brinkmann isometry. Partial observations still permit one positive
clock scale, which acts by the same factor on the whole spectrum.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {P : Station n → ℝ ≃ ℝ}
  {W : Station n → ℝ → ℝ ≃ ℝ} {c d : ℝ}

theorem shift_threshold {k a b : ℝ} (hc : 0 < c)
    (h : ∀ z, k ≤ c⁻¹*z ↔ k ≤ c⁻¹*z+b-a) : a = b := by
  have hp := h (c*k)
  have hn := h (c*(k+a-b))
  rw [inv_mul_cancel_left₀ hc.ne'] at hp hn
  linarith [hp.mp le_rfl, hn.mpr (by linarith)]

theorem FiberMatch.shift (h : FiberMatch (stations n) D E P W)
    (hc : 0 < c) (hz : D = changeClock c d E)
    (hp : ∀ x s, P x s = c*s+d) (hw : ∀ x s v, W x s v = c⁻¹*v+W x s 0)
    (x y : Station n) (s t : ℝ)
    (hL : ∃ k : ℝ, ∀ v w : ℝ, Reach (g E) (co (c*s+d) v x) (co (c*t+d) w y) ↔
      k ≤ w-v) : W x s 0 = W y t 0 := by
  obtain ⟨k,hk⟩ := hL
  apply shift_threshold (k := k) hc
  intro z
  have h₀ := clockEvent_reach hc hz 0 (co s 0 x) (co t z y)
  change Reach _ _ _ ↔ Reach (g E) (co (c*s+d) (c⁻¹*0+0) x) (co (c*t+d) (c⁻¹*z+0) y) at h₀
  rw [hk,mul_zero,zero_add,add_zero,sub_zero] at h₀
  have hh := h x y s t 0 z
  rw [hp,hp,hw y,hk] at hh
  exact h₀.symm.trans hh

theorem fiberMatch_iff (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : ∀ a b, ¬ Conjugate E a b) :
    FiberMatch (stations n) D E P W ↔
    ∃ c d b : ℝ, 0 < c ∧ D = changeClock c d E ∧
      (∀ x s, P x s = c*s+d) ∧ (∀ x s v, W x s v = c⁻¹*v+b) := by
  constructor
  · intro h
    obtain ⟨c,d,hc,hz,hp,hw⟩ := h.parameters i hd hs ha he ht hf
    obtain ⟨C,hC⟩ := (whole_iff_disconjugate he ht).mpr hf
    have hu (x y : Station n) (s t : ℝ) (hst : s < t) : W x s 0 = W y t 0 :=
      h.shift hc hz hp hw x y s t ⟨_,flight_iff he hC hf
        (add_lt_add_left (mul_lt_mul_of_pos_left hst hc) d) x y⟩
    refine ⟨c,d,W (origin n) 0 0,hc,hz,hp,?_⟩
    intro x s v
    let t := max s 0 + 1
    have h₁ := hu x (origin n) s t (by unfold t; linarith [le_max_left s (0:ℝ)])
    have h₂ := hu (origin n) (origin n) 0 t (by unfold t; linarith [le_max_right s (0:ℝ)])
    rw [hw,h₁,h₂]
  · rintro ⟨c,d,b,hc,hz,hp,hw⟩ x y s t v w
    rw [hp,hp,hw,hw]
    exact clockEvent_reach hc hz b _ _

theorem FiberMatch.values (h : FiberMatch (stations n) D E P W) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : ∀ a b, ¬ Conjugate E a b) :
    ∃ c d b : ℝ, 0 < c ∧ D = changeClock c d E ∧
      (∀ x s, P x s = c*s+d) ∧ (∀ x s v, W x s v = c⁻¹*v+b) ∧
      (∀ x, canonical D x = (c : EReal) * canonical E x) ∧
      ∀ j, canonicalLevel hd hs j = (c : EReal) * canonicalLevel he ht j := by
  obtain ⟨c,d,b,hc,hz,hp,hw⟩ := (fiberMatch_iff i hd hs ha he ht hf).mp h
  refine ⟨c,d,b,hc,hz,hp,hw,?_⟩
  simpa only [abs_of_pos hc] using affine_values he ht hf hd hs hz

end Gravity.Plane
