import Gpt.GravityFlightGerms
import Gpt.GravityFlightExtension
import Gpt.GravityAuditFiberAll

/-!
Labelled sparse rigidity, including focusing profiles.

Each transverse label denotes the entire (u,v)-sheet. Events on a
common vertical fiber are grouped, but there is initially no time
synchronization between sheets. The phase bijection may depend on
the sheet, and the vertical bijection on each fiber.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {P : Station n → ℝ ≃ ℝ}
  {W : Station n → ℝ → ℝ ≃ ℝ} {c d : ℝ}

theorem FiberMatch.common_offset (h : FiberMatch (stations n) D E P W)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hc : 0 < c) (hz : D = changeClock c d E)
    (hp : ∀ x s, P x s = c*s+d) (hw : ∀ x s v, W x s v = c⁻¹*v+W x s 0) :
    ∀ x s, W x s 0 = W (origin n) 0 0 := by
  have hn (r : ℝ) : ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, s < t →
      ∀ x y, W x s 0 = W y t 0 := by
    obtain ⟨U,hu,hU⟩ := finite_flight_near he ht (c*r+d)
    have hφ : Continuous (fun t => c*t+d) := by fun_prop
    refine ⟨(fun t => c*t+d) ⁻¹' U,hφ.continuousAt hu,?_⟩
    intro s ha t hb hst x y
    exact h.shift hc hz hp hw x y s t ⟨_,hU _ ha _ hb
      (add_lt_add_left (mul_lt_mul_of_pos_left hst hc) d) x y⟩
  have hL : IsLocallyConstant (fun s => W (origin n) s 0) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro r
    obtain ⟨U,hu,hU⟩ := hn r
    have hr := mem_of_mem_nhds hu
    filter_upwards [hu] with s hs
    rcases lt_trichotomy s r with hsr|rfl|hrs
    · exact hU s hs r hr hsr _ _
    · rfl
    · exact (hU r hr s hs hrs _ _).symm
  intro x s
  obtain ⟨U,hu,hU⟩ := hn s
  have h₀ : ∀ᶠ t in 𝓝[>] s, t ∈ U := mem_nhdsWithin_of_mem_nhds hu
  have h₁ : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := (h₀.and h₁).exists
  exact (hU s (mem_of_mem_nhds hu) t ht hs x (origin n)).trans
    (hL.apply_eq_of_preconnectedSpace t 0)

theorem station_rigidity (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    FiberMatch (stations n) D E P W ↔
    ∃ c d b : ℝ, 0 < c ∧ D = changeClock c d E ∧
      (∀ x s, P x s = c*s+d) ∧ (∀ x s v, W x s v = c⁻¹*v+b) := by
  constructor
  · intro h
    obtain ⟨φ,Z,hP,hW,hR⟩ := h.ordered_all (stations_nonempty n) hd he
    have hL := near_edges hd hs he ht hR
    obtain ⟨A,hA,hZ⟩ := hL.affine i hd hs
    obtain ⟨hφ,hz⟩ := (hL.scale hA hZ).clock i (inv_pos.mpr hA) hd hs he ht
    have hp (x : Station n) (s : ℝ) : P x s = A⁻¹*s + φ 0 := (hP x s).trans (hφ s)
    have hw (x : Station n) (s v : ℝ) : W x s v = (A⁻¹)⁻¹*v + W x s 0 := by
      rw [hW,hW,inv_inv,hZ]
    refine ⟨A⁻¹,φ 0,W (origin n) 0 0,inv_pos.mpr hA,hz,hp,?_⟩
    intro x s v
    rw [hw,h.common_offset he ht (inv_pos.mpr hA) hz hp hw]
  · rintro ⟨c,d,b,hc,hz,hp,hw⟩ x y s t v w
    rw [hp,hp,hw,hw]
    exact clockEvent_reach hc hz b _ _

theorem FiberMatch.extension (h : FiberMatch (stations n) D E P W) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ c d b : ℝ, 0 < c ∧ D = changeClock c d E ∧
      (∀ (x : Station n) s v, clockEvent c d b (co s v x.val) = co (P x s) (W x s v) x.val) ∧
      Function.Bijective (clockEvent (n := n) c d b) ∧
      (∀ p : Point n, HasFDerivAt (clockEvent c d b) (clockLinear n c) p) ∧
      (∀ p x y, pair (g E) (clockEvent c d b p) (clockLinear n c x) (clockLinear n c y) =
        pair (g D) p x y) ∧
      ∀ p q, Reach (g D) p q ↔ Reach (g E) (clockEvent c d b p) (clockEvent c d b q) := by
  obtain ⟨c,d,b,hc,hz,hp,hw⟩ := (station_rigidity i hd hs he ht).mp h
  refine ⟨c,d,b,hc,hz,?_,clockEvent_bijective n hc d b,clockEvent_deriv c d b,
    clockEvent_pair hc hz b,clockEvent_reach hc hz b⟩
  intro x s v
  rw [hp,hw]
  rfl

end Gravity.Plane
