import Gpt.GravityFlightPeriods
import Gpt.GravityAuditFiber
import Gpt.GravityFlightScale

/-!
For fiber-preserving order isomorphisms the numerical choices of
vertical coordinates can initially be arbitrary. Transport along a
four-leg loop forces one shared affine unit on every fiber.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Station (n : ℕ) := ↥(stations n)
def origin (n : ℕ) : Station n := ⟨0,zero_station n⟩
def marker {n : ℕ} (i : Fin n) : Station n := ⟨basis i,basis_station i⟩

variable {n : ℕ} {D E B C : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {s t A : ℝ} {W : Station n → ℝ → ℝ ≃o ℝ}

def Transports (F H : Times n) (φ : ℝ ≃o ℝ) (W : Station n → ℝ → ℝ ≃o ℝ) : Prop :=
  ∀ (x y : Station n) (s t : ℝ), s < t → ∀ v, W y t (v + F s t x y) =
    W x s v + H (φ s) (φ t) x y

theorem maps_threshold (U V : ℝ ≃o ℝ) {a b : ℝ}
    (h : ∀ v w, a ≤ w - v ↔ b ≤ V w - U v) (v : ℝ) :
    V (v+a) = U v + b := by
  apply le_antisymm
  · obtain ⟨w,hw⟩ := V.surjective (U v + b)
    have he := (h v w).mpr (by linarith)
    exact (V.monotone (show v+a ≤ w by linarith)).trans hw.le
  · linarith [(h v (v+a)).mp (by linarith)]

theorem transports_of_order (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (he : Continuous E) (hc : WholeBeam C E)
    (hf : ∀ a b, ¬ Conjugate E a b)
    (h : ∀ (x y : Station n) (s t v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
      Reach (g E) (co (φ s) (W x s v) x) (co (φ t) (W y t w) y)) :
    Transports (flight (Reach (g D))) (flight (Reach (g E))) φ W := by
  intro x y s t hst
  apply maps_threshold
  intro v w
  rw [← flight_iff hd hb ha hst,← flight_iff he hc hf (φ.strictMono hst)]
  exact h x y s t v w

theorem Transports.loop (h : Transports F H φ W) (hst : s < t) (i j : Fin n) (v : ℝ) :
    W (origin n) s (v + coupler F s t i j) =
      W (origin n) s v + coupler H (φ s) (φ t) i j := by
  let L := v + F s t 0 0 - F s t (basis i) 0
  have h₀ := h (origin n) (origin n) s t hst v
  have h₁ := h (marker i) (origin n) s t hst L
  have h₂ := h (marker i) (marker j) s t hst L
  have h₃ := h (origin n) (marker j) s t hst (v + coupler F s t i j)
  change W (origin n) t (v + F s t 0 0) = W (origin n) s v + H (φ s) (φ t) 0 0 at h₀
  change W (origin n) t (L + F s t (basis i) 0) =
    W (marker i) s L + H (φ s) (φ t) (basis i) 0 at h₁
  rw [show L + F s t (basis i) 0 = v + F s t 0 0 by unfold L; ring,h₀] at h₁
  have hh : v + coupler F s t i j + F s t (origin n) (marker j) =
      L + F s t (marker i) (marker j) := by
    simp only [coupler,Matrix.of_apply,crossDelay,L,origin,marker]
    ring
  rw [hh,h₂] at h₃
  simp only [coupler,Matrix.of_apply,crossDelay,origin,marker] at h₁ h₃ ⊢
  linarith

theorem Transports.period (h : Transports F H φ W) (hst : s < t) (i j : Fin n) :
    Shift (W (origin n) s) (coupler F s t i j) := by
  intro x
  have he := h.loop hst i j 0
  rw [zero_add] at he
  rw [h.loop hst,he]
  ring

theorem Transports.propagate (h : Transports F H φ W)
    (hW : ∀ v, W (origin n) 0 v = A*v + W (origin n) 0 0)
    (x : Station n) (s v : ℝ) : W x s v = A*v + W x s 0 := by
  let t := max s 0 + 1
  have ht : s < t := by unfold t; linarith [le_max_left s (0:ℝ)]
  have hp : 0 < t := by unfold t; linarith [le_max_right s (0:ℝ)]
  have he (r : ℝ) : W (origin n) t r = A * (r - F 0 t (origin n) (origin n)) +
      W (origin n) 0 0 + H (φ 0) (φ t) (origin n) (origin n) := by
    have hh := h (origin n) (origin n) 0 t hp (r - F 0 t (origin n) (origin n))
    rwa [sub_add_cancel,hW] at hh
  have hh := h x (origin n) s t ht v
  have hz := h x (origin n) s t ht 0
  rw [he] at hh hz
  linarith

theorem Transports.affine (h : Transports (flight (Reach (g D))) H φ W) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    ∃ A : ℝ, 0 < A ∧ ∀ x s v, W x s v = A*v + W x s 0 := by
  let f (t : ℝ) := coupler (flight (Reach (g D))) 0 t⁻¹ i i
  have hp : ∀ᶠ t in atTop, Shift (W (origin n) 0) (f t) :=
    (eventually_gt_atTop 0).mono fun _ ht => h.period (inv_pos.mpr ht) i i
  obtain ⟨A,hA,hW⟩ := affine_of_shifts hp (cross_asymptotic hd hs hb ha i)
  exact ⟨A,hA,h.propagate hW⟩

theorem Transports.rescaled (h : Transports F H φ W) (hA : 0 < A)
    (hw : ∀ x s v, W x s v = A*v + W x s 0) :
    Rescaled F H φ A⁻¹ := by
  intro a b hab
  ext i j
  have he := h.loop hab i j 0
  rw [zero_add,hw] at he
  rw [Matrix.smul_apply,smul_eq_mul,← mul_right_inj' hA.ne',mul_inv_cancel_left₀ hA.ne']
  linarith

end Gravity.Plane
