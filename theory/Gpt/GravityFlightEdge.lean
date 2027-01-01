import Gpt.GravityFlightTransport
import Mathlib.Topology.LocallyConstant.Basic

/-!
Only pairs of nearby phases are needed. The shifts obtained by a
four-leg loop give one affine scale on a reference fiber. Passing it
to adjacent fibers uses the boundary transport law, with no measurable
or continuous dependence of the vertical coordinates on phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {s t A : ℝ} {W : Station n → ℝ → ℝ ≃o ℝ}

def Edge (F H : Times n) (φ : ℝ ≃o ℝ) (W : Station n → ℝ → ℝ ≃o ℝ)
    (s t : ℝ) : Prop :=
  ∀ (x y : Station n) v, W y t (v + F s t x y) = W x s v + H (φ s) (φ t) x y

theorem Edge.loop (h : Edge F H φ W s t) (i j : Fin n) (v : ℝ) :
    W (origin n) s (v + coupler F s t i j) =
      W (origin n) s v + coupler H (φ s) (φ t) i j := by
  let L := v + F s t 0 0 - F s t (basis i) 0
  have h₀ := h (origin n) (origin n) v
  have h₁ := h (marker i) (origin n) L
  have h₂ := h (marker i) (marker j) L
  have h₃ := h (origin n) (marker j) (v + coupler F s t i j)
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

theorem Edge.period (h : Edge F H φ W s t) (i j : Fin n) :
    Shift (W (origin n) s) (coupler F s t i j) := by
  intro x
  have he := h.loop i j 0
  rw [zero_add] at he
  rw [h.loop,he]
  ring


def LinearUnit (A : ℝ) (U : ℝ ≃o ℝ) : Prop := ∀ v, U v = A*v + U 0

theorem Edge.unit_iff (h : Edge F H φ W s t) (x y : Station n) (A : ℝ) :
    LinearUnit A (W x s) ↔ LinearUnit A (W y t) := by
  constructor
  · intro hx v
    have hu (z : ℝ) : W y t z = A*(z - F s t x y) + W x s 0 + H (φ s) (φ t) x y := by
      have hh := h x y (z - F s t x y)
      rwa [sub_add_cancel,hx] at hh
    rw [hu,hu 0]
    ring
  · intro hy v
    have hh := h x y v
    have hz := h x y 0
    rw [hy] at hh hz
    linarith

theorem Edge.scale (h : Edge F H φ W s t) (hA : 0 < A)
    (hw : LinearUnit A (W (origin n) s)) :
    coupler F s t = A⁻¹ • coupler H (φ s) (φ t) := by
  ext i j
  have he := h.loop i j 0
  rw [zero_add,hw] at he
  rw [Matrix.smul_apply,smul_eq_mul,← mul_right_inj' hA.ne',mul_inv_cancel_left₀ hA.ne']
  linarith

def NearEdges (F H : Times n) (φ : ℝ ≃o ℝ) (W : Station n → ℝ → ℝ ≃o ℝ) : Prop :=
  ∀ r : ℝ, ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, s < t → Edge F H φ W s t

theorem NearEdges.propagate (h : NearEdges F H φ W)
    (h₀ : LinearUnit A (W (origin n) 0)) :
    ∀ x s, LinearUnit A (W x s) := by
  let L (s : ℝ) := LinearUnit A (W (origin n) s)
  have hc : IsLocallyConstant L := by
    refine (IsLocallyConstant.iff_eventually_eq L).mpr ?_
    intro r
    obtain ⟨U,hu,he⟩ := h r
    have hr := mem_of_mem_nhds hu
    filter_upwards [hu] with s hs
    rcases lt_trichotomy s r with hsr|rfl|hrs
    · exact propext ((he s hs r hr hsr).unit_iff _ _ _)
    · rfl
    · exact propext ((he r hr s hs hrs).unit_iff _ _ _).symm
  intro x s
  obtain ⟨U,hu,he⟩ := h s
  have hp : ∀ᶠ t in 𝓝[>] s, t ∈ U := mem_nhdsWithin_of_mem_nhds hu
  have hq : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := (hp.and hq).exists
  have hh : L t := (hc.apply_eq_of_preconnectedSpace t 0).mpr h₀
  exact ((he s (mem_of_mem_nhds hu) t ht hs).unit_iff x (origin n) A).mpr hh

end Gravity.Plane
