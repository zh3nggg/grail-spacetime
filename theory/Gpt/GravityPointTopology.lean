import Gpt.GravityPointTransport
import Gpt.GravityPointTrap

/-!
Topology from the sampled causal relation alone. No countability,
density, finiteness, closedness or regularity of the transverse
sampling set is required. The isomorphism may even compare different
ambient dimensions. The order tests are defined on an arbitrary type.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

def orderNeighborhood {X : Type*} (R : X → X → Prop) (x : X) (U : Set X) : Prop :=
  ∃ a b, RichBefore R a x ∧ RichAfter R x b ∧ orderBox R a b ⊆ U

theorem orderNeighborhood.preimage {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
    (F : X ≃ Y) (he : ∀ a b, R a b ↔ S (F a) (F b))
    (x : X) {U : Set Y} (h : orderNeighborhood S (F x) U) :
    orderNeighborhood R x (F ⁻¹' U) := by
  obtain ⟨a,b,ha,hb,hU⟩ := h
  have hh (u v : Y) : S u v ↔ R (F.symm u) (F.symm v) := by
    simpa using (he (F.symm u) (F.symm v)).symm
  have h₁ := ha.map hh
  have h₂ := hb.map hh
  rw [F.symm_apply_apply] at h₁ h₂
  have hm {p q : X} (hp : ThreeLinks R p q) : ThreeLinks S (F p) (F q) := by
    obtain ⟨r,s,hu,hv,hw⟩ := hp
    exact ⟨F r,F s,(he _ _).mp hu,(he _ _).mp hv,(he _ _).mp hw⟩
  refine ⟨F.symm a,F.symm b,h₁,h₂,?_⟩
  rintro y ⟨hy,hz⟩
  exact hU (show F y ∈ orderBox S a b from ⟨by simpa using hm hy,by simpa using hm hz⟩)

variable {n m : ℕ} {S : Set (FieldVec n)} {T : Set (FieldVec m)}
  {D : ℝ → Mat n} {E : ℝ → Mat m}

theorem order_nhds_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (x : Record S) (U : Set (Record S)) :
    U ∈ 𝓝 x ↔ orderNeighborhood (observedOrder D) x U := by
  constructor
  · intro hu
    rw [(event_embedding S).toIsInducing.nhds_eq_comap x] at hu
    obtain ⟨V,hv,hsub⟩ := hu
    obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hv
    obtain ⟨a,b,ha,hb,hc⟩ := has_small_box hd hs x ho hx
    exact ⟨a,b,ha,hb,hc.trans ((preimage_mono hw).trans hsub)⟩
  · rintro ⟨a,b,ha,hb,hU⟩
    obtain ⟨s,t,δ,hδ,ha₀,ha₁,ha₂,ha₃⟩ := ha.allowance hd hs
    obtain ⟨v,w,ε,hε,hb₀,hb₁,hb₂,hb₃⟩ := hb.allowance hd hs
    have hc : ∀ᶠ z in 𝓝 x, z ∈ U := by
      filter_upwards [ha₂.robust_right hd ha₃ hδ,hb₀.robust_left hd hb₃ hε] with z h₁ h₂
      exact hU ⟨⟨s,_,ha₀,ha₁,h₁⟩,⟨_,w,h₂,hb₁,hb₂⟩⟩
    exact hc

def OrderMatch (D : ℝ → Mat n) (E : ℝ → Mat m) (F : Record S ≃ Record T) : Prop :=
  ∀ x y, observedOrder D x y ↔ observedOrder E (F x) (F y)

variable {F : Record S ≃ Record T}

theorem OrderMatch.symm (h : OrderMatch D E F) : OrderMatch E D F.symm := by
  intro x y
  simpa using (h (F.symm x) (F.symm y)).symm

theorem OrderMatch.continuous (h : OrderMatch D E F)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x U hu
  exact (order_nhds_iff hd hs x _).mpr
    (orderNeighborhood.preimage F h x ((order_nhds_iff he ht (F x) _).mp hu))

def OrderMatch.homeomorph (h : OrderMatch D E F)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : Record S ≃ₜ Record T where
  toEquiv := F
  continuous_toFun := h.continuous hd hs he ht
  continuous_invFun := h.symm.continuous he ht hd hs

end Gravity.Plane
