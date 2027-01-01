import Gpt.GravityEnergyPlane
import Gpt.GravityAuditPlaneLimit

/-!
The infimum of each ordered eigenvalue of the negative core energy
is characterized by one fixed high plane. Its finite and zero ranks
are exactly the dimensions of the energy domain and common kernel.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {c : ℝ}

def energyLevel (h : WholeBeam B D) (j : Fin (Fintype.card (Fin n))) : EReal :=
  ⨅ a : Ici (0:ℝ), ((h.energy_hermitian a).neg.eigenvalues₀ j : EReal)

theorem energyLevel_iff (h : WholeBeam B D) (j : Fin (Fintype.card (Fin n))) :
    (c : EReal) ≤ energyLevel h j ↔
      ∃ S : Plane n, j.val+1 ≤ finrank ℝ S ∧
        ∀ a ≥ 0, ∀ x ∈ S, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-mEnergy B a) *ᵥ x) := by
  constructor
  · intro hc
    apply common_high_plane (M := fun a => -mEnergy B a)
      (fun a _ => (h.energy_hermitian a).neg.isSymm) h.energy_antitone
    intro a ha
    apply (kHigh_iff_eigenvalue (h.energy_hermitian a).neg j).mpr
    exact EReal.coe_le_coe_iff.mp (hc.trans (iInf_le
      (fun a : Ici (0:ℝ) => ((h.energy_hermitian a).neg.eigenvalues₀ j : EReal)) ⟨a,ha⟩))
  · rintro ⟨S,hS,he⟩
    refine le_iInf fun a => EReal.coe_le_coe ?_
    exact (kHigh_iff_eigenvalue (h.energy_hermitian a).neg j).mp ⟨S,hS,he a a.property⟩

theorem energyLevel_nonpos (h : WholeBeam B D) (j : Fin (Fintype.card (Fin n))) :
    energyLevel h j ≤ 0 := by
  by_contra! hh
  obtain ⟨c,hc,he⟩ := EReal.exists_between_coe_real hh
  obtain ⟨S,hS,hs⟩ := (energyLevel_iff h j).mp he.le
  have hn : S ≠ ⊥ := fun h' => by rw [Submodule.finrank_eq_zero.mpr h'] at hS; omega
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hw := hs 0 le_rfl x hx
  rw [Matrix.neg_mulVec, dotProduct_neg] at hw
  exact (mul_pos (EReal.coe_pos.mp hc) (self_pos hn)).not_ge
    (hw.trans (neg_nonpos.mpr (h.energy_nonneg le_rfl x)))

theorem canonical_bound_iff (h : WholeBeam B D) (hD : Continuous D) (x : Vec n) :
    (c : EReal) ≤ canonical D x ↔
      ∀ a ≥ 0, c ≤ x ⬝ᵥ ((-mEnergy B a) *ᵥ x) := by
  rw [h.canonical_eq hD x]
  constructor
  · intro hc a ha
    rw [Matrix.neg_mulVec, dotProduct_neg, ← (h.beam a).directional_integral ha le_rfl]
    exact EReal.coe_le_coe_iff.mp (hc.trans (deficit_le _ ha))
  · intro hh
    refine le_iInf fun a => EReal.coe_le_coe ?_
    have he := hh a a.property
    rw [Matrix.neg_mulVec, dotProduct_neg,
      ← (h.beam a).directional_integral a.property le_rfl] at he
    exact he

theorem energyLevel_minmax (h : WholeBeam B D) (hD : Continuous D)
    (j : Fin (Fintype.card (Fin n))) :
    (c : EReal) ≤ energyLevel h j ↔
      ∃ S : Plane n, j.val+1 ≤ finrank ℝ S ∧
        ∀ x ∈ S, ((c * (x ⬝ᵥ x) : ℝ) : EReal) ≤ canonical D x := by
  rw [energyLevel_iff]
  constructor
  · rintro ⟨S,hd,hs⟩
    exact ⟨S,hd,fun x hx => (canonical_bound_iff h hD x).mpr fun a ha => hs a ha x hx⟩
  · rintro ⟨S,hd,hs⟩
    exact ⟨S,hd,fun a ha x hx => (canonical_bound_iff h hD x).mp (hs x hx) a ha⟩

theorem energyLevel_finite (h : WholeBeam B D) (hD : Continuous D)
    (j : Fin (Fintype.card (Fin n))) :
    ⊥ < energyLevel h j ↔ j.val + 1 ≤ finrank ℝ (energyPlane h) := by
  constructor
  · intro he
    obtain ⟨c,_,hc⟩ := EReal.exists_between_coe_real he
    obtain ⟨S,hd,hs⟩ := (energyLevel_minmax h hD j).mp hc.le
    have hl : S ≤ energyPlane h := fun x hx =>
      (mem_energyPlane h hD x).mpr ((EReal.bot_lt_coe _).trans_le (hs x hx))
    exact hd.trans (Submodule.finrank_mono hl)
  · intro he
    obtain ⟨C,hC⟩ := plane_uniform h
    exact (EReal.bot_lt_coe (-C)).trans_le
      ((energyLevel_iff h j).mpr ⟨energyPlane h,he,hC⟩)

theorem energyLevel_zero (h : WholeBeam B D) (hD : Continuous D)
    (j : Fin (Fintype.card (Fin n))) :
    energyLevel h j = 0 ↔ j.val + 1 ≤ finrank ℝ (common D) := by
  constructor
  · intro he
    have hl : ((0:ℝ) : EReal) ≤ energyLevel h j := by simp [he]
    obtain ⟨S,hd,hs⟩ := (energyLevel_minmax h hD j).mp hl
    have hS : S ≤ common D := by
      intro x hx
      rw [← h.canonical_kernel hD x]
      refine le_antisymm ?_ (by simpa using hs x hx)
      rw [h.canonical_eq hD x]
      exact deficit_nonpos _
    exact hd.trans (Submodule.finrank_mono hS)
  · intro he
    refine le_antisymm (energyLevel_nonpos h j) ?_
    rw [← EReal.coe_zero,energyLevel_minmax h hD j]
    refine ⟨common D,he,?_⟩
    intro x hx
    rw [(h.canonical_kernel hD x).mpr hx,zero_mul,EReal.coe_zero]

end Gravity.Parallel
