import Gpt.GravityUniformUpper
import Gpt.GravityUniformLower
import Gpt.GravityEnergyRank

/-!
All ordered eigenvalues converge in the extended reals after
independent closed exceptional endpoint sets are allowed. The
limits are canonical, including partially infinite energy.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B B' : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

def spectralCut (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) (p : ℝ × ℝ) : EReal :=
  ((mCut_hermitian hD hs p.1 p.2).eigenvalues₀ j : EReal)

theorem WholeBeam.level_upper (h : WholeBeam B D) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (j : Fin (Fintype.card (Fin n)))
    {p : EReal} (hp : energyLevel h j < p) :
    ∀ᶠ z : ℝ × ℝ in affineEnd ×ˢ affineEnd, spectralCut hD hs j z < p := by
  obtain ⟨b,hb,hp'⟩ := EReal.exists_between_coe_real hp
  obtain ⟨a,ha⟩ := iInf_lt_iff.mp hb
  let c := (h.energy_hermitian a).neg.eigenvalues₀ j
  have he : c < b := EReal.coe_lt_coe_iff.mp ha
  have hd : 0 < (b-c)/4 := by linarith
  filter_upwards [h.uniform_upper hD a.property hd] with z hz
  refine lt_trans ?_ hp'
  rw [spectralCut,EReal.coe_lt_coe_iff]
  by_contra! hh
  obtain ⟨S,hdim,hS⟩ := (kHigh_iff_eigenvalue (mCut_hermitian hD hs z.1 z.2) j).mpr hh
  have ho : KHigh (j.val+1) ((b+c)/2) (-mEnergy B a) := by
    refine ⟨S,hdim,fun x hx => ?_⟩
    linarith [hz x,hS x hx]
  have hw : (b+c)/2 ≤ c := (kHigh_iff_eigenvalue (h.energy_hermitian a).neg j).mp ho
  linarith

theorem WholeBeam.level_lower (h : WholeBeam B D) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (j : Fin (Fintype.card (Fin n)))
    {p : EReal} (hp : p < energyLevel h j) :
    ∀ᶠ z : ℝ × ℝ in affineEnd ×ˢ affineEnd, p < spectralCut hD hs j z := by
  obtain ⟨b,hb,hp'⟩ := EReal.exists_between_coe_real hp
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hp'
  have he : b < c := EReal.coe_lt_coe_iff.mp hc
  obtain ⟨S,hdim,hS⟩ := (energyLevel_iff h j).mp hc'.le
  have hd : 0 < (c-b)/2 := by linarith
  filter_upwards [h.uniform_lower hD hd hS] with z hz
  apply hb.trans_le
  rw [spectralCut,EReal.coe_le_coe_iff]
  apply (kHigh_iff_eigenvalue (mCut_hermitian hD hs z.1 z.2) j).mp
  refine ⟨S,hdim,?_⟩
  intro x hx
  linarith [hz x hx]

theorem WholeBeam.level_limit (h : WholeBeam B D) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (j : Fin (Fintype.card (Fin n))) :
    Tendsto (spectralCut hD hs j) (affineEnd ×ˢ affineEnd) (𝓝 (energyLevel h j)) :=
  tendsto_order.mpr ⟨fun _ hp => h.level_lower hD hs j hp,fun _ hp => h.level_upper hD hs j hp⟩

theorem WholeBeam.level_unique (h : WholeBeam B D) (h' : WholeBeam B' D) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (j : Fin (Fintype.card (Fin n))) :
    energyLevel h j = energyLevel h' j :=
  tendsto_nhds_unique (h.level_limit hD hs j) (h'.level_limit hD hs j)

theorem ordered_sampling (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (h : WholeBeam B D) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) :
    NeBot (cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd)) ∧
    Tendsto (spectralCut hD hs j) (cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd))
      (𝓝 (energyLevel h j)) :=
  ⟨(cut_affineEnd_neBot_iff Γ).mpr hΓ,(h.level_limit hD hs j).mono_left inf_le_right⟩

theorem ordered_partition (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    ∃ S : Plane n, common D ≤ S ∧ (∀ x, x ∈ S ↔ ⊥ < canonical D x) ∧
    ∃ levels : Fin (Fintype.card (Fin n)) → EReal,
      (∀ B, ∀ h : WholeBeam B D, S = energyPlane h ∧ levels = energyLevel h) ∧
      ∀ j, Tendsto (spectralCut hD hs j) (affineEnd ×ˢ affineEnd) (𝓝 (levels j)) ∧
        levels j ≤ 0 ∧
        (levels j = 0 ↔ j.val + 1 ≤ finrank ℝ (common D)) ∧
        (⊥ < levels j ↔ j.val + 1 ≤ finrank ℝ S) := by
  obtain ⟨B,h⟩ := (whole_iff_disconjugate hD hs).mpr ha
  exact ⟨energyPlane h,common_le_energyPlane h hD,mem_energyPlane h hD,
    energyLevel h,fun _ h' => ⟨energyPlane_unique h h' hD, funext (h.level_unique h' hD hs)⟩,
    fun j => ⟨h.level_limit hD hs j,energyLevel_nonpos h j,energyLevel_zero h hD j,
      energyLevel_finite h hD j⟩⟩

end Gravity.Parallel
