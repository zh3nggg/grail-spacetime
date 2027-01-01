import Gpt.GravityPlaneTransfer

/-!
The model class is defined by a metric, unrestricted geodesic
extension, absence of conjugate pairs on all affine geodesics,
and the actual curvature of one complete null trajectory.
No regularity, optical representation, limiting condition or
sampling premise on the observed matrix is part of this definition.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {L : Filter (ℝ × ℝ)}

def Observed (D : ℝ → Mat n) : Prop :=
  ∃ (G inv : MetricField n) (P V : ℝ → Point n), Brinkmann G inv ∧
    Complete G inv ∧ AllDisconjugate G inv ∧ nullRay G inv P V ∧ rayTidal G inv P V = D

theorem observed_iff (D : ℝ → Mat n) :
    Observed D ↔ ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ ∀ a b, ¬ Conjugate D a b :=
  full_range_iff D

theorem Observed.smooth (h : Observed D) : ContDiff ℝ ∞ D := ((observed_iff D).mp h).1
theorem Observed.symm (h : Observed D) : ∀ t, (D t).IsSymm := ((observed_iff D).mp h).2.1
theorem Observed.no_pair (h : Observed D) : ∀ a b, ¬ Conjugate D a b :=
  ((observed_iff D).mp h).2.2

def Observed.level (h : Observed D) := canonicalLevel h.smooth.continuous h.symm
def Observed.read (h : Observed D) := spectralCut h.smooth.continuous h.symm

theorem Observed.data (h : Observed D) :
    ∃ (F : Parallel.Plane n) (A : Mat n),
      common D ≤ F ∧ Profile (canonical D) F A ∧
      (∀ x, Tendsto (projectedCut D x) (affineEnd ×ˢ affineEnd) (𝓝 (canonical D x))) ∧
      (∀ x, canonical D x = 0 ↔ x ∈ common D) ∧
      ∀ j, Tendsto (h.read j) (affineEnd ×ˢ affineEnd) (𝓝 (h.level j)) ∧
        h.level j ≤ 0 ∧
        (h.level j = 0 ↔ j.val + 1 ≤ finrank ℝ (common D)) ∧
        (⊥ < h.level j ↔ j.val + 1 ≤ finrank ℝ F) ∧
        ∀ c : ℝ, (c : EReal) ≤ h.level j ↔
          ∃ S : Parallel.Plane n, j.val+1 ≤ finrank ℝ S ∧
            ∀ x ∈ S, ((c * (x ⬝ᵥ x) : ℝ) : EReal) ≤ canonical D x := by
  have hc : Continuous D := h.smooth.continuous
  obtain ⟨⟨B,hb⟩,hx,he,_⟩ := disconjugate_limit hc h.symm h.no_pair
  obtain ⟨A,ha⟩ := hb.represent hc h.symm
  refine ⟨energyPlane hb,A,common_le_energyPlane hb hc,ha,hx,fun x => (he x).2,fun j => ?_⟩
  have hl : h.level j = energyLevel hb j := (hb.level_limit hc h.symm j).liminf_eq
  rw [hl]
  exact ⟨hb.level_limit hc h.symm j,energyLevel_nonpos hb j,energyLevel_zero hb hc j,
    energyLevel_finite hb hc j,fun _ => energyLevel_minmax hb hc j⟩

theorem observed_profiles (q : Vec n → EReal) :
    (∃ D : ℝ → Mat n, Observed D ∧
      ∀ x, Tendsto (projectedCut D x) (affineEnd ×ˢ affineEnd) (𝓝 (q x))) ↔
      ∃ F A, Profile q F A := by
  rw [← (profile_characterization q).2]
  constructor
  · rintro ⟨D,h,he⟩
    exact ⟨D,h.smooth,h.symm,h.no_pair,funext fun x => (he x).liminf_eq⟩
  · rintro ⟨D,hd,hs,ha,rfl⟩
    exact ⟨D,(observed_iff D).mpr ⟨hd,hs,ha⟩,(disconjugate_limit hd.continuous hs ha).2.1⟩

theorem observed_flags (K F : Parallel.Plane n) (hk : K ≤ F) :
    ∃ D : ℝ → Mat n, Observed D ∧ common D = K ∧
      ∀ x, x ∈ F ↔ ⊥ < canonical D x := by
  obtain ⟨D,hd,hs,ha,hk',hf⟩ := flag_realization K F hk
  exact ⟨D,(observed_iff D).mpr ⟨hd,hs,ha⟩,hk',hf⟩

theorem observed_filter (j : Fin (Fintype.card (Fin n))) :
    (∀ D : ℝ → Mat n, ∀ h : Observed D, Tendsto (h.read j) L (𝓝 (h.level j))) ↔
      L ≤ affineEnd ×ˢ affineEnd := by
  rw [← spectral_filter_iff j]
  exact ⟨fun h D hd hs ha => h D ((observed_iff D).mpr ⟨hd,hs,ha⟩),
    fun h D hd => h D hd.smooth hd.symm hd.no_pair⟩

theorem observed_raw (j : Fin (Fintype.card (Fin n))) :
    (∀ D : ℝ → Mat n, ∀ h : Observed D, liminf (h.read j) (cutFilter Γ) ≤ h.level j) ↔
      ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  rw [← ordered_raw_iff j]
  exact ⟨fun h D hd hs ha => h D ((observed_iff D).mpr ⟨hd,hs,ha⟩),
    fun h D hd => h D hd.smooth hd.symm hd.no_pair⟩

theorem observed_extremes (hn : 0 < n) (hΓ : Cofinal Γ) {ε : ℝ} (he : 0 < ε) :
    ∃ (D : ℝ → Mat n) (h : Observed D), common D = ⊥ ∧ ScalarExcursions Γ D ∧
      ∃ q : EReal, ((-ε:ℝ) : EReal) < q ∧ q < 0 ∧ ∀ j, h.level j = q ∧
        liminf (h.read j) (cutFilter Γ) = ⊥ ∧ limsup (h.read j) (cutFilter Γ) = ⊤ := by
  obtain ⟨D,hd,hs,hz,ha,hx,q,he,hq,hf⟩ := all_orders_extremes hn hΓ he
  exact ⟨D,(observed_iff D).mpr ⟨hd,hs,ha⟩,hz,hx,q,he,hq,hf⟩

end Gravity.Plane
