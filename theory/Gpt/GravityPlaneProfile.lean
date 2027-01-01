import Gpt.GravityPlaneJacobi
import Gpt.GravityProfile

/-!
Geometric range of directed limits. The metric class is specified
only by its coordinate expression and smooth symmetric profile.
Nullness, the affine geodesic equation, the tidal matrix and the
equivalence of the two notions of conjugacy have separate proofs.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {G inv : MetricField n}

def Brinkmann (G inv : MetricField n) : Prop :=
  ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ G = g D ∧ inv = inverse D

theorem Brinkmann.facts (h : Brinkmann G inv) :
    nullAffineAxis G inv ∧ ContDiff ℝ ∞ (screenTidal G inv) ∧
    (∀ t, (screenTidal G inv t).IsSymm) ∧
    alongRic G inv = ric (screenTidal G inv) ∧
    (generic G inv ↔ ∃ t, screenTidal G inv t ≠ 0) ∧
    (∀ a b, axisConjugate G inv a b ↔ Conjugate (screenTidal G inv) a b) := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc := hd.differentiable (by simp)
  have he := ric_eq hc hs
  rw [tidal_eq hc hs] at he ⊢
  exact ⟨axis_geodesic hc hs,hd,hs,he,generic_iff hc hs,fun _ _ => axis_conjugate_iff hc hs⟩

theorem Brinkmann.disconjugate (h : Brinkmann G inv)
    (ha : ∀ a b, ¬ axisConjugate G inv a b) :
    ∀ a b, ¬ Conjugate (screenTidal G inv) a b :=
  fun a b => mt (h.facts.2.2.2.2.2 a b).mpr (ha a b)

/-- A profile is recoverable from a smooth wave, on its complete
central null geodesic without conjugate points, exactly in this range. -/
theorem geometric_profile_iff (q : Vec n → EReal) :
    (∃ G inv : MetricField n, Brinkmann G inv ∧ nullAffineAxis G inv ∧
      (∀ a b, ¬ axisConjugate G inv a b) ∧
      ∀ x, Tendsto (projectedCut (screenTidal G inv) x)
        (affineEnd ×ˢ affineEnd) (𝓝 (q x))) ↔
      ∃ F A, Profile q F A := by
  constructor
  · rintro ⟨G,inv,h,_,ha,hq⟩
    obtain ⟨_,hd,hs,_⟩ := h.facts
    refine (profile_characterization q).2.mp
      ⟨screenTidal G inv,hd,hs,h.disconjugate ha,funext (fun x => ?_)⟩
    exact (hq x).liminf_eq
  · intro hm
    obtain ⟨D,hd,hs,ha,he⟩ := (profile_characterization q).2.mpr hm
    have hc := hd.differentiable (by simp)
    refine ⟨g D,inverse D,⟨D,hd,hs,rfl,rfl⟩,axis_geodesic hc hs,?_,?_⟩
    · exact fun a b => mt (axis_conjugate_iff hc hs).mp (ha a b)
    · rw [tidal_eq hc hs,← he]
      exact (disconjugate_limit hd.continuous hs ha).2.1

theorem geometric_flag (K F : Parallel.Plane n) (hk : K ≤ F) :
    ∃ G inv : MetricField n, Brinkmann G inv ∧ nullAffineAxis G inv ∧
      (∀ a b, ¬ axisConjugate G inv a b) ∧ common (screenTidal G inv) = K ∧
      (∀ x, x ∈ F ↔ ⊥ < canonical (screenTidal G inv) x) := by
  obtain ⟨D,hd,hs,ha,he,hf⟩ := flag_realization K F hk
  have hc := hd.differentiable (by simp)
  refine ⟨g D,inverse D,⟨D,hd,hs,rfl,rfl⟩,axis_geodesic hc hs,
    fun a b => mt (axis_conjugate_iff hc hs).mp (ha a b),?_⟩
  rw [tidal_eq hc hs]
  exact ⟨he,hf⟩

theorem Brinkmann.geometric_partition (h : Brinkmann G inv)
    (ha : ∀ a b, ¬ axisConjugate G inv a b) :
    let T := screenTidal G inv
    ∃ F : Parallel.Plane n, common T ≤ F ∧ (∀ x, x ∈ F ↔ ⊥ < canonical T x) ∧
    ∃ levels : Fin (Fintype.card (Fin n)) → EReal,
      (∀ B, ∀ b : WholeBeam B T, F = energyPlane b ∧ levels = energyLevel b) ∧
      ∀ j, Tendsto (spectralCut h.facts.2.1.continuous h.facts.2.2.1 j)
          (affineEnd ×ˢ affineEnd) (𝓝 (levels j)) ∧ levels j ≤ 0 ∧
        (levels j = 0 ↔ j.val + 1 ≤ finrank ℝ (common T)) ∧
        (⊥ < levels j ↔ j.val + 1 ≤ finrank ℝ F) :=
  ordered_partition h.facts.2.1.continuous h.facts.2.2.1 (h.disconjugate ha)

theorem geometric_rank_iff {k : ℕ} {Γ : ℝ → ℝ → Prop} (hk : 0 < k) (hkn : k ≤ n) :
    (∀ G inv : MetricField n, ∀ h : Brinkmann G inv,
      0 ≤ sampledLimit Γ
        (⟨k-1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n)))
        h.facts.2.1.continuous h.facts.2.2.1 →
      finrank ℝ (common (screenTidal G inv)) < k → ∃ a b, axisConjugate G inv a b) ↔
        ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  let j : Fin (Fintype.card (Fin n)) := ⟨k-1,by rw [Fintype.card_fin]; omega⟩
  have he {D : ℝ → Mat n} (hc : Continuous D) (hs : ∀ t, (D t).IsSymm) :
      0 ≤ sampledLimit Γ j hc hs ↔ KWeak Γ k D := by
    rw [sampled_nonneg_iff,show j.val+1 = k from Nat.sub_add_cancel hk]
  constructor
  · intro h r hr
    obtain ⟨D,hd,hs,hz,ha,hp⟩ := simultaneous_example (hk.trans_le hkn) ⟨r,hr⟩
    have hc := hd.differentiable (by simp)
    have hm : Brinkmann (g D) (inverse D) := ⟨D,hd,hs,rfl,rfl⟩
    have ht := tidal_eq hc hs
    obtain ⟨a,b,hab⟩ := h _ _ hm
      ((he hm.facts.2.1.continuous hm.facts.2.2.1).mpr
        (by rw [ht]; exact weak_every_rank hkn hp))
      (by rwa [ht,Submodule.finrank_eq_zero.mpr hz])
    exact ha a b ((axis_conjugate_iff hc hs).mp hab)
  · intro hr G inv h hq hdim
    obtain ⟨_,hd,hs,_,_,hp⟩ := h.facts
    obtain ⟨a,b,hab⟩ := (multiplicity_focus hr hd.continuous hs
      ((he hd.continuous hs).mp hq) hdim).exists_pair
    exact ⟨a,b,(hp a b).mpr hab⟩

end Gravity.Plane
