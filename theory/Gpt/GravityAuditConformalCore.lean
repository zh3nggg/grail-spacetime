import Gpt.GravityAuditConformalTails
import Gpt.GravityAuditConformalMetric

/-!
An exterior-fixed causal identification cannot recover the affine
curvature integrals or their limiting ordered spectrum. The same
identification tests every pair of events. Both metric models are
complete and disconjugate on all affine geodesics.
-/
noncomputable section
namespace Gravity.Plane.Conformal
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {ε : ℝ} {D E : ℝ → Mat n}

def ExteriorEquivalent (D E : ℝ → Mat n) : Prop :=
  ∃ Φ : Point n → Point n, Function.Bijective Φ ∧ ContDiff ℝ ∞ Φ ∧
    (∀ p, 1 < |p u| → Φ p = p ∧ g D p = g E p) ∧
    (∀ p q, Reach (g D) p q ↔ Reach (g E) (Φ p) (Φ q)) ∧
    ∃ U : ℝ → ℝ, StrictMono U ∧ Function.Surjective U ∧
      ∀ t, Φ (axis n t) = axis n (U t)

theorem Chart.exterior {U ρ b : ℝ → ℝ} (h : Chart U ρ b)
    (hf : FixedOutside U ρ b) (n : ℕ) :
    ExteriorEquivalent (tide n b) 0 := by
  refine ⟨_,h.bijective (h.onto hf),h.smooth,?_,h.reach,U,h.strict,h.onto hf,?_⟩
  · intro p hp
    refine ⟨hf.point p hp,?_⟩
    ext i j
    cases i <;> cases j <;> simp [g,profile,hf.tidal n hp]
  · intro t
    simp [mapPoint,axis,trans_co,co]

theorem observed_geometry (h : Observed D) :
    Brinkmann (g D) (inverse D) ∧ Complete (g D) (inverse D) ∧
      AllDisconjugate (g D) (inverse D) ∧
      nullRay (g D) (inverse D) (axis n) (fun _ => tangent n) ∧
      rayTidal (g D) (inverse D) (axis n) (fun _ => tangent n) = D := by
  have hm : Brinkmann (g D) (inverse D) := ⟨D,h.smooth,h.symm,rfl,rfl⟩
  have hc := h.smooth.differentiable (by simp)
  exact ⟨hm,hm.complete,(all_disconjugate_iff hc h.symm).mpr h.no_pair,
    axis_ray hc h.symm,axis_tidal hc h.symm⟩

theorem altered_data (_hn : 0 < n) (he : 0 < ε) :
    ∃ (D : ℝ → Mat n) (h : Observed D) (d : ℝ),
      -ε < d ∧ d < 0 ∧ ExteriorEquivalent D 0 ∧
      (∀ t, 1 < |t| → D t = 0) ∧ common D = ⊥ ∧
      (∀ r s : ℝ, 2 ≤ r → 2 ≤ s → mCut D r s = d • (1 : Mat n)) ∧
      ∀ j, h.level j = (d:EReal) ∧ (observed_flat n).level j = 0 ∧
        ∀ r s : ℝ, 2 ≤ r → 2 ≤ s →
          h.read j (r,s) = (d:EReal) ∧ (observed_flat n).read j (r,s) = 0 := by
  obtain ⟨U,ρ,b,h,hf,_,hp,hl⟩ := small_chart he
  let d := -(∫ t, isoQ 1 b t)
  have hd : d < 0 := neg_neg_of_pos hp
  let D := tide n b
  have ho : Observed D := h.observed n
  have hm : ∀ r s : ℝ, 2 ≤ r → 2 ≤ s → mCut D r s = d • (1 : Mat n) :=
    fun _ _ hr hs => h.exact_cut hf n hr hs
  have hk := common_zero ho hd.ne (hm _ _ le_rfl le_rfl)
  refine ⟨D,ho,d,neg_lt_neg hl,hd,h.exterior hf n,fun _ ht => hf.tidal _ ht,
    hk,hm,fun j => ?_⟩
  have hz := observed_exact ho hm j
  have hw := flat_exact n j
  exact ⟨hz.1,hw.1,fun r s hr hs => ⟨hz.2 r s hr hs,hw.2 r s hr hs⟩⟩

theorem no_order_readout (j : Fin (Fintype.card (Fin n))) :
    ¬ ∃ F : (ℝ → Mat n) → EReal,
      (∀ D E, Observed D → Observed E → ExteriorEquivalent D E → F D = F E) ∧
      ∀ D, ∀ h : Observed D, F D = h.level j := by
  rintro ⟨F,hi,hr⟩
  have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
  obtain ⟨D,h,d,_,hd,he,_,_,_,hh⟩ := altered_data hn zero_lt_one
  have ht := hi _ _ h (observed_flat n) he
  rw [hr D h,hr 0 (observed_flat n),(hh j).1,(hh j).2.1] at ht
  exact (by simpa using hd : (d:EReal) < 0).ne ht

end Gravity.Plane.Conformal
