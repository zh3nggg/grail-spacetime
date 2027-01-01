import Gpt.GravityLineCard
import Gpt.GravityPointExamples
import Gpt.GravityAuditReach
import Gpt.GravityPointUnique

/-!
Geometric statement of the finite receiver test. The complete
wave used in the theorem is the very same metric used to compute
all sender records, not an unspecified realizing metric.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {a b c v w : ℝ} {D : ℝ → Mat n}

theorem Observed.geometry (h : Observed D) :
    Complete (g D) (inverse D) ∧ AllDisconjugate (g D) (inverse D) ∧
      CompactDiamonds (g D) ∧ CausalOrder (g D) ∧
      screenTidal (g D) (inverse D) = D := by
  have hm : Brinkmann (g D) (inverse D) := ⟨D,h.smooth,h.symm,rfl,rfl⟩
  have hc := h.smooth.differentiable (by simp)
  exact ⟨hm.complete,(all_disconjugate_iff hc h.symm).mpr h.no_pair,
    (compact_diamonds_iff hc.continuous h.symm).mpr h.no_pair,
    causal_order_all D,tidal_eq hc h.symm⟩

theorem visibility (h : Observed D) (j : Fin n) (hab : a < b) :
    (Complete (g D) (inverse D) ∧ AllDisconjugate (g D) (inverse D) ∧
      CompactDiamonds (g D) ∧ CausalOrder (g D) ∧
      screenTidal (g D) (inverse D) = D) ∧
    (ResolvesAt D (omitSite j) b ↔ ∃ t < b, ∃ i, i ≠ j ∧ D t i j ≠ 0) ∧
    (Function.Injective (pastSample D (omitSite j)) ↔
      ∀ t, ∃ s < t, ∃ i, i ≠ j ∧ D s i j ≠ 0) ∧
    (ResolvesAt D (omitSite j) b ↔
      ∃ c < b, c ≠ a ∧ ∃ i, i ≠ j ∧
        (twoLaunch (omitSite j) a c (basis i)).encard = ((n+2 : ℕ) : ENat) ∧
        Resolving D (twoLaunch (omitSite j) a c (basis i)) b) ∧
    (∀ L, BeforePhase L b → FromSites L (omitSite j) → Resolving D L b →
      ((n+1 : ℕ) : ENat) < L.encard) ∧
    (¬ ResolvesAt D (omitSite j) b →
      ∀ r, pastSample D (omitSite j) (co b r (basis j)) =
        pastSample D (omitSite j) (co b r (-(basis j)))) := by
  have hc := h.smooth.continuous
  have hh := omitted_phase_iff hc h.symm h.no_pair j b
  refine ⟨h.geometry,hh,omitted_all_iff hc h.symm h.no_pair j,
    hh.trans (omitted_optimum hc h.symm h.no_pair j hab),
    fun _ => (omit_hyperplane j).minimum hc h.symm h.no_pair,?_⟩
  intro hn r
  apply identical_before (omit_hyperplane j) hc h.symm
  intro t ht
  by_contra he
  exact hn ((hyperplane_resolves_iff (omit_hyperplane j) hc h.symm h.no_pair b).mpr ⟨t,ht,he⟩)

end Gravity.Plane
