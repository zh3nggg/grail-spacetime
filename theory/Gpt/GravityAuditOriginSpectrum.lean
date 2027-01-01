import Gpt.GravityAuditOriginCover
import Gpt.GravityAuditOriginCluster
import Gpt.GravityAuditOriginLaw
import Gpt.GravityAuditClassification
import Gpt.GravityAffineDetection

/-!
Arbitrary origination times of the same cutoff schedule. For a
disconjugate system and any cofinal schedule the entire canonical
ordered spectrum is a simultaneous cluster point for all origins
outside a countable union of closed null sets.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {S : Set ℝ}

def fullSpectrum (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (p : ℝ × ℝ)
    (j : Fin (Fintype.card (Fin n))) : EReal :=
  spectralCut hd hs j p

theorem small_spectral_misses (hc : Cofinal Γ) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b) :
    SmallOrigins {h | ¬ MapClusterPt (canonicalLevel hd hs)
      (cutFilter (translated Γ h)) (fullSpectrum hd hs)} := by
  apply small_missing_cluster hc
  exact tendsto_pi_nhds.mpr fun j => (canonicalLevel_limit hd hs ha j).1

theorem small_false_signs (hc : Cofinal Γ) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b) :
    SmallOrigins {h | ∃ j : Fin (Fintype.card (Fin n)),
      finrank ℝ (common D) ≤ j.val ∧ 0 ≤ sampledLimit (translated Γ h) j hd hs} := by
  apply (small_spectral_misses hc hd hs ha).mono
  rintro h ⟨j,hj,hq⟩ hcl
  have hh : MapClusterPt (canonicalLevel hd hs j)
      (cutFilter (translated Γ h)) (spectralCut hd hs j) :=
    MapClusterPt.continuousAt_comp (continuous_apply j).continuousAt hcl
  obtain ⟨_,hl,he⟩ := canonicalLevel_limit hd hs ha j
  have hz : canonicalLevel hd hs j = 0 := le_antisymm hl (hq.trans hh.liminf_le)
  exact (not_lt_of_ge hj) (he.mp hz)

theorem origin_obstruction (hn : 0 < n) (hS : SmallOrigins S) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ common D = ⊥ ∧
      (∀ a b, ¬ Conjugate D a b) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ h ∈ S, ∃ r : ℝ,
        ∀ u v, Tail (translated Origin.grid h) r u v → Lower c (mCut D u v) := by
  obtain ⟨A,ha,hz,hs⟩ := Origin.grid_capture hS
  obtain ⟨D,hd,hsym,hk,ha',r,c,hc,hm⟩ :=
    simultaneous_example (Γ := fun u _ => u ∈ A) hn
      ⟨0,A,∅,ha,isClosed_empty,by simp [hz],by simp,fun _ _ h => Or.inl h.1⟩
  refine ⟨D,hd,hsym,hk,ha',c,hc,?_⟩
  intro h hh
  obtain ⟨a,ht⟩ := (translated_tail (Γ := Origin.grid)
    (P := fun u v => u ∈ A ∨ v ∈ (∅ : Set ℝ)) h).mpr (hs hh)
  refine ⟨max r a,?_⟩
  rintro u v ⟨huv,hu,hv⟩
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
  exact hm u v ⟨(ht u v ⟨huv,hu',hv'⟩).resolve_right (notMem_empty _),hu,hv⟩

def OriginTest (hk : 0 < k) (hkn : k ≤ n) (S : Set ℝ) : Prop :=
  ∀ Γ, Cofinal Γ → ∀ (D : ℝ → Mat n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm),
    finrank ℝ (common D) < k →
    (∀ h ∈ S, 0 ≤ sampledLimit (translated Γ h) (rankIndex hk hkn) hd hs) →
    ∃ a b, GlobalConjugate D a b

theorem origin_test_iff (hk : 0 < k) (hkn : k ≤ n) :
    OriginTest hk hkn S ↔ ¬ SmallOrigins S := by
  constructor
  · intro h hS
    obtain ⟨D,hd,hs,hk',ha,c,hc,hm⟩ := origin_obstruction (hk.trans_le hkn) hS
    have hh : finrank ℝ (common D) < k := by rwa [Submodule.finrank_eq_zero.mpr hk']
    have hw (z : ℝ) (hz : z ∈ S) :
        0 ≤ sampledLimit (translated Origin.grid z) (rankIndex hk hkn) hd.continuous hs := by
      obtain ⟨r,hr⟩ := hm z hz
      exact (rank_limit_iff hk hkn hd.continuous hs).mpr
        (weak_every_rank hkn ⟨r,c,hc,hr⟩)
    obtain ⟨a,b,hg⟩ := h _ Origin.grid_cofinal D hd.continuous hs hh hw
    exact ha a b ((conjugate_iff_global hd.continuous).mpr hg)
  · intro h Γ hc D hd hs hm hw
    by_contra! hno
    have ha : ∀ a b, ¬ Conjugate D a b :=
      fun a b => mt (conjugate_iff_global hd).mp (hno a b)
    apply h
    apply (small_false_signs hc hd hs ha).mono
    exact fun z hz => ⟨rankIndex hk hkn,by
      have hh := rankIndex_succ hk hkn
      omega, hw z hz⟩

def OriginLawTest (hk : 0 < k) (hkn : k ≤ n) (μ : Measure ℝ) : Prop :=
  ∀ Γ, Cofinal Γ → ∀ (D : ℝ → Mat n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm),
    finrank ℝ (common D) < k →
    (∀ᵐ h ∂μ, 0 ≤ sampledLimit (translated Γ h) (rankIndex hk hkn) hd hs) →
    ∃ a b, GlobalConjugate D a b

theorem origin_law_iff (hk : 0 < k) (hkn : k ≤ n) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    OriginLawTest hk hkn μ ↔ ¬ μ ⟂ₘ volume := by
  constructor
  · intro h he
    obtain ⟨S,hS,ha⟩ := (singular_iff_ae_small μ).mp he
    apply (origin_test_iff hk hkn).mp _ hS
    intro Γ hc D hd hs hm hw
    exact h Γ hc D hd hs hm (ha.mono hw)
  · intro h Γ hc D hd hs hm hw
    let S := {z | 0 ≤ sampledLimit (translated Γ z) (rankIndex hk hkn) hd hs}
    have hS : ¬ SmallOrigins S := fun he => h (he.singular_of_ae hw)
    exact (origin_test_iff hk hkn).mpr hS Γ hc D hd hs hm (fun _ hz => hz)

end Gravity.Parallel
