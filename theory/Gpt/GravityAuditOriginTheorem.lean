import Gpt.GravityAuditOriginFsigma
import Gpt.GravityAuditOriginExact

/-!
Sharp affine-origin classification. All raw observations use the
unpruned pairs in the translated schedule. The regular representative
in the reverse implication works at once for every rank and origin.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ}

def PositiveOrigins (j : Fin (Fintype.card (Fin n))) (S : Set ℝ) : Prop :=
  ∃ (Γ : ℝ → ℝ → Prop) (D : ℝ → Mat n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm),
    Cofinal Γ ∧ (∀ r s, ¬ GlobalConjugate D r s) ∧
    S = {x | 0 < sampledLimit (translated Γ x) j hd hs}

def CalibratedOrigins (n : ℕ) (S : Set ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → b < 0 →
    ∃ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      common D = ⊥ ∧ (∀ r s, ¬ GlobalConjugate D r s) ∧ IsotropicProfile D ∧
      ∀ j, canonicalLevel hd.continuous hs j = (b:EReal) ∧ ∀ x : ℝ,
        (x ∈ S → Tendsto (spectralCut hd.continuous hs j)
            (cutFilter (translated Origin.schedule x)) (𝓝 (a:EReal)) ∧
          sampledLimit (translated Origin.schedule x) j hd.continuous hs = (a:EReal)) ∧
        (x ∉ S → sampledLimit (translated Origin.schedule x) j hd.continuous hs = (b:EReal))

theorem calibrated_of_nullFsigma (hn : 0 < n) {S : Set ℝ} (h : NullFsigma S) :
    CalibratedOrigins n S := by
  intro a b ha hb
  obtain ⟨D,hd,hs,hk,hc,hi,hh⟩ := exact_origins hn h ha hb
  refine ⟨D,hd,hs,hk,fun r s => mt (conjugate_iff_global hd.continuous).mpr (hc r s),hi,
    fun j => ⟨(hh j).1,fun x => ⟨fun hx => ?_,((hh j).2 x).2⟩⟩⟩
  have ht := ((hh j).2 x).1 hx
  have : (cutFilter (translated Origin.schedule x)).NeBot :=
    cut_neBot_iff_cofinal.mpr (Origin.schedule_cofinal.translated x)
  exact ⟨ht,ht.liminf_eq⟩

theorem CalibratedOrigins.positive {S : Set ℝ} (hc : CalibratedOrigins n S)
    (j : Fin (Fintype.card (Fin n))) : PositiveOrigins j S := by
  obtain ⟨D,hd,hs,_,ha,_,hh⟩ := hc 1 (-1) zero_lt_one (by norm_num)
  refine ⟨_,D,hd.continuous,hs,Origin.schedule_cofinal,ha,?_⟩
  ext x
  simp only [mem_ofPred_eq]
  by_cases hx : x ∈ S
  · rw [(((hh j).2 x).1 hx).2]
    simp [hx]
  · rw [((hh j).2 x).2 hx]
    simp [hx]

theorem PositiveOrigins.nullFsigma {S : Set ℝ} {j : Fin (Fintype.card (Fin n))}
    (hp : PositiveOrigins j S) : NullFsigma S := by
  obtain ⟨Γ,D,hd,hs,hc,ha,rfl⟩ := hp
  exact positive_origins_nullFsigma hc hd hs
    (fun r s => mt (conjugate_iff_global hd).mp (ha r s)) j

theorem origin_classification (j : Fin (Fintype.card (Fin n))) (S : Set ℝ) :
    (PositiveOrigins j S ↔ NullFsigma S) ∧ (NullFsigma S ↔ CalibratedOrigins n S) := by
  have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
  exact ⟨⟨PositiveOrigins.nullFsigma,fun h => (calibrated_of_nullFsigma hn h).positive j⟩,
    ⟨calibrated_of_nullFsigma hn,fun h => (h.positive j).nullFsigma⟩⟩

end Gravity.Parallel
