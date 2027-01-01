import Gpt.GravityCompression
import Gpt.GravityModelShape
import Gpt.GravityAuditFlag
import Gpt.GravityOrderedEnergyLimit

/-!
Sharp description of the entire range of the canonical directional
limit. Every negative semidefinite form on a subspace, extended by
minus infinity elsewhere, already occurs for smooth data.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {q : Vec n → EReal} {F : Plane n} {A : Mat n}

theorem profile_realization (F : Plane n) (A : Mat n) (hp : A.PosSemidef) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
      (∀ a b, ¬ Conjugate D a b) ∧ Profile (canonical D) F A := by
  obtain ⟨Q,hq,hQ⟩ := symmetric_kernel F
  obtain ⟨P,hp',hP⟩ := psd_symmetric_square A hp
  obtain ⟨f,hf,hz,hm⟩ := unit_pulse
  obtain ⟨hd,hs,h⟩ := prescribed_regular hp' hq hf
  refine ⟨_,hd,hs,(whole_iff_disconjugate hd.continuous hs).mp ⟨_,h⟩,hp,?_,?_⟩
  · intro x hx
    rw [prescribed_interior h hd.continuous hm ((hQ x).mpr hx),hP]
  · intro x hx
    exact prescribed_exterior h hd.continuous hz (mt (hQ x).mp hx)

theorem profile_characterization (q : Vec n → EReal) :
    ((∃ D : ℝ → Mat n, Continuous D ∧ (∀ t, (D t).IsSymm) ∧
      (∀ a b, ¬ Conjugate D a b) ∧ canonical D = q) ↔ ∃ F A, Profile q F A) ∧
    ((∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
      (∀ a b, ¬ Conjugate D a b) ∧ canonical D = q) ↔ ∃ F A, Profile q F A) := by
  have forward : ∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      (∀ a b, ¬ Conjugate D a b) → canonical D = q → ∃ F A, Profile q F A := by
    intro D hD hs ha he
    obtain ⟨B,h⟩ := (whole_iff_disconjugate hD hs).mpr ha
    rw [← he]
    exact ⟨energyPlane h,h.represent hD hs⟩
  have back : (∃ F A, Profile q F A) → ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧
      (∀ t, (D t).IsSymm) ∧ (∀ a b, ¬ Conjugate D a b) ∧ canonical D = q := by
    rintro ⟨S,M,h⟩
    obtain ⟨D,hd,hs,ha,hm⟩ := profile_realization S M h.1
    refine ⟨D,hd,hs,ha,?_⟩
    funext x
    by_cases hx : x ∈ S
    · exact (hm.2.1 x hx).trans (h.2.1 x hx).symm
    · exact (hm.2.2 x hx).trans (h.2.2 x hx).symm
  refine ⟨⟨?_,?_⟩,⟨?_,back⟩⟩
  · rintro ⟨D,hd,hs,ha,he⟩
    exact forward D hd hs ha he
  · intro he
    obtain ⟨D,hd,hs,ha,hq⟩ := back he
    exact ⟨D,hd.continuous,hs,ha,hq⟩
  · rintro ⟨D,hd,hs,ha,he⟩
    exact forward D hd.continuous hs ha he

theorem flag_realization (K F : Plane n) (hk : K ≤ F) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
      (∀ a b, ¬ Conjugate D a b) ∧ common D = K ∧
      (∀ x, x ∈ F ↔ ⊥ < canonical D x) := by
  obtain ⟨P,hp,hP⟩ := symmetric_kernel K
  let A := Pᵀ * P
  have he (x : Vec n) : x ⬝ᵥ (A *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [show A = Pᵀ * P from rfl,← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x Pᵀ,Matrix.vecMul_transpose]
  have ha : A.PosSemidef := by
    have hh : A.IsHermitian := by
      change (Pᵀ * P)ᴴ = _
      simp [A,hp.eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh ?_
    intro x
    rw [star_trivial,he]
    exact self_nonneg _
  obtain ⟨D,hd,hs,hc,_,hf,ho⟩ := profile_realization F A ha
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd.continuous hs).mpr hc
  refine ⟨D,hd,hs,hc,?_,?_⟩
  · ext x
    rw [← hb.canonical_kernel hd.continuous x]
    by_cases hx : x ∈ F
    · rw [hf x hx,he]
      simp only [EReal.coe_eq_zero,neg_eq_zero,dotProduct_self_eq_zero,hP]
    · rw [ho x hx]
      exact iff_of_false EReal.bot_ne_zero (fun h => hx (hk h))
  · intro x
    constructor
    · intro hx
      rw [hf x hx]
      exact EReal.bot_lt_coe _
    · intro he'
      by_contra hn
      rw [ho x hn] at he'
      exact lt_irrefl _ he'

end Gravity.Parallel
