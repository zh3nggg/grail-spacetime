import Gpt.GravityAuditPlaneScreen
import Gpt.GravityAuditOriginTheorem
import Gpt.GravityAuditPlaneNEC

/-!
The exact origin sets occur on actual complete null rays. The
calibrated spacetime is not vacuum. Its signed conserved source
violates null nonnegativity on a nonempty open slab.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {S : Set ℝ} {a b : ℝ} {Γ : ℝ → ℝ → Prop}

theorem observed_origins_iff (j : Fin (Fintype.card (Fin n))) (S : Set ℝ) :
    (∃ (Γ : ℝ → ℝ → Prop) (D : ℝ → Mat n) (h : Observed D),
      Cofinal Γ ∧ S = {x | 0 < liminf (h.read j) (cutFilter (translated Γ x))}) ↔
      NullFsigma S := by
  constructor
  · rintro ⟨Γ,D,h,hc,rfl⟩
    exact positive_origins_nullFsigma hc h.smooth.continuous h.symm h.no_pair j
  · intro h
    have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
    obtain ⟨D,hd,hs,_,ha,_,hh⟩ := calibrated_of_nullFsigma hn h 1 (-1) zero_lt_one (by norm_num)
    have ho : Observed D := (observed_iff D).mpr ⟨hd,hs,
      fun r s => mt (conjugate_iff_global hd.continuous).mp (ha r s)⟩
    refine ⟨_,D,ho,Origin.schedule_cofinal,?_⟩
    ext x
    change x ∈ S ↔ 0 < sampledLimit (translated Origin.schedule x) j hd.continuous hs
    by_cases hx : x ∈ S
    · rw [(((hh j).2 x).1 hx).2]
      simp [hx]
    · rw [((hh j).2 x).2 hx]
      simp [hx]

theorem calibrated_wave (hn : 0 < n) (hS : NullFsigma S) (ha : 0 < a) (hb : b < 0) :
    ∃ (D : ℝ → Mat n) (h : Observed D),
      Brinkmann (g D) (inverse D) ∧ Complete (g D) (inverse D) ∧
      AllDisconjugate (g D) (inverse D) ∧ Nonflat (g D) (inverse D) ∧
      nullRay (g D) (inverse D) (axis n) (fun _ => tangent n) ∧
      rayGeneric (g D) (inverse D) (axis n) (fun _ => tangent n) ∧
      rayTidal (g D) (inverse D) (axis n) (fun _ => tangent n) = D ∧
      (∃ t r : ℝ, 0 < r ∧ ∀ p : Point n, |p u - t| < r →
        ¬ NullNonnegative (g D) (einstein (g D) (inverse D)) p ∧
        ∀ x : Point n, x u ≠ 0 → pair (einstein (g D) (inverse D)) p x x < 0) ∧
      common D = ⊥ ∧ IsotropicProfile D ∧
      ∀ j, h.level j = (b:EReal) ∧ ∀ x : ℝ,
        (x ∈ S → Tendsto (h.read j) (cutFilter (translated Origin.schedule x)) (𝓝 (a:EReal)) ∧
          liminf (h.read j) (cutFilter (translated Origin.schedule x)) = (a:EReal)) ∧
        (x ∉ S → liminf (h.read j) (cutFilter (translated Origin.schedule x)) = (b:EReal)) := by
  obtain ⟨D,hd,hs,hk,hc,hi,hh⟩ := calibrated_of_nullFsigma hn hS a b ha hb
  have ho : Observed D := (observed_iff D).mpr ⟨hd,hs,
    fun r s => mt (conjugate_iff_global hd.continuous).mp (hc r s)⟩
  have hm : Brinkmann (g D) (inverse D) := ⟨D,hd,hs,rfl,rfl⟩
  have he := hd.differentiable (by simp)
  have hnz : ∃ t, D t ≠ 0 := by
    by_contra! hz
    have hv : (fun _ : Fin n => (1:ℝ)) ∈ common D := fun t => by simp [hz]
    rw [hk,Submodule.mem_bot] at hv
    exact one_ne_zero (show (1:ℝ) = 0 from congrFun hv ⟨0,hn⟩)
  have hu := (all_disconjugate_iff he hs).mpr ho.no_pair
  have hf := hm.nonflat_iff.mpr ((generic_iff he hs).mpr hnz)
  have hr := axis_ray he hs
  have hg := (ray_generic_iff he hs hr).mpr (by rw [axis_tidal he hs]; exact hnz)
  exact ⟨D,ho,hm,hm.complete,hu,hf,hr,hg,axis_tidal he hs,
    hm.nec_failure hn hf (hm.disconjugate_iff.mp hu),hk,hi,hh⟩

end Gravity.Plane
