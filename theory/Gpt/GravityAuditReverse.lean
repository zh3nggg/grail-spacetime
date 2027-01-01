import Gpt.GravityAuditGlobal
import Gpt.GravitySpectralFocus

/-!
Affine reversal exchanges the two cutoffs. The displacement is pulled
back unchanged and the velocity changes sign. No parity or symmetry
of the tidal profile is required.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a b : ℝ} {D : ℝ → Mat n}

def Mirrored (D : ℝ → Mat n) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ b, L < b → ∃ t ∈ Icc (-L) L, Conjugate D t b

theorem Conjugate.reflect (h : Conjugate D a b) (hD : Continuous D) :
    Conjugate (fun t => D (-t)) (-b) (-a) := by
  obtain ⟨hab,y,z,hf,ha,hb,hne⟩ := (conjugate_iff_system hD).mp h
  apply (conjugate_iff_system (hD.comp continuous_id'.neg)).mpr
  refine ⟨neg_lt_neg hab, fun t => y (-t), fun t => -z (-t), ?_, by simpa using hb, by simpa using ha, ?_⟩
  · intro t
    obtain ⟨hy,hz⟩ := hf (-t)
    exact ⟨by simpa [Function.comp_def] using! (hy.scomp t (hasDerivAt_neg t)),
      by simpa [Function.comp_def] using! (hz.scomp t (hasDerivAt_neg t)).neg⟩
  · rcases hne with h | h
    · left
      intro he
      apply h
      funext t
      simpa using congrFun he (-t)
    · right
      intro he
      apply h
      funext t
      simpa using congrFun he (-t)

theorem conjugate_reflection (hD : Continuous D) :
    Conjugate (fun t => D (-t)) a b ↔ Conjugate D (-b) (-a) := by
  constructor
  · intro h
    simpa [Function.comp_def] using h.reflect (hD.comp continuous_id'.neg)
  · intro h
    simpa using h.reflect hD

theorem mCut_reflection (D : ℝ → Mat n) (u v : ℝ) :
    mCut (fun t => D (-t)) u v = mCut D v u := by
  unfold mCut
  rw [intervalIntegral.integral_comp_neg, neg_neg]

theorem target_reflection (hD : Continuous D) (h : Target (fun t => D (-t))) :
    Mirrored D := by
  obtain ⟨L,hL,h⟩ := h
  refine ⟨L,hL,fun b hb => ?_⟩
  obtain ⟨t,ht,he⟩ := h (-b) (neg_lt_neg hb)
  refine ⟨-t, ⟨neg_le_neg ht.2, by linarith [ht.1]⟩, ?_⟩
  simpa using (conjugate_reflection hD).mp he

theorem target_reflection_iff (hD : Continuous D) :
    Target (fun t => D (-t)) ↔ Mirrored D := by
  refine ⟨target_reflection hD, ?_⟩
  rintro ⟨L,hL,h⟩
  refine ⟨L,hL,fun a ha => ?_⟩
  obtain ⟨t,ht,he⟩ := h (-a) (by linarith)
  refine ⟨-t, ⟨neg_le_neg ht.2, by linarith [ht.1]⟩, ?_⟩
  simpa using he.reflect hD

end Gravity.Parallel

