import Gpt.GravityIVP
import Gpt.GravityLagrange
import Mathlib.Analysis.Normed.Operator.Prod

/-!
Jacobi initial values J(a)=0 and J'(a)=1 are realized for every
continuous tidal matrix and any finite endpoint b ≥ a.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a b : ℝ} {D : ℝ → Mat n}

def jacobiSystem (D : ℝ → Mat n) (t : ℝ) (z : Mat n × Mat n) :=
  (z.2, -(D t * z.1))

theorem jacobi_along (hD : Continuous D) : IVP.Along (jacobiSystem D) := by
  intro z hz
  exact hz.snd.prodMk (hD.mul hz.fst).neg

theorem jacobi_lipschitz {K : ℝ} (hK : 1 ≤ K) {t : ℝ} (ht : ‖D t‖ ≤ K)
    (u v : Mat n × Mat n) :
    ‖jacobiSystem D t u - jacobiSystem D t v‖ ≤ K * ‖u-v‖ := by
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_snd_le (u-v)).trans (le_mul_of_one_le_left (norm_nonneg _) hK)
  · change ‖-(D t * u.1) - -(D t * v.1)‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev, ← mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ht (norm_fst_le (u-v)) (norm_nonneg _) (zero_le_one.trans hK))

theorem exists_vertex (hD : Continuous D) (hab : a ≤ b) :
    ∃ J V, FromVertex D J V a b := by
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    hD.norm.continuousOn
  let K := max 1 ‖D s‖
  have hk : 1 ≤ K := le_max_left _ _
  have hl : ∀ t ∈ Icc a b, ∀ u v,
      ‖jacobiSystem D t u - jacobiSystem D t v‖ ≤ (2*K/2) * ‖u-v‖ := by
    intro t ht
    rw [show 2*K/2 = K by ring]
    exact jacobi_lipschitz hk ((hs ht).trans (le_max_right _ _))
  obtain ⟨z, hz, hd⟩ := IVP.exists_solution hab (by linarith : 0 < 2*K)
    (jacobi_along hD) (0, 1) hl
  refine ⟨fun t => (z t).1, fun t => (z t).2, congrArg Prod.fst hz, congrArg Prod.snd hz, ?_⟩
  intro t ht
  exact ⟨(ContinuousLinearMap.fst ℝ (Mat n) (Mat n)).hasFDerivAt.comp_hasDerivAt t (hd t ht),
    (ContinuousLinearMap.snd ℝ (Mat n) (Mat n)).hasFDerivAt.comp_hasDerivAt t (hd t ht)⟩

end Gravity.Parallel
