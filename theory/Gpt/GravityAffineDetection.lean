import Gpt.GravityProfile

/-!
Sharpness with no prescribed escape hypothesis on a cutoff filter.
A compactly supported negative scalar bump in a freely chosen location
forces every successful universal test to reach that location.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {u v : ℝ}

theorem negative_span (hc : Continuous D)
    (hn : ∀ t, ∀ x : Vec n, x ⬝ᵥ (D t *ᵥ x) ≤ 0)
    (hh : ¬ Lower 0 (mCut D u v)) : ∃ t ∈ Icc (-u) v, D t ≠ 0 := by
  by_contra! h
  apply hh
  intro x
  rw [zero_mul,← formAlong_integral hc,cut]
  rcases le_total (-u) v with hv | hv
  · exact intervalIntegral.integral_nonneg hv fun s hs => by simp [formAlong,h s hs]
  · rw [intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hv fun s _ => neg_nonneg.mpr (hn s x)

/-- A successful negative test on this metric locates at least one
parameter in the short interval about s between the two cutoffs. -/
theorem localized_test (s : ℝ) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ common D = ⊥ ∧
      (∀ a b, ¬ Conjugate D a b) ∧
      ∀ u v, ¬ Lower 0 (mCut D u v) → -s-2 < u ∧ s-2 < v := by
  let f : ContDiffBump s := ⟨1,2,by norm_num,by norm_num⟩
  let D : ℝ → Mat n := fun t => (-(f t ^ 2)) • (1 : Mat n)
  have hc : ContDiff ℝ ∞ D := ((show ContDiff ℝ ∞ f from f.contDiff).pow 2).neg.smul contDiff_const
  have hn (t : ℝ) (x : Vec n) : x ⬝ᵥ (D t *ᵥ x) ≤ 0 := by
    simp only [D,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (self_nonneg x)
  refine ⟨D,hc,?_,?_,fun a b =>
    no_conjugate_of_nonpos hc.continuous (fun t _ => hn t),?_⟩
  · intro t
    unfold IsSymm
    simp [D]
  · apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hs : f s = 1 := by
      apply f.one_of_mem_closedBall
      rw [Metric.mem_closedBall,dist_self]
      exact zero_le_one
    have hh := hx s
    simp only [D,smul_mulVec,one_mulVec,hs] at hh
    simpa using hh
  · intro u v hh
    obtain ⟨t,ht,he⟩ := negative_span hc.continuous hn hh
    have hd : |t-s| < 2 := by
      by_contra! h
      have hh' : f t = 0 := f.zero_of_le_dist (by rwa [Real.dist_eq])
      exact he (by simp [D,hh'])
    constructor <;> linarith [ht.1,ht.2,(abs_lt.mp hd).1,(abs_lt.mp hd).2]

theorem Lower.spectral {c : ℝ} (h : Lower c (mCut D u v)) (hc : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (j : Fin (Fintype.card (Fin n))) :
    (c : EReal) ≤ spectralCut hc hs j (u,v) := by
  rw [spectralCut,EReal.coe_le_coe_iff]
  apply (kHigh_iff_eigenvalue (mCut_hermitian hc hs u v) j).mp
  refine ⟨⊤,?_,fun x _ => h x⟩
  rw [finrank_top,Module.finrank_pi]
  exact j.isLt

def canonicalLevel (hc : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) : EReal :=
  liminf (spectralCut hc hs j) (affineEnd ×ˢ affineEnd)

theorem canonicalLevel_limit (hc : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (j : Fin (Fintype.card (Fin n))) :
    Tendsto (spectralCut hc hs j) (affineEnd ×ˢ affineEnd) (𝓝 (canonicalLevel hc hs j)) ∧
      canonicalLevel hc hs j ≤ 0 ∧
      (canonicalLevel hc hs j = 0 ↔ j.val + 1 ≤ finrank ℝ (common D)) := by
  obtain ⟨B,h⟩ := (whole_iff_disconjugate hc hs).mpr ha
  have hh := h.level_limit hc hs j
  unfold canonicalLevel
  rw [hh.liminf_eq]
  exact ⟨hh,energyLevel_nonpos h j,energyLevel_zero h hc j⟩

theorem canonicalLevel_negative (hc : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hz : common D = ⊥)
    (j : Fin (Fintype.card (Fin n))) : canonicalLevel hc hs j < 0 := by
  obtain ⟨_,hl,he⟩ := canonicalLevel_limit hc hs ha j
  exact lt_of_le_of_ne hl fun hh => by
    have h := he.mp hh
    rw [Submodule.finrank_eq_zero.mpr hz] at h
    omega

end Gravity.Parallel
