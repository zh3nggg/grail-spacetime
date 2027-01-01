import Gpt.GravityAuditClassification
import Gpt.GravityAuditKernelModel

/-!
Sharpness of cofinality. One smooth isotropic negative profile meets
every listed bound and prevents every nontrivial weak rank test on an
empty tail from implying the existence of a conjugate pair.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C p : ℝ}

theorem cut_neBot_iff_cofinal :
    (cutFilter Γ).NeBot ↔ Cofinal Γ := by
  rw [← frequently_true_iff_neBot, Filter.Frequently, cut_eventually]
  simp [Cofinal]

theorem empty_tail_weak (hn : ¬ Cofinal Γ) (D : ℝ → Mat n) (k : ℕ) :
    KWeak Γ k D := by
  unfold Cofinal at hn
  push Not at hn
  obtain ⟨r, hr⟩ := hn
  exact fun _ _ => ⟨r,fun u v huv => (hr u v huv).elim⟩

theorem bounded_negative_model (hn : 0 < n) (hC : 0 < C) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
      (∀ t, -C ≤ ric D t) ∧ ShortLower (ric D) ∧
      (∀ p : ℝ, 1 ≤ p → DirectionPower D p C) ∧ ShortMatrix D ∧
      finrank ℝ (common D) = 0 ∧ ∀ a b, ¬ Conjugate D a b := by
  let d := min C 1
  have hd : 0 < d := lt_min hC zero_lt_one
  have hd' : d ≤ C := min_le_left _ _
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  let D := isotropic n (fun _ => -d)
  have hc : ContDiff ℝ ∞ D := contDiff_const
  have hs : ∀ t, (D t).IsSymm := by
    intro t
    unfold D IsSymm
    simp [isotropic]
  have hr : ∀ t, -C ≤ ric D t := by
    unfold D
    rw [ric_isotropic hn]
    exact fun _ => neg_le_neg hd'
  have hu : ∀ p : ℝ, 1 ≤ p → DirectionPower D p C := by
    intro p hp
    refine ⟨fun _ => -d, continuous_const,?_,?_⟩
    · intro t x
      rw [show D t = (-d/n) • (1 : Mat n) by rfl,smul_mulVec,one_mulVec,
        dotProduct_smul,smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (self_nonneg x)
      rw [le_div_iff₀ hn₀]
      linarith [mul_le_mul_of_nonneg_left hn' hd.le]
    · intro a b hab hw
      have hh : negative (fun _ => -d) = fun _ => d := by
        ext t
        simp [negative,max_eq_left hd.le]
      rw [hh,intervalIntegral.integral_const,smul_eq_mul]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hd.le _) hw).trans
        ((Real.rpow_le_self_of_le_one hd.le (min_le_right _ _) hp).trans hd')
  refine ⟨D,hc,hs,hr,ShortLower.of_bound (ric_cont hc.continuous) hC.le hr,hu,
    (hu 2 (by norm_num)).short hc.continuous (by norm_num) hC.le,?_,?_⟩
  · apply trivial_common (t := 0)
    intro x hx
    rw [show D 0 = (-d/n) • (1 : Mat n) by rfl,smul_mulVec,one_mulVec]
    exact smul_ne_zero (div_ne_zero (neg_ne_zero.mpr hd.ne') hn₀.ne') hx
  · intro a b
    apply no_conjugate_of_nonpos hc.continuous
    intro t _ x
    rw [show D t = (-d/n) • (1 : Mat n) by rfl,smul_mulVec,one_mulVec,
      dotProduct_smul,smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hn₀.le) (self_nonneg _)

theorem GlobalTests.cofinal_of_model {hk : 0 < k} {hkn : k ≤ n}
    {P : (ℝ → Mat n) → Prop} (ht : GlobalTests Γ hk hkn P)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hp : P D)
    (hz : finrank ℝ (common D) = 0) (ha : ∀ a b, ¬ Conjugate D a b) :
    Cofinal Γ := by
  by_contra hn
  have hw := empty_tail_weak hn D k
  obtain ⟨a,b,he⟩ := ((globalTests_iff hk hkn P).mp ht D hd hs hp hw (by omega)).exists_pair
  exact ha a b he

/-- Two strong rows and both versions of the short trace row, with the
cofinality requirement stated as a necessary condition, not a convention. -/
theorem rank_classification_cofinal (hk : 0 < k) (hkn : k ≤ n)
    (hC : 0 < C) (hp : 1 < p) :
    let T := GlobalTests Γ hk hkn
    let closed := ∀ r, ¬ ClosedStrip (Tail Γ r)
    (T (fun D => ∀ t, -C ≤ ric D t) ↔ Cofinal Γ ∧ (k = n ∨ closed)) ∧
    (T (fun D => ShortLower (ric D)) ↔ Cofinal Γ ∧ (k = n ∨ closed)) ∧
    (T (fun D => DirectionPower D p C) ↔ Cofinal Γ) ∧
    (T ShortMatrix ↔ Cofinal Γ) := by
  dsimp only
  obtain ⟨D,hd,hs,hb,hr,hu,hq,hz,ha⟩ := bounded_negative_model (hk.trans_le hkn) hC
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    have hc := h.cofinal_of_model hd.continuous hs hb hz ha
    exact ⟨hc, (trace_bound_iff hk hkn hc hC).mp ((globalTests_iff hk hkn _).mp h)⟩
  · rintro ⟨hc,h⟩
    exact (globalTests_iff hk hkn _).mpr ((trace_bound_iff hk hkn hc hC).mpr h)
  · intro h
    have hc := h.cofinal_of_model hd.continuous hs hr hz ha
    exact ⟨hc,(trace_short_iff hk hkn hc).mp ((globalTests_iff hk hkn _).mp h)⟩
  · rintro ⟨hc,h⟩
    exact (globalTests_iff hk hkn _).mpr ((trace_short_iff hk hkn hc).mpr h)
  · exact fun h => h.cofinal_of_model hd.continuous hs (hu p hp.le) hz ha
  · exact fun hc => (globalTests_iff hk hkn _).mpr fun _ hD hs =>
      rank_power hc hD hs hp hC.le
  · exact fun h => h.cofinal_of_model hd.continuous hs hq hz ha
  · exact fun hc => (globalTests_iff hk hkn _).mpr fun _ hD hs => rank_short hc hD hs

end Gravity.Parallel
