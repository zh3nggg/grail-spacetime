import Gpt.GravityMultiplicity

/-!
For disconjugate systems the same two exceptional endpoint sets work
for every direction. All other sufficiently deep cuts identify the
full common kernel, with a uniform gap on the remaining spectrum.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {u v d : ℝ} {S : Plane n}

theorem common_action (hD : Continuous D) {x : Vec n} (hx : x ∈ common D) (u v : ℝ) :
    mCut D u v *ᵥ x = 0 := by
  ext i
  have he := (action x i).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (hD.intervalIntegrable (-u) v)
  change (∫ t in -u..v, (D t *ᵥ x) i) = (mCut D u v *ᵥ x) i at he
  change ∀ t, D t *ᵥ x = 0 at hx
  rw [← he]
  simp [hx]

theorem restricted_exceptional (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) {K : Set (Vec n)} (hc : IsCompact K)
    (hk : ∀ x ∈ K, x ∉ common D) :
    ∃ r d : ℝ, 0 < d ∧ ClosedStrip (Tail
      (fun u v => InCone K (-d) (mCut D u v)) r) := by
  have hl : Long D := by
    by_contra h'
    obtain ⟨x, y, hh⟩ := (target_of_not_long hD hs h').exists_pair
    exact ha x y hh
  obtain ⟨a, e, hp, hn, hb⟩ := compact_charged hD hc hk
  have hh : ∀ M : ℝ, ∃ L, M ≤ L ∧ ∃ B, Beam L B D ∧
      ∀ x ∈ K, e ≤ x ⬝ᵥ (mEnergy B a *ᵥ x) := by
    intro M
    obtain ⟨L, hL, B, ho⟩ := hl (max M (a+1))
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hL
    exact ⟨L, h₁, B, ho, hb L h₂ B ho⟩
  refine ⟨max 0 (a+1), e/2, by linarith, ?_⟩
  refine restricted_strip hD hp.le (show 0 < e/8 by linarith) hh ?_
  rw [show 4*(e/8)-e = -(e/2) by ring]
  exact fun _ _ ht => ht.1

theorem complement_negative (hd : 0 < d) (hb : ¬ InCone (unitPart S) (-d) (mCut D u v))
    {x : Vec n} (hx : x ∈ S) (hn : x ≠ 0) : x ⬝ᵥ (mCut D u v *ᵥ x) < 0 := by
  by_contra! h
  let r := Real.sqrt (x ⬝ᵥ x)
  have hr : 0 < r := Real.sqrt_pos.mpr (self_pos hn)
  have hsq : r*r = x ⬝ᵥ x := Real.mul_self_sqrt (self_nonneg x)
  have he : (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hsq]
    field_simp
  apply hb
  refine ⟨_, ⟨S.smul_mem r⁻¹ hx, he⟩, he, ?_⟩
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact (neg_nonpos.mpr hd.le).trans (by positivity)

theorem complement_form (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hc : IsCompl (common D) S) (hd : 0 < d)
    (hb : ¬ InCone (unitPart S) (-d) (mCut D u v))
    (x : Vec n) : x ⬝ᵥ (mCut D u v *ᵥ x) ≤ 0 ∧
      (x ⬝ᵥ (mCut D u v *ᵥ x) = 0 ↔ x ∈ common D) := by
  by_cases hx : x ∈ common D
  · rw [common_integral hD hx]
    exact ⟨le_rfl, iff_of_true rfl hx⟩
  have he : x ∈ common D ⊔ S := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp he
  have hn : z ≠ 0 := by
    intro hn
    rw [hn, add_zero] at hx
    exact hx hy
  have h₁ : y ⬝ᵥ (mCut D u v *ᵥ z) = 0 := by
    rw [Matrix.dotProduct_mulVec y (mCut D u v), ← Matrix.mulVec_transpose,
      (mCut_hermitian hD hs u v).isSymm.eq, common_action hD hy, zero_dotProduct]
  rw [Matrix.mulVec_add, common_action hD hy, zero_add, add_dotProduct, h₁, zero_add]
  have hneg := complement_negative hd hb hz hn
  exact ⟨hneg.le, iff_of_false hneg.ne hx⟩

theorem complement_eigenvalues (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hc : IsCompl (common D) S) (hd : 0 < d)
    (hb : ¬ InCone (unitPart S) (-d) (mCut D u v)) (j : Fin (Fintype.card (Fin n))) :
    (j.val < finrank ℝ (common D) → (mCut_hermitian hD hs u v).eigenvalues₀ j = 0) ∧
    (finrank ℝ (common D) ≤ j.val → (mCut_hermitian hD hs u v).eigenvalues₀ j < -d) := by
  have hh := mCut_hermitian hD hs u v
  constructor
  · intro hj
    refine le_antisymm ?_ ((kHigh_iff_eigenvalue hh j).mp ?_)
    · obtain ⟨T, ht, he⟩ := (kHigh_iff_eigenvalue hh j).mpr (le_refl _)
      have hn : T ≠ ⊥ := fun h => by rw [Submodule.finrank_eq_zero.mpr h] at ht; omega
      obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      exact nonpos_of_mul_nonpos_left
        ((he x hx).trans (complement_form hD hs hc hd hb x).1) (self_pos hn)
    · refine ⟨common D, hj, ?_⟩
      intro x hx
      rw [common_integral hD hx, zero_mul]
  · intro hj
    by_contra! h
    obtain ⟨T, ht, he⟩ := (kHigh_iff_eigenvalue hh j).mpr h
    have hn : ¬ Disjoint T S := by
      intro h'
      have hl := Submodule.finrank_add_finrank_le_of_disjoint h'
      rw [← Submodule.finrank_add_eq_of_isCompl hc] at hl
      exact ((Nat.lt_succ_of_le hj).trans_le ht).not_ge (Nat.le_of_add_le_add_right hl)
    obtain ⟨x, hx, hy, hu⟩ := normalized_in_both hn
    exact hb ⟨x, ⟨hy, hu⟩, hu, by simpa only [hu, mul_one] using he x hx⟩

/-- Two closed sets of finite length suffice for simultaneous, exact
recovery of the common kernel and a strict gap for every other eigenvalue. -/
theorem recovery (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    ∃ r d : ℝ, 0 < d ∧ ∃ A B : Set ℝ,
      IsClosed A ∧ IsClosed B ∧ volume A ≠ ⊤ ∧ volume B ≠ ⊤ ∧
      ∀ u v, r ≤ u → r ≤ v → u ∉ A → v ∉ B →
        (-(mCut D u v)).PosSemidef ∧
        (∀ x, mCut D u v *ᵥ x = 0 ↔ x ∈ common D) ∧
        (∀ x, x ⬝ᵥ (mCut D u v *ᵥ x) = 0 ↔ x ∈ common D) ∧
        ∀ j : Fin (Fintype.card (Fin n)),
          (j.val < finrank ℝ (common D) → (mCut_hermitian hD hs u v).eigenvalues₀ j = 0) ∧
          (finrank ℝ (common D) ≤ j.val → (mCut_hermitian hD hs u v).eigenvalues₀ j < -d) := by
  obtain ⟨S, hc⟩ := (common D).exists_isCompl
  have hk : ∀ x ∈ unitPart S, x ∉ common D := by
    intro x hx he
    have hz := Submodule.disjoint_def.mp hc.disjoint x he hx.1
    have hu := hx.2
    simp [hz] at hu
  obtain ⟨r, d, hd, A, B, hA, hB, hA', hB', he⟩ :=
    restricted_exceptional hD hs ha (compact_part S) hk
  refine ⟨r, d, hd, A, B, hA, hB, hA', hB', ?_⟩
  intro u v hu hv hau hbv
  have hb : ¬ InCone (unitPart S) (-d) (mCut D u v) :=
    fun h => (he u v ⟨h, hu, hv⟩).elim hau hbv
  have hf := complement_form hD hs hc hd hb
  refine ⟨?_, ?_, fun x => (hf x).2, complement_eigenvalues hD hs hc hd hb⟩
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (mCut_hermitian hD hs u v).neg
    intro x
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
    exact (hf x).1
  · intro x
    refine ⟨fun h => (hf x).2.mp ?_, fun hx => common_action hD hx u v⟩
    rw [h, dotProduct_zero]

end Gravity.Parallel
