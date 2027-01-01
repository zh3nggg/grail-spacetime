import Gpt.GravityAuditGlobal
import Gpt.GravityMultiplicity
import Mathlib.LinearAlgebra.Projection

/-!
Prescribed common kernels. Every subspace occurs for a smooth constant
profile without a conjugate pair. The sign test is local to the segment
and requires only the sign of the quadratic form, not symmetry of D.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Module Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {a b t : ℝ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

private theorem dot_rate {f g : ℝ → Vec n} {x y : Vec n}
    (hf : HasDerivAt f x t) (hg : HasDerivAt g y t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (x ⬝ᵥ g t + f t ⬝ᵥ y) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i s => f s i * g s i)
    fun i _ => (hasDerivAt_pi.mp hf i).fun_mul (hasDerivAt_pi.mp hg i)

private theorem increasing {f d : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (d s) s) (hd : ∀ s ∈ Icc a b, 0 ≤ d s) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun s _ => (hf s).continuousAt.continuousWithinAt
  · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hf s).deriv]
    exact hd s (interior_subset hs)

/-- Along any segment where the quadratic form of D is nonpositive,
there is no nontrivial Jacobi field vanishing at both ends. -/
theorem no_conjugate_of_nonpos (hD : Continuous D)
    (hs : ∀ s ∈ Icc a b, ∀ x : Vec n, x ⬝ᵥ (D s *ᵥ x) ≤ 0) : ¬ Conjugate D a b := by
  intro hc
  obtain ⟨hab,y,hy,ha,hb,hne⟩ := (conjugate_iff_global hD).mp hc
  have dy : ∀ s, HasDerivAt y (deriv y s) s :=
    fun s => (hy.1.differentiable (by norm_num) s).hasDerivAt
  have hm : MonotoneOn (fun s => y s ⬝ᵥ deriv y s) (Icc a b) := by
    refine increasing (fun s => dot_rate (dy s) (hy.2 s)) ?_
    intro s h
    rw [dotProduct_neg]
    exact add_nonneg (self_nonneg _) (neg_nonneg.mpr (hs s h _))
  have hm' : MonotoneOn (fun s => y s ⬝ᵥ y s) (Icc a b) := by
    refine increasing (fun s => dot_rate (dy s) (dy s)) ?_
    intro s h
    have hh := hm (left_mem_Icc.mpr hab.le) h h.1
    change y a ⬝ᵥ deriv y a ≤ y s ⬝ᵥ deriv y s at hh
    rw [ha, zero_dotProduct] at hh
    rw [dotProduct_comm (deriv y s)]
    exact add_nonneg hh hh
  have hz : ∀ s ∈ Icc a b, y s = 0 := by
    intro s h
    have he := hm' h (right_mem_Icc.mpr hab.le) h.2
    change y s ⬝ᵥ y s ≤ y b ⬝ᵥ y b at he
    rw [hb, zero_dotProduct] at he
    exact dotProduct_self_eq_zero.mp (le_antisymm he (self_nonneg _))
  obtain ⟨s,has,hsb⟩ := exists_between hab
  have hzero : y =ᶠ[𝓝 s] (fun _ => (0 : Vec n)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo a b from ⟨has,hsb⟩)] with q hq
    exact hz q (Ioo_subset_Icc_self hq)
  exact hne (hy.vanish hD hzero.eq_of_nhds
    (hzero.deriv_eq.trans (hasDerivAt_const s (0 : Vec n)).deriv))

private theorem square_action (A : Mat n) (x : Vec n) :
    x ⬝ᵥ ((-(Aᵀ * A)) *ᵥ x) = -((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
  rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]

theorem realize_common (S : Plane n) :
    ∃ M : Mat n, M.IsSymm ∧ (∀ x : Vec n, x ⬝ᵥ (M *ᵥ x) ≤ 0) ∧
      common (fun _ => M) = S ∧ ∀ a b, ¬ Conjugate (fun _ => M) a b := by
  obtain ⟨T, hp⟩ := S.exists_isCompl
  let A := LinearMap.toMatrix' (T.projection S hp.symm)
  let M := -(Aᵀ * A)
  have he : ∀ x : Vec n, A *ᵥ x = 0 ↔ x ∈ S := by
    intro x
    unfold A
    rw [LinearMap.toMatrix'_mulVec, Submodule.projection_apply_eq_zero_iff]
  have hs : M.IsSymm := by
    change (-(Aᵀ * A))ᵀ = -(Aᵀ * A)
    rw [transpose_neg, transpose_mul, transpose_transpose]
  have hn : ∀ x : Vec n, x ⬝ᵥ (M *ᵥ x) ≤ 0 := by
    intro x
    rw [show M = -(Aᵀ * A) by rfl, square_action]
    exact neg_nonpos.mpr (self_nonneg _)
  refine ⟨M, hs, hn, ?_, fun _ _ => no_conjugate_of_nonpos continuous_const (fun _ _ => hn)⟩
  ext x
  change (∀ _ : ℝ, M *ᵥ x = 0) ↔ x ∈ S
  constructor
  · intro h
    have hh := square_action A x
    rw [show -(Aᵀ * A) = M by rfl, h 0, dotProduct_zero] at hh
    exact (he x).mp (dotProduct_self_eq_zero.mp (neg_eq_zero.mp hh.symm))
  · intro h _
    change (-(Aᵀ * A)) *ᵥ x = 0
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, (he x).mpr h, Matrix.mulVec_zero, neg_zero]

/-- On any pair of nested sufficiently long segments, a nonpositive
quadratic form on both tails makes every integrated form antitone. -/
theorem mCut_antitone_of_nonpos {u v p q r : ℝ} (hD : Continuous D)
    (ht : ∀ t, r ≤ |t| → ∀ x : Vec n, x ⬝ᵥ (D t *ᵥ x) ≤ 0)
    (hu : r ≤ u) (hv : r ≤ v) (hp : u ≤ p) (hq : v ≤ q) (x : Vec n) :
    x ⬝ᵥ (mCut D p q *ᵥ x) ≤ x ⬝ᵥ (mCut D u v *ᵥ x) := by
  have neg : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, r ≤ |t|) →
      x ⬝ᵥ ((∫ t in a..b, D t) *ᵥ x) ≤ 0 := by
    intro a b hab hm
    have he := (formLin x).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      (hD.intervalIntegrable a b)
    change (∫ t in a..b, x ⬝ᵥ (D t *ᵥ x)) = x ⬝ᵥ ((∫ t in a..b, D t) *ᵥ x) at he
    rw [← he, ← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hab fun t h => neg_nonneg.mpr (ht t (hm t h) x)
  have hl := neg (-p) (-u) (neg_le_neg hp)
    (fun t h => by linarith [h.2, neg_le_abs t])
  have hr := neg v q hq (fun t h => hv.trans (h.1.trans (le_abs_self t)))
  unfold mCut
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hD.intervalIntegrable (-p) v) (hD.intervalIntegrable v q),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hD.intervalIntegrable (-p) (-u)) (hD.intervalIntegrable (-u) v),
    Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  linarith

/-- For nonpositive tails, even a sparse cofinal schedule gives all
the independent tests. Neither symmetry nor disconjugacy is used. -/
theorem KWeak.independent_of_nonpos {k : ℕ} {r : ℝ}
    (hw : KWeak Γ k D) (hc : Cofinal Γ) (hD : Continuous D)
    (ht : ∀ t, r ≤ |t| → ∀ x : Vec n, x ⬝ᵥ (D t *ᵥ x) ≤ 0) :
    KWeak (fun _ _ => True) k D := by
  intro ε hε
  obtain ⟨s, hs⟩ := hw ε hε
  refine ⟨r, fun u v huv => ?_⟩
  obtain ⟨p,q,hpq,hp,hq⟩ := hc (max s (max u v))
  obtain ⟨S,hS,he⟩ := hs p q ⟨hpq, (le_max_left _ _).trans hp, (le_max_left _ _).trans hq⟩
  refine ⟨S,hS,fun x hx => (he x hx).trans ?_⟩
  exact mCut_antitone_of_nonpos hD ht huv.2.1 huv.2.2
    ((le_max_left _ _).trans ((le_max_right _ _).trans hp))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) x

theorem cofinal_ranks_of_nonpos {k : ℕ} {r : ℝ}
    (hc : Cofinal Γ) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b)
    (ht : ∀ t, r ≤ |t| → ∀ x : Vec n, x ⬝ᵥ (D t *ᵥ x) ≤ 0) :
    KWeak Γ k D ↔ k ≤ finrank ℝ (common D) := by
  rw [← multiplicity_iff independent_no_strip hD hs ha]
  refine ⟨fun h => h.independent_of_nonpos hc hD ht, ?_⟩
  intro h ε hε
  obtain ⟨s,hs⟩ := h ε hε
  exact ⟨s,fun u v huv => hs u v ⟨trivial,huv.2⟩⟩

/-- Every prescribed null subspace has a smooth, disconjugate model
realizing all ranks at once. -/
theorem realize_all_ranks (S : Plane n) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ common D = S ∧
      (∀ a b, ¬ Conjugate D a b) ∧
      ∀ Γ : ℝ → ℝ → Prop, Cofinal Γ →
        ∀ k : ℕ, KWeak Γ k D ↔ k ≤ finrank ℝ S := by
  obtain ⟨M, hs, hn, he, ha⟩ := realize_common S
  refine ⟨fun _ => M, contDiff_const, fun _ => hs, he, ha, fun Γ hΓ k => ?_⟩
  rw [← he]
  exact cofinal_ranks_of_nonpos (r := 0) hΓ continuous_const (fun _ => hs) ha (fun _ _ => hn)

/-- The two extreme ranks, the empty screen, and every intermediate
rank are included. A proper kernel forces a nonzero profile. -/
theorem realize_dimension {k : ℕ} (hk : k ≤ n) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
      finrank ℝ (common D) = k ∧ (∀ a b, ¬ Conjugate D a b) ∧
      (k < n → D ≠ 0) ∧
      ∀ Γ : ℝ → ℝ → Prop, Cofinal Γ → ∀ j : ℕ, KWeak Γ j D ↔ j ≤ k := by
  have hlin := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp
    (Fin.castLE hk) (Fin.castLE_injective hk)
  let S : Plane n := Submodule.span ℝ (Set.range ((Pi.basisFun ℝ (Fin n)) ∘ Fin.castLE hk))
  have hs : finrank ℝ S = k := (finrank_span_eq_card hlin).trans (Fintype.card_fin _)
  obtain ⟨D,hd,hsym,he,ha,hw⟩ := realize_all_ranks S
  refine ⟨D,hd,hsym,he ▸ hs,ha,?_,by simpa only [hs] using hw⟩
  intro hlt hz
  have htop : common D = ⊤ := by
    apply top_unique
    intro x _
    change ∀ t, D t *ᵥ x = 0
    simp [hz]
  rw [← he,htop,finrank_top] at hs
  simp at hs
  omega

end Gravity.Parallel

