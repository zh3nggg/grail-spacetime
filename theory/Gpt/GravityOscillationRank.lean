import Gpt.GravityOscillationCost

/-!
For every cofinal sample relation, even a common smooth isotropic
example with arbitrarily small canonical loss can have raw lower
limit minus infinity and upper limit plus infinity at all ranks.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {Γ : ℝ → ℝ → Prop}

theorem scalar_eigen {M : Mat n} (hs : M.IsHermitian) (j : Fin (Fintype.card (Fin n)))
    {c : ℝ} (hm : M = c • (1 : Mat n)) : hs.eigenvalues₀ j = c := by
  have he (x : Vec n) : x ⬝ᵥ (M *ᵥ x) = c * (x ⬝ᵥ x) := by
    rw [hm,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  apply le_antisymm
  · obtain ⟨S,hS,h⟩ := (kHigh_iff_eigenvalue hs j).mpr (le_refl _)
    have hn : S ≠ ⊥ := fun h' => by rw [Submodule.finrank_eq_zero.mpr h'] at hS; omega
    obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (self_nonneg x)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
    exact le_of_mul_le_mul_right ((h x hx).trans (he x).le) hp
  · refine (kHigh_iff_eigenvalue hs j).mp ⟨⊤,?_,fun x _ => (he x).ge⟩
    rw [finrank_top,Module.finrank_pi]
    exact j.isLt

theorem raw_extremes {f : ℝ × ℝ → EReal}
    (h : ∀ r M : ℝ, (∃ u v, Tail Γ r u v ∧ (M:EReal) ≤ f (u,v)) ∧
        ∃ u v, Tail Γ r u v ∧ f (u,v) ≤ ((-M:ℝ):EReal)) :
    liminf f (cutFilter Γ) = ⊥ ∧ limsup f (cutFilter Γ) = ⊤ := by
  constructor
  · by_contra hn
    obtain ⟨c,_,hc⟩ := EReal.exists_between_coe_real (lt_of_le_of_ne bot_le (Ne.symm hn))
    obtain ⟨r,hr⟩ := cut_eventually.mp (eventually_lt_of_lt_liminf hc)
    obtain ⟨u,v,hu,hv⟩ := (h r (-c)).2
    rw [neg_neg] at hv
    exact (hr u v hu).not_ge hv
  · by_contra hn
    obtain ⟨c,hc,_⟩ := EReal.exists_between_coe_real (lt_of_le_of_ne le_top hn)
    obtain ⟨r,hr⟩ := cut_eventually.mp (eventually_lt_of_limsup_lt hc)
    obtain ⟨u,v,hu,hv⟩ := (h r c).1
    exact (hr u v hu).not_ge hv

def ScalarExcursions (Γ : ℝ → ℝ → Prop) (D : ℝ → Mat n) : Prop :=
  ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ t, D t = R t • (1 : Mat n)) ∧
    (∀ u v, mCut D u v = cut R u v • (1 : Mat n)) ∧
    ∀ r M : ℝ, (∃ u v, Tail Γ r u v ∧ M ≤ cut R u v) ∧
        ∃ u v, Tail Γ r u v ∧ cut R u v ≤ -M

theorem all_orders_extremes (_hn : 0 < n) (hΓ : Cofinal Γ) {ε : ℝ} (he : 0 < ε) :
    ∃ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      common D = ⊥ ∧ (∀ a b, ¬ Conjugate D a b) ∧ ScalarExcursions Γ D ∧
      ∃ q : EReal, ((-ε:ℝ) : EReal) < q ∧ q < 0 ∧
        ∀ j, canonicalLevel hd.continuous hs j = q ∧
          sampledLimit Γ j hd.continuous hs = ⊥ ∧
          limsup (spectralCut hd.continuous hs j) (cutFilter Γ) = ⊤ := by
  obtain ⟨θ,ht,h₁,h₂,h⟩ := scalar_extremes hΓ he
  let R := isoR 1 θ
  let D : ℝ → Mat n := fun t => R t • (1 : Mat n)
  have heq : prescribedSource (1 : Mat n) 0 θ = D := by
    funext t
    simp [prescribedSource,prescribedShape,D,R,isoR,isoQ,
      smul_smul,sq,add_smul]
  obtain ⟨hd,hs,hb⟩ := prescribed_regular (P := (1 : Mat n)) (Q := 0)
    (by simp [Matrix.IsSymm]) (by simp [Matrix.IsSymm]) ht
  rw [heq] at hd hs hb
  have ha := (whole_iff_disconjugate hd.continuous hs).mp ⟨_,hb⟩
  have hm (u v : ℝ) : mCut D u v = cut R u v • (1 : Mat n) := by
    unfold mCut cut D
    rw [intervalIntegral.integral_smul_const]
  have hz : common D = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    obtain ⟨u,v,_,hc⟩ := (h 1 1).1
    have hh := common_action hd.continuous hx u v
    rw [hm,Matrix.smul_mulVec,Matrix.one_mulVec] at hh
    exact (smul_eq_zero.mp hh).resolve_left (zero_lt_one.trans_le hc).ne'
  refine ⟨D,hd,hs,hz,ha,⟨R,isoR_smooth ht 1,fun _ => rfl,hm,h⟩,
    deficit (isoQ 1 θ),h₁,h₂,fun j => ?_⟩
  have hf : spectralCut hd.continuous hs j = fun p => (cut R p.1 p.2 : EReal) := by
    funext p
    exact congrArg (fun x : ℝ => (x : EReal)) (scalar_eigen (mCut_hermitian hd.continuous hs p.1 p.2) j
      (hm p.1 p.2))
  constructor
  · have hh : Tendsto (spectralCut hd.continuous hs j) (affineEnd ×ˢ affineEnd)
        (𝓝 (deficit (isoQ 1 θ))) := by
      rw [hf]
      exact (shear_free zero_lt_one ht).affine_limit
    exact hh.liminf_eq
  · apply raw_extremes (f := spectralCut hd.continuous hs j)
    rw [hf]
    intro r M
    simpa only [EReal.coe_le_coe_iff] using h r M

end Gravity.Parallel
