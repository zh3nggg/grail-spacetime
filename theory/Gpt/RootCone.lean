import Gpt.RootRayleigh
import Gpt.GravityMultiplicity

/-!
Sample dilation preserves the witnessing direction. Without a common
target window all high readings from a compact set avoiding the common
kernel lie in a bounded-multiplicity summable family of windows.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C : ℝ}
variable {K : Set (Vec n)} {c d u v x y : ℝ} {W : ℝ → ℝ}

theorem InCone.extend (hh : InCone K c (mCut D u v))
    (hD : Continuous D) (hw : Continuous W) (hlo : ∀ t, Lower (-W t) (D t))
    (hu : reach (fun t => W (-t)) d u x) (hv : reach W d v y) :
    InCone K (c-2*d) (mCut D x y) := by
  obtain ⟨z,hz,h1,h⟩ := hh
  let F : ℝ → ℝ := fun t => z ⬝ᵥ (D t *ᵥ z)
  have hc : Continuous F := (formLin z).continuous_of_finiteDimensional.comp hD
  have he (a b : ℝ) : cut F a b = z ⬝ᵥ (mCut D a b *ᵥ z) :=
    (formLin z).toContinuousLinearMap.intervalIntegral_comp_comm (μ:=volume)
      (hD.intervalIntegrable (-a) b)
  have hf (t) : -W t ≤ F t := by simpa only [h1,mul_one] using hlo t z
  refine ⟨z,hz,h1,?_⟩
  have hm := extend_integral hc hw hf hu hv
  rw [he,he] at hm
  linarith

theorem exceptional_of_not_target (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ¬ Target D) {K : Set (Vec n)} (hc : IsCompact K)
    (hk : ∀ x ∈ K, x ∉ common D) :
    ∃ r d : ℝ, 0 < d ∧ ClosedStrip (Tail
      (fun u v => InCone K (-d) (mCut D u v)) r) := by
  have hl : Long D := by
    by_contra h'
    exact ha (target_of_not_long hD hs h')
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

theorem cone_thin (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ¬ Target D)
    (hu : DirectionBudget D C) (hc : IsCompact K) (hk : ∀ x ∈ K, x ∉ common D) :
    ∃ r d : ℝ, 0 < d ∧ ThinStrip (Tail
      (fun u v => InCone K (-d) (mCut D u v)) r) := by
  obtain ⟨r,d,hd,hh⟩ := exceptional_of_not_target hD hs ha hc hk
  let Γ' := fun u v => InCone K (-(d/2)) (mCut D u v)
  have hn : ∃ s, ThinStrip (Tail Γ' s) := by
    by_contra! h
    obtain ⟨W,hw,hn,uw,hlo⟩ := hu
    refine passes_to_closed (r:=0) (c:=d/8) (Δ:=fun u v => InCone K (-d) (mCut D u v))
      h (hw.comp continuous_neg) (fun _ => hn _) uw.flip hw hn uw (by linarith) ?_ r hh
    intro u v x y huv hx hy
    rw [show -d = -(d/2)-2*(2*(d/8)) by ring]
    exact InCone.extend huv.1 hD hw hlo hx hy
  obtain ⟨s,h⟩ := hn
  exact ⟨s,d/2,by linarith,h⟩

theorem restricted_L1 (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s)) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (hu : DirectionBudget D C)
    (hc : IsCompact K) (hw : RestrictedWeak Γ K D)
    (hk : ∀ x ∈ K, x ∉ common D) : Target D := by
  by_contra h
  obtain ⟨r,d,hd,I,J,g,g',hh⟩ := cone_thin hD hs h hu hc hk
  obtain ⟨s,he⟩ := hw d hd
  refine hΓ (max r s) ⟨I,J,g,g',?_⟩
  rintro u v ⟨h,hu,hv⟩
  obtain ⟨hur,hus⟩ := max_le_iff.mp hu
  obtain ⟨hvr,hvs⟩ := max_le_iff.mp hv
  exact hh u v ⟨he u v ⟨h,hus,hvs⟩,hur,hvr⟩

theorem ranks_L1 (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s)) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (hu : DirectionBudget D C)
    (hw : KWeak Γ k D) (hk : finrank ℝ (common D) < k) : Target D := by
  obtain ⟨S,hS⟩ := (common D).exists_isCompl
  apply restricted_L1 hΓ hD hs hu (compact_part S) (hw.restricted hS hk)
  intro x hx he
  have hz := Submodule.disjoint_def.mp hS.disjoint x he hx.1
  have hh := hx.2
  simp [hz] at hh

#print axioms cone_thin
#print axioms ranks_L1
end Gravity.Parallel
