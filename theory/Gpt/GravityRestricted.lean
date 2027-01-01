import Gpt.GravitySpectralBase
import Gpt.GravityCone

/-!
Test directions can be restricted to a compact set of the Euclidean
unit sphere. Under disconjugacy the weak inequality is equivalent to
this set containing a common null direction. Arbitrary sampled pairs
and independently changing directions are allowed.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a L d e u v p q r : ℝ} {D B : ℝ → Mat n} {K : Set (Vec n)}
    {Γ : ℝ → ℝ → Prop}

def InCone (K : Set (Vec n)) (c : ℝ) (M : Mat n) :=
  ∃ x ∈ K, x ⬝ᵥ x = 1 ∧ c ≤ x ⬝ᵥ (M *ᵥ x)

def RestrictedWeak (Γ : ℝ → ℝ → Prop) (K : Set (Vec n)) (D : ℝ → Mat n) :=
  ∀ ε : ℝ, 0 < ε → ∃ r, ∀ u v, Tail Γ r u v → InCone K (-ε) (mCut D u v)

theorem InCone.stable (hD : Continuous D)
    (h : InCone K (4*d-e) (mCut D u v))
    (hp : p ∈ band (mLeft D) d u) (hq : q ∈ band (mRight D) d v) :
    InCone K (d+d-e) (mCut D p q) := by
  obtain ⟨x, hn, hu, hx⟩ := h
  refine ⟨x, hn, hu, ?_⟩
  rw [mSplit hD, Matrix.add_mulVec, dotProduct_add] at hx ⊢
  have h₁ := form_stability hp x
  have h₂ := form_stability hq x
  rw [hu] at h₁ h₂
  linarith

theorem Beam.restricted_projection (h : Beam L B D) (hD : Continuous D)
    (ha : 0 ≤ a) (ha' : a ≤ L) (hd : 0 < d) (he : ∀ x ∈ K, e ≤ x ⬝ᵥ (mEnergy B a *ᵥ x)) :
    ∃ S T : Set ℝ,
      volume S ≤ ENNReal.ofReal ((n:ℝ) / d) ∧ volume T ≤ ENNReal.ofReal ((n:ℝ) / d) ∧
      ∀ p ∈ Icc a L, ∀ q ∈ Icc a L, InCone K (d+d-e) (mCut D p q) →
        p ∈ S ∨ q ∈ T := by
  let F (t : ℝ) := B (-a-t)
  let G (t : ℝ) := -B (a+t)
  have hl : 0 ≤ L-a := by linarith
  have lf : ∀ t ∈ Icc 0 (L-a), -a-t ∈ Icc (-L) L :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have lg : ∀ t ∈ Icc 0 (L-a), a+t ∈ Icc (-L) L :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have cf : ContinuousOn F (Icc 0 (L-a)) :=
    h.cont.comp (continuous_const.sub continuous_id').continuousOn (fun t ht => lf t ht)
  have cg : ContinuousOn G (Icc 0 (L-a)) :=
    (h.cont.comp (continuous_const.add continuous_id').continuousOn (fun t ht => lg t ht)).neg
  obtain ⟨S, _, _, hS, hss⟩ := matrix_high_cover hl hd cf fun t ht => (h _ (lf t ht)).1
  obtain ⟨T, _, _, hT, htt⟩ := matrix_high_cover hl hd cg fun t ht => (h _ (lg t ht)).1.neg
  refine ⟨(fun t => t + -a) ⁻¹' S, (fun t => t + -a) ⁻¹' T, ?_, ?_, ?_⟩
  · rwa [measure_preimage_add_right]
  · rwa [measure_preimage_add_right]
  intro p hp q hq hh
  have h₁ : p + -a ∈ Icc 0 (L-a) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h₂ : q + -a ∈ Icc 0 (L-a) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have eq := h.mBudget hD ha h₁.1 h₂.1 (by linarith [hp.2]) (by linarith [hq.2])
  rw [show a + (p + -a) = p by ring, show a + (q + -a) = q by ring] at eq
  obtain ⟨x, hx, hu, hh⟩ := hh
  have hn : x ≠ 0 := fun hz => by simp [hz] at hu
  have hw : MatrixHigh (d+d) (mCut D p q + mEnergy B a) := by
    refine ⟨x, hn, ?_⟩
    rw [hu, Matrix.add_mulVec, dotProduct_add]
    linarith [he x hx]
  rw [← eq] at hw
  exact hw.split.imp (hss _ h₁) (htt _ h₂)

theorem restricted_strip (hD : Continuous D) (ha : 0 ≤ a) (hd : 0 < d)
    (hb : ∀ N : ℝ, ∃ L, N ≤ L ∧ ∃ B, Beam L B D ∧ ∀ x ∈ K, e ≤ x ⬝ᵥ (mEnergy B a *ᵥ x))
    (hr : ∀ u v, Tail Γ r u v → InCone K (4*d-e) (mCut D u v)) :
    ClosedStrip (Tail Γ (max r (a+1))) := by
  have hc : ∀ N : ℝ, ∃ S T : Set ℝ,
      volume S ≤ ENNReal.ofReal ((n:ℝ) / d) ∧ volume T ≤ ENNReal.ofReal ((n:ℝ) / d) ∧
      ∀ p ∈ Icc a N, ∀ q ∈ Icc a N, InCone K (d+d-e) (mCut D p q) →
        p ∈ S ∨ q ∈ T := by
    intro N
    obtain ⟨L, hL, B, ho, he⟩ := hb (max a N)
    obtain ⟨ha', hk⟩ := max_le_iff.mp hL
    obtain ⟨S, T, hS, hT, hs⟩ := ho.restricted_projection hD ha ha' hd he
    exact ⟨S, T, hS, hT, fun p hp q hq =>
      hs p (Icc_subset_Icc_right hk hp) q (Icc_subset_Icc_right hk hq)⟩
  choose S T hS hT hs using hc
  have hbar : ∀ u v, Tail Γ (max r (a+1)) u v → ∀ᶠ N : ℝ in atTop,
      ∀ p ∈ band (mLeft D) d u, ∀ q ∈ band (mRight D) d v, p ∈ S N ∨ q ∈ T N := by
    rintro u v ⟨huv, hu, hv⟩
    obtain ⟨ru, au⟩ := max_le_iff.mp hu
    obtain ⟨rv, av⟩ := max_le_iff.mp hv
    have hh := hr u v ⟨huv, ru, rv⟩
    filter_upwards [eventually_ge_atTop (u+1), eventually_ge_atTop (v+1)] with N hku hkv
    intro p hp q hq
    obtain ⟨p1, p2⟩ := abs_lt.mp hp.1
    obtain ⟨q1, q2⟩ := abs_lt.mp hq.1
    exact hs N p ⟨by linarith, by linarith⟩ q ⟨by linarith, by linarith⟩
      (InCone.stable hD hh hp hq)
  obtain ⟨X, Y, hx, hy, hx', hy', he⟩ := glue_rectangles
    (band_neighborhoods (mLeft_cont hD) hd) (band_neighborhoods (mRight_cont hD) hd)
    (Eventually.of_forall hS) (Eventually.of_forall hT) hbar
  exact ⟨X, Y, hx, hy, (lt_of_le_of_lt hx' ENNReal.ofReal_lt_top).ne,
    (lt_of_le_of_lt hy' ENNReal.ofReal_lt_top).ne, he⟩

theorem restricted_focus (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (hc : IsCompact K)
    (hw : RestrictedWeak Γ K D) (hk : ∀ x ∈ K, x ∉ common D) : Target D := by
  apply target_of_not_long hD hs
  intro hl
  obtain ⟨a, e, ha, he, hb⟩ := compact_charged hD hc hk
  obtain ⟨r, hr⟩ := hw (e/2) (by linarith)
  have hh : ∀ M : ℝ, ∃ L, M ≤ L ∧ ∃ B, Beam L B D ∧
      ∀ x ∈ K, e ≤ x ⬝ᵥ (mEnergy B a *ᵥ x) := by
    intro M
    obtain ⟨L, hL, B, ho⟩ := hl (max M (a+1))
    obtain ⟨h₁, ht⟩ := max_le_iff.mp hL
    exact ⟨L, h₁, B, ho, hb L ht B ho⟩
  apply hΓ (max r (a+1))
  refine restricted_strip hD ha.le (show 0 < e/8 by linarith) hh ?_
  rwa [show 4*(e/8)-e = -(e/2) by ring]

theorem common_integral (hD : Continuous D) {x : Vec n} (hx : x ∈ common D) (u v : ℝ) :
    x ⬝ᵥ (mCut D u v *ᵥ x) = 0 := by
  have he := (formLin x).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (hD.intervalIntegrable (-u) v)
  change (∫ t in -u..v, x ⬝ᵥ (D t *ᵥ x)) = x ⬝ᵥ (mCut D u v *ᵥ x) at he
  change ∀ t, D t *ᵥ x = 0 at hx
  rw [← he]
  simp [hx]

theorem restricted_iff (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r))
    (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hc : IsCompact K) :
    RestrictedWeak Γ K D ↔ ∃ x ∈ K, x ⬝ᵥ x = 1 ∧ x ∈ common D := by
  constructor
  · intro hw
    by_contra! h
    let W := K ∩ {x | x ⬝ᵥ x = (1:ℝ)}
    have hc' : IsCompact W :=
      hc.inter_right (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const)
    have hw' : RestrictedWeak Γ W D := by
      intro ε hε
      obtain ⟨r, hh⟩ := hw ε hε
      refine ⟨r, ?_⟩
      intro u v huv
      obtain ⟨x, hx, he, ht⟩ := hh u v huv
      exact ⟨x, ⟨hx, he⟩, he, ht⟩
    obtain ⟨a,b,hab⟩ :=
      (restricted_focus hΓ hD hs hc' hw' (fun x hx => h x hx.1 hx.2)).exists_pair
    exact ha a b hab
  · rintro ⟨x, hx, hu, hk⟩ ε hε
    exact ⟨0, fun u v _ => ⟨x, hx, hu, (neg_nonpos.mpr hε.le).trans_eq
      (common_integral hD hk u v).symm⟩⟩

end Gravity.Parallel
