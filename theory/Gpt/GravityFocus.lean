import Gpt.GravityBeamTest
import Gpt.GravityVertex
import Gpt.GravityConjugate

/-!
Sharp focusing for arbitrary affine endpoint relations, every
positive finite screen dimension, and continuous symmetric tidal
matrices. The segment may start at any sufficiently early vertex.
No global Riccati solution or no-caustics hypothesis is an input.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator ContDiff

def Universal (n : ℕ) (Γ : ℝ → ℝ → Prop) : Prop :=
  ∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
    SampledANCC Γ (ric D) → (∃ t, D t ≠ 0) → ∃ a b, Conjugate D a b

def FixedWindow (n : ℕ) (Γ : ℝ → ℝ → Prop) : Prop :=
  ∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
    SampledANCC Γ (ric D) → (∃ t, D t ≠ 0) →
    ∃ L : ℝ, 0 < L ∧ ∀ a, a < -L → ∃ s ∈ Icc (-L) L, Conjugate D a s

variable {n : ℕ} {Γ : ℝ → ℝ → Prop} {R : ℝ → ℝ}

theorem fixed_window (hn : 0 < n) (hΓ : ∀ s, ¬ ClosedStrip (Tail Γ s)) :
    FixedWindow n Γ := by
  intro D hD hsym hs hgen
  obtain ⟨L, hL, hr⟩ := finite_obstruction hn hD hΓ hs hgen
  refine ⟨L, hL, ?_⟩
  intro a ha
  obtain ⟨J, V, h⟩ := exists_vertex hD (by linarith : a ≤ L)
  have he : ∃ t ∈ Icc (-L) L, (J t).det = 0 := by
    by_contra! hreg
    exact hr L le_rfl _ (h.beam hsym ha.le le_rfl hreg)
  obtain ⟨t, ht, hzero⟩ := he
  exact ⟨t, ht, h.conjugate (ha.trans_le ht.1) ht.2 hzero⟩

theorem FixedWindow.universal (hf : FixedWindow n Γ) : Universal n Γ := by
  intro D hD hsym hs hgen
  obtain ⟨L, _, ht⟩ := hf D hD hsym hs hgen
  obtain ⟨t, _, he⟩ := ht (-L-1) (by linarith)
  exact ⟨_, t, he⟩

def isotropic (n : ℕ) (R : ℝ → ℝ) (s : ℝ) : Mat n := (R s / n) • (1 : Mat n)

theorem ric_isotropic (hn : 0 < n) (R : ℝ → ℝ) : ric (isotropic n R) = R := by
  funext t
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [ric, isotropic, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    div_mul_cancel₀ _ hm.ne']

theorem isotropic_no_conjugate (h : NoSegmentZeros (tidal n R)) :
    ∀ a b, ¬ Conjugate (isotropic n R) a b := by
  rintro a b ⟨hab, y, he, ha, hb, i, t, ht, hn⟩
  apply hn
  apply h (y i) a b hab _ (ha i) (hb i) t ht
  refine ⟨(he i).1, ?_⟩
  intro x hx
  obtain ⟨d, dd⟩ := (he i).2 x hx
  refine ⟨d, ?_⟩
  simpa only [isotropic, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    tidal, neg_div, neg_mul] using dd

theorem strip_counterexample (hn : 0 < n) (hs : ∃ s, ClosedStrip (Tail Γ s)) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧
      Mask Γ (ric D) ∧ (∃ t, D t ≠ 0) ∧ ∀ a b, ¬ Conjugate D a b := by
  have hm : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Mask Γ (isoR n θ) ∧ ∃ t, isoR n θ t ≠ 0 := by
    by_cases hc : Cofinal Γ
    · obtain ⟨θ, hd, _, _, _, _, he⟩ := smooth_mask hm zero_lt_one hs
      exact ⟨θ, hd, he, he.nonzero hc⟩
    · unfold Cofinal at hc
      push Not at hc
      obtain ⟨r, hr⟩ := hc
      refine ⟨fun _ => 1, contDiff_const,
        ⟨r, 1, zero_lt_one, fun u v huv => (hr u v huv).elim⟩, 0, ?_⟩
      simp [isoR, isoQ, hm.ne']
  obtain ⟨θ, hd, he, t, ht⟩ := hex
  refine ⟨isotropic n (isoR n θ), ((isoR_smooth hd n).div_const _).smul contDiff_const,
    ?_, ?_, ⟨t, ?_⟩, isotropic_no_conjugate ((scale_jacobi hm hd).no_segment_zeros
      (scale_pos _ _))⟩
  · intro s
    unfold IsSymm
    simp [isotropic]
  · rwa [ric_isotropic hn]
  · intro hz
    apply ht
    rw [← ric_isotropic hn (isoR n θ), ric, hz, trace_zero]

theorem universal_iff (hn : 0 < n) :
    Universal n Γ ↔ ∀ s, ¬ ClosedStrip (Tail Γ s) := by
  refine ⟨?_, fun h => (fixed_window hn h).universal⟩
  intro h s hs
  obtain ⟨D, hd, hsym, hm, hg, he⟩ := strip_counterexample hn ⟨s, hs⟩
  obtain ⟨a, b, hab⟩ := h D hd.continuous hsym hm.sampled hg
  exact he a b hab

theorem fixed_window_iff (hn : 0 < n) :
    FixedWindow n Γ ↔ ∀ s, ¬ ClosedStrip (Tail Γ s) :=
  ⟨fun h => (universal_iff hn).mp h.universal, fixed_window hn⟩

end Gravity.Parallel
