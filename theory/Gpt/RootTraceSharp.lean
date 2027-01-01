import Gpt.RootPlane
import Gpt.RootTracePrice
import Gpt.GravityMultiplicity

/-!
For any k below full dimension, even a nonpositive Ricci trace with
arbitrarily small global L¹ and L∞ norms buys no improvement whatsoever
in the sampling class for the k-th eigenvalue test. In the converse the
first n−1 directions can be chosen once for all pairs. -/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {ε : ℝ}

def PersistentlyHigh (Γ : ℝ → ℝ → Prop) (k : ℕ) (D : ℝ → Mat n) :=
  ∃ r c : ℝ, 0 < c ∧ ∀ u v, Tail Γ r u v → KHigh k c (mCut D u v)

theorem PersistentlyHigh.weak (h : PersistentlyHigh Γ k D) : KWeak Γ k D := by
  obtain ⟨r,c,hc,h⟩ := h
  intro d hd
  refine ⟨r,?_⟩
  intro u v huv
  obtain ⟨S,hS,hx⟩ := h u v huv
  exact ⟨S,hS,fun x he => (mul_le_mul_of_nonneg_right
    (by linarith : -d ≤ c) (self_nonneg x)).trans (hx x he)⟩

theorem shear_obstruction (hk : k < n) (hn : 1 < n) (he : 0 < ε)
    (hΓ : ∃ s, ClosedStrip (Tail Γ s)) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ TracePrice D ε ∧
      (∃ t, ∀ x : Fin n → ℝ, x ≠ 0 → D t *ᵥ x ≠ 0) ∧ PersistentlyHigh Γ k D ∧
      ∀ a b, ¬ Conjugate D a b := by
  let i : Fin n := ⟨0,by omega⟩
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  let p := ε/((n:ℝ)*(n-1))
  have hp : 0 < p := div_pos he (mul_pos (by linarith) (by linarith))
  obtain ⟨Δ,hc,hs,sub⟩ := Shear.cofinal_witness hΓ
  obtain ⟨f,hf,hi,hb,ha,hi2,hm⟩ := smooth_mask zero_lt_one (lt_min zero_lt_one hp) hs
  rw [one_mul] at ha
  have hh (t) : |f t| ≤ min 1 p := by simpa using hb t
  obtain ⟨t,ht⟩ := Shear.positive_somewhere hc hm
  have hm' : Mask Γ (isoR 1 f) := by
    obtain ⟨r,c,he',hh'⟩ := hm
    exact ⟨r,c,he',fun u v h => hh' u v ⟨sub u v h.1,h.2⟩⟩
  exact ⟨Shear.field i f,Shear.smooth i hf,Shear.symm i f,Shear.trace_price i hn hf hi hi2
    (fun t => (hh t).trans (min_le_left _ _)) (fun t => (hh t).trans (min_le_right _ _))
    (ha.trans_le (min_le_right _ _)),⟨t,Shear.nonsingular i hn hf ht⟩,
    Shear.high i hk hf hm',Shear.no_pair i hf⟩

theorem trivial_common {t : ℝ} (ht : ∀ x : Fin n → ℝ, x ≠ 0 → D t *ᵥ x ≠ 0) :
    finrank ℝ (common D) = 0 := by
  have hb : common D = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    have he : x = 0 := Classical.byContradiction fun h => ht x h (hx t)
    rw [he]
    exact Submodule.zero_mem _
  rw [hb]
  simp

theorem trace_price_iff (hk : 0 < k) (hkn : k < n) (he : 0 < ε) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      TracePrice D ε → KWeak Γ k D → finrank ℝ (common D) < k → Target D) ↔
      ∀ s, ¬ ClosedStrip (Tail Γ s) := by
  refine ⟨?_,fun h _ hD hs _ => multiplicity_focus h hD hs⟩
  intro h s hs
  obtain ⟨D,hd,hs,hb,⟨t,ht⟩,hp,hn⟩ :=
    shear_obstruction hkn (by omega) he ⟨s,hs⟩
  have hdim := trivial_common (D:=D) (t:=t) ht
  obtain ⟨a,b,hab⟩ := (h D hd.continuous hs hb hp.weak (by omega)).exists_pair
  exact hn a b hab

#print axioms shear_obstruction
#print axioms trace_price_iff
end Gravity.Parallel
