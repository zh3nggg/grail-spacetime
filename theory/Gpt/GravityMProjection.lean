import Gpt.GravityMatrixInt
import Gpt.GravityAuditSpectral
import Gpt.GravityBand

/-!
Two-sided spectral projection. The direction in the Rayleigh
quotient can be different for every pair, with no measurability
or coherence required. A nonnegative definite core may be retained.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a L d e u v p q : ℝ} {D B : ℝ → Mat n} {X Y : Mat n}

def Lower (e : ℝ) (M : Mat n) :=
  ∀ x : Fin n → ℝ, e * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)

theorem MatrixHigh.split (h : MatrixHigh (d+d) (X+Y)) :
    MatrixHigh d X ∨ MatrixHigh d Y := by
  obtain ⟨x, hn, hh⟩ := h
  rw [Matrix.add_mulVec, dotProduct_add] at hh
  by_cases he : d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (X *ᵥ x)
  · exact Or.inl ⟨x, hn, he⟩
  · exact Or.inr ⟨x, hn, by linarith⟩

theorem MatrixHigh.plus (h : MatrixHigh (d+d-e) X) (hy : Lower e Y) :
    MatrixHigh (d+d) (X+Y) := by
  obtain ⟨x, hn, hh⟩ := h
  refine ⟨x, hn, ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith [hy x]

theorem MatrixHigh.stable (hD : Continuous D)
    (h : MatrixHigh (4*d-e) (mCut D u v))
    (hp : p ∈ band (mLeft D) d u) (hq : q ∈ band (mRight D) d v) :
    MatrixHigh (d+d-e) (mCut D p q) := by
  obtain ⟨x, hn, hx⟩ := h
  refine ⟨x, hn, ?_⟩
  rw [mSplit hD, Matrix.add_mulVec, dotProduct_add] at hx ⊢
  linarith [form_stability hp x, form_stability hq x]

theorem Beam.matrix_projection (h : Beam L B D) (hD : Continuous D)
    (ha : 0 ≤ a) (ha' : a ≤ L) (hd : 0 < d) (he : Lower e (mEnergy B a)) :
    ∃ S T : Set ℝ,
      volume S ≤ ENNReal.ofReal ((n:ℝ) / d) ∧ volume T ≤ ENNReal.ofReal ((n:ℝ) / d) ∧
      ∀ p ∈ Icc a L, ∀ q ∈ Icc a L, MatrixHigh (d+d-e) (mCut D p q) →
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
  have hw := hh.plus he
  rw [← eq] at hw
  exact hw.split.imp (hss _ h₁) (htt _ h₂)

end Gravity.Parallel
