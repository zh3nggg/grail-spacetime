import Gpt.GravityRawLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Sequences

/-!
Every cofinal relation contains two alternating subsequences of
cutoffs on which a smooth scalar expansion takes opposite signs and
grows in magnitude. Substitution by the cube controls its squared
cost despite the growing heights.
-/
noncomputable section
namespace Gravity
open Filter MeasureTheory Set Function
open scoped Topology ContDiff

variable {Γ : ℝ → ℝ → Prop}

theorem escaping_range_closed {U : ℕ → ℝ} (h : Tendsto U atTop atTop) :
    IsClosed (range U) := by
  apply isClosed_range_of_not_tendsto
  intro t φ hφ ht
  obtain ⟨i,hi,hl⟩ := (((h.comp hφ.tendsto_atTop).eventually
    (eventually_ge_atTop (t+1))).and (ht.eventually (gt_mem_nhds (show t < t+1 by linarith)))).exists
  exact (not_lt.mpr hi) hl

theorem alternating_ends (hΓ : Cofinal Γ) :
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ A.Countable ∧ B.Countable ∧ Disjoint A B ∧
      ∀ r : ℝ, (∃ u v, Tail Γ r u v ∧ u^3 ∈ A) ∧ (∃ u v, Tail Γ r u v ∧ u^3 ∈ B) := by
  choose U V h using fun i : ℕ => hΓ i
  have hu : Tendsto U atTop atTop :=
    tendsto_atTop_mono (fun i => (h i).2.1) tendsto_natCast_atTop_atTop
  let W (i : ℕ) := (U i)^3
  have hw : Tendsto W atTop atTop := by
    rw [tendsto_atTop]
    intro r
    filter_upwards [hu.eventually (eventually_ge_atTop (max r 1))] with i hi
    obtain ⟨hl,hr⟩ := max_le_iff.mp hi
    have hh := one_le_pow₀ hr (n := 2)
    exact hl.trans (by unfold W; nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ U i by linarith)])
  obtain ⟨φ,hφ,h'⟩ := strictMono_subseq_of_tendsto_atTop hw
  let a (i : ℕ) := φ (2*i)
  let b (i : ℕ) := φ (2*i+1)
  have ha : StrictMono a := fun _ _ h => hφ (by omega)
  have hb : StrictMono b := fun _ _ h => hφ (by omega)
  refine ⟨range (W ∘ a),range (W ∘ b),escaping_range_closed (hw.comp ha.tendsto_atTop),
    escaping_range_closed (hw.comp hb.tendsto_atTop),countable_range _,countable_range _,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    have hh : 2*j+1 = 2*i := h'.injective hj
    omega
  · intro r
    obtain ⟨i,hi⟩ := exists_nat_ge r
    have hl (j : ℕ) (hj : i ≤ j) : Tail Γ r (U j) (V j) := by
      have hh := hi.trans (show (i:ℝ) ≤ j by exact_mod_cast hj)
      exact ⟨(h j).1,hh.trans (h j).2.1,hh.trans (h j).2.2⟩
    exact ⟨⟨U (a i),V (a i),hl _ (ha.id_le i),i,rfl⟩,⟨U (b i),V (b i),hl _ (hb.id_le i),i,rfl⟩⟩

theorem signed_selector (hΓ : Cofinal Γ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ Integrable (fun t => p t ^ 2) ∧ (∀ t, t ≤ 0 → p t = 0) ∧
      ∀ r : ℝ, 1 ≤ r →
        (∃ u v, Tail Γ r u v ∧ p (u^3) = 1) ∧ (∃ u v, Tail Γ r u v ∧ p (u^3) = -1) := by
  obtain ⟨A,B,hA,hB,ca,cb,hd,he⟩ := alternating_ends hΓ
  obtain ⟨p,hp,hi,hr,hz,ho⟩ := plateau (hA.union hB) (by rw [(ca.union cb).measure_zero]; simp)
  have hs : A ⊆ Bᶜ := fun _ h h' => Set.disjoint_left.mp hd h h'
  obtain ⟨g,hg,hgr,hgs,hgo⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hB.isOpen_compl hA hs
  let q t := p t * (2 * g t - 1)
  have hq : ContDiff ℝ ∞ q := hp.mul ((contDiff_const.mul hg).sub contDiff_const)
  refine ⟨q,hq,?_,fun t ht => by simp [q,hz t ht],?_⟩
  · refine hi.mono' (hq.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hh : g t ∈ Icc (0:ℝ) 1 := hgr (mem_range_self t)
    have hb : |2*g t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have hq' : ‖q t‖ ≤ p t := by
      unfold q
      rw [norm_mul,Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hr t).1]
      exact mul_le_of_le_one_right (hr t).1 hb
    rw [norm_pow,pow_two]
    exact (mul_le_of_le_one_right (norm_nonneg (q t)) (hq'.trans (hr t).2)).trans hq'
  · intro r hr
    obtain ⟨⟨u,v,hu,h⟩,⟨x,y,hx,h'⟩⟩ := he r
    have hg₀ : g (x^3) = 0 := by
      apply notMem_support.mp
      rw [hgs]
      exact fun he => he h'
    refine ⟨⟨u,v,hu,?_⟩,⟨x,y,hx,?_⟩⟩
    · norm_num [q,ho _ (Or.inl h) (one_le_pow₀ (hr.trans hu.2.1)),(hgo _).mp h]
    · simp [q,ho _ (Or.inr h') (one_le_pow₀ (hr.trans hx.2.1)),hg₀]

end Gravity
