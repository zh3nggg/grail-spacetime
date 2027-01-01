import Gpt.GravityEnergyPlane

/-!
A fixed plane on which every central energy is bounded has uniformly
small endpoint terms off closed sets of finite length. An arbitrary
linear projection suffices. No eigenvector selection is used here.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {S : Plane n} {c d : ℝ}

theorem WholeBeam.component_ends (h : WholeBeam B D) (x : Vec n) {C : ℝ}
    (hb : ∀ a ≥ 0, cost (directional B x) a ≤ C) (i : Fin n) :
    Tendsto (fun u => (B (-u) *ᵥ x) i) affineEnd (𝓝 0) ∧
    Tendsto (fun v => (B v *ᵥ x) i) affineEnd (𝓝 0) := by
  have hc : Continuous (directional B x) := formAlong_cont (h.cont.mul h.cont) x
  have hf : Continuous (fun t => (B t *ᵥ x) i) :=
    (action x i).continuous_of_finiteDimensional.comp h.cont
  have hn : ∀ t, 0 ≤ directional B x t := fun t => by
    rw [directional_eq (h t).1]
    exact self_nonneg _
  have ht : ∀ t, (B t *ᵥ x) i ^ 2 ≤ 1 * directional B x t := fun t => by
    rw [one_mul, directional_eq (h t).1, sq]
    exact (le_abs_self _).trans (pair_le_self _ i i)
  constructor
  · apply tendsto_affineEnd (C := C) one_pos (hc.comp continuous_neg)
      (hf.comp continuous_neg) (fun u _ => ht (-u)) (fun u _ => hn (-u))
    intro L hl
    simp only [Function.comp_def, intervalIntegral.integral_comp_neg, neg_zero]
    exact (subcost hc hn le_rfl (by linarith) hl).trans (hb L hl)
  · apply tendsto_affineEnd (C := C) one_pos hc hf (fun t _ => ht t) (fun t _ => hn t)
    intro L hl
    exact (subcost hc hn (by linarith) hl le_rfl).trans (hb L hl)

theorem amplitude_zero {F : ℝ → Mat n}
    (he : ∀ i j, Tendsto (fun t => F t i j) affineEnd (𝓝 0)) :
    Tendsto (fun t => amplitude (F t)) affineEnd (𝓝 0) := by
  have hh : Tendsto (fun t => ∑ i, ∑ j, |F t i j|) affineEnd
      (𝓝 (∑ _i : Fin n, ∑ _j : Fin n, |(0:ℝ)|)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (he i j).abs
  simpa only [abs_zero, Finset.sum_const_zero, amplitude] using hh

theorem WholeBeam.plane_ends (h : WholeBeam B D) (hd : 0 < d)
    (hb : ∀ a ≥ 0, ∀ x ∈ S, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-mEnergy B a) *ᵥ x)) :
    ∀ᶠ p : ℝ × ℝ in affineEnd ×ˢ affineEnd, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      ∀ x ∈ S, -(d+d) * (x ⬝ᵥ x) ≤ formAlong B x (-p.1) - formAlong B x p.2 := by
  obtain ⟨P,he,hm⟩ := plane_projection S
  have hv : ∀ i j, Tendsto (fun u => (B (-u) * P) i j) affineEnd (𝓝 0) ∧
      Tendsto (fun v => (B v * P) i j) affineEnd (𝓝 0) := by
    intro i j
    apply h.component_ends (P.col j) (C := -(c * (P.col j ⬝ᵥ P.col j))) _ i
    intro a ha
    rw [(h.beam a).directional_integral ha le_rfl]
    have hh := hb a ha _ (hm j)
    rw [Matrix.neg_mulVec, dotProduct_neg] at hh
    linarith
  have hu := amplitude_zero (F := fun u => B (-u) * P) (fun i j => (hv i j).1)
  have hv' := amplitude_zero (F := fun v => B v * P) (fun i j => (hv i j).2)
  have ea := (eventually_ge_atTop (0:ℝ)).filter_mono affineEnd_le_atTop
  refine eventually_prod_iff.mpr ⟨_,ea.and (hu.eventually (gt_mem_nhds hd)),
    _,ea.and (hv'.eventually (gt_mem_nhds hd)),?_⟩
  intro u hu' v hv''
  refine ⟨hu'.1,hv''.1,?_⟩
  intro x hx
  have ha (t : ℝ) (ht : amplitude (B t * P) < d) :
      |formAlong B x t| ≤ d * (x ⬝ᵥ x) := by
    have hh := form_bound (B t * P) x
    rw [← Matrix.mulVec_mulVec, he x hx] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right ht.le (self_nonneg x))
  have hl := (abs_le.mp (ha (-u) hu'.2)).1
  have hr := (abs_le.mp (ha v hv''.2)).2
  linarith

theorem WholeBeam.uniform_lower (h : WholeBeam B D) (hD : Continuous D) (hd : 0 < d)
    (hb : ∀ a ≥ 0, ∀ x ∈ S, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-mEnergy B a) *ᵥ x)) :
    ∀ᶠ p : ℝ × ℝ in affineEnd ×ˢ affineEnd, ∀ x ∈ S,
      (c-(d+d)) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (mCut D p.1 p.2 *ᵥ x) := by
  filter_upwards [h.plane_ends hd hb] with p hp
  intro x hx
  let a := max p.1 p.2
  have ha : 0 ≤ a := hp.1.trans (le_max_left _ _)
  have ho := h.optical hD x
  have hh := hb a ha x hx
  rw [Matrix.neg_mulVec,dotProduct_neg, ← (h.beam a).directional_integral ha le_rfl] at hh
  have he : cut (directional B x) p.1 p.2 ≤ cost (directional B x) a :=
    subcost ho.bulk ho.nonneg (neg_le_neg (le_max_left _ _))
      (by linarith [hp.1,hp.2.1]) (le_max_right _ _)
  rw [← formAlong_integral hD, ho.cut_formula]
  linarith [hp.2.2 x hx]

end Gravity.Parallel
