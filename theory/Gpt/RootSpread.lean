import Gpt.GravityAuditWidths

/-!
Sharp truncations under weak control of negative increments.
The bounds are imposed only in the two tails. Their constants can
differ and refer to signed curvature integrals in affine time.
-/

noncomputable section
namespace Gravity
open MeasureTheory Set

def TailLoss (R : ℝ → ℝ) (L P : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ ∃ r : ℝ, ∀ u : ℝ, r < u →
    ∀ x ∈ Icc u (u+d),
      -L-η ≤ (∫ t in (-x)..(-u), R t) ∧ -P-η ≤ (∫ t in u..x, R t)

def ShortLower (R : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
    ∀ a b : ℝ, a ≤ b → b-a ≤ d → -η ≤ (∫ t in a..b, R t)

variable {m L P : ℝ} {θ Q R : ℝ → ℝ}

theorem ShortLower.tails (hh : ShortLower R) : TailLoss R 0 0 := by
  intro η hη
  obtain ⟨d,hd,H⟩ := hh η hη
  refine ⟨d,hd,0,fun u _ x hx => ?_⟩
  rcases hx with ⟨hl,hu⟩
  simp only [neg_zero,zero_sub]
  exact ⟨H (-x) (-u) (by linarith) (by linarith), H u x hl (by linarith)⟩

theorem ShortLower.of_bound (hR : Continuous R) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ t, -C ≤ R t) : ShortLower R := by
  intro η hη
  refine ⟨η/(C+1),by positivity,?_⟩
  intro a b hab hd
  have hi := intervalIntegral.integral_mono_on hab
    ((continuous_const (y := -C)).intervalIntegrable a b (μ := volume))
    (hR.intervalIntegrable a b) (fun t _ => hb t)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hh := (le_div_iff₀ (by linarith : 0<C+1)).mp hd
  linarith

theorem TailLoss.spread (h : TailLoss R L P) (hR : Continuous R)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∃ r : ℝ, ∀ u v : ℝ, r < u → r < v →
      ∀ x ∈ Icc u (u+d), ∀ y ∈ Icc v (v+d),
        cut R u v - L - P - η ≤ cut R x y := by
  obtain ⟨d,hd,r,H⟩ := h (η/2) (by linarith)
  refine ⟨d,hd,r,?_⟩
  intro u v hu hv x hx y hy
  have h₁ := (H u hu x hx).1
  have h₂ := (H v hv y hy).2
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    (hR.intervalIntegrable (-x) (-u) (μ:=volume)) (hR.intervalIntegrable (-u) v)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals
    (hR.intervalIntegrable (-x) v (μ:=volume)) (hR.intervalIntegrable v y)
  unfold cut
  linarith

theorem FarPairs.uniform_of_tail_lower (h : FarPairs R) (hR : Continuous R)
    (hs : TailLoss R 0 0) : UniformWidth R := by
  intro ε hε
  obtain ⟨d,hd,s,H⟩ := hs.spread hR (show 0<ε/2 by linarith)
  refine ⟨d,hd,fun r => ?_⟩
  obtain ⟨u,v,hu,hv,hp⟩ := h (ε/2) (by linarith) (max s r)
  obtain ⟨hu₁,hu₂⟩ := max_lt_iff.mp hu
  obtain ⟨hv₁,hv₂⟩ := max_lt_iff.mp hv
  exact ⟨u,v,hu₂,hv₂,fun x hx y hy => by linarith [H u v hu₁ hv₁ x hx y hy]⟩

theorem Mask.dyadic_unbounded_below (h : Mask dyadicBoxes R) (ho : Optical m θ Q R)
    (c : ℝ) : ∃ t, R t < c := by
  by_contra! hbound
  have hh := ShortLower.of_bound ho.ric (le_max_right (-c) 0)
    (fun t => le_trans (by linarith [le_max_left (-c) 0] : -max (-c) 0 ≤ c) (hbound t))
  exact h.dyadic_not_uniform ho
    (h.dyadic_variableWidth.farPairs.uniform_of_tail_lower ho.ric hh.tails)

#print axioms FarPairs.uniform_of_tail_lower
#print axioms Mask.dyadic_unbounded_below
end Gravity
