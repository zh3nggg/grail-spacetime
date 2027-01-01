import Gpt.RootBuckets

/-!
A uniform local L¹ budget on negative curvature forces a uniform bound
on the number of short windows needed in each affine cell.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set

variable {m C : ℝ} {θ Q R : ℝ → ℝ} {Γ : ℝ → ℝ → Prop}

theorem UnitBudget.flip {F : ℝ → ℝ} (h : UnitBudget F C) :
    UnitBudget (fun t => F (-t)) C := by
  intro a b hab hl
  rw [intervalIntegral.integral_comp_neg]
  exact h (-b) (-a) (by linarith) (by linarith)

theorem Optical.right_down (h : Optical m θ Q R) (a : ℝ) :
    Downslope (credit a (fun x => -θ x) Q) (negative R) := by
  intro x y hxy
  have ha := h.split_cut a a x
  have hb := h.split_cut a a y
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (h.ric.intervalIntegrable (-a) x (μ:=volume)) (h.ric.intervalIntegrable x y)
  have he := intervalIntegral.integral_mono_on hxy
    (h.ric.neg.intervalIntegrable x y (μ:=volume))
    ((h.ric.neg.max (continuous_const (y:=(0:ℝ)))).intervalIntegrable x y)
    (fun t _ => le_max_left (-R t) 0)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at he
  unfold cut at ha hb
  unfold negative
  linarith

theorem Optical.left_down (h : Optical m θ Q R) (a : ℝ) :
    Downslope (credit a (fun x => θ (-x)) (fun x => Q (-x))) (fun t => negative R (-t)) := by
  intro x y hxy
  rw [intervalIntegral.integral_comp_neg]
  have ha := h.split_cut a x a
  have hb := h.split_cut a y a
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (h.ric.intervalIntegrable (-y) (-x) (μ:=volume)) (h.ric.intervalIntegrable (-x) a)
  have he := intervalIntegral.integral_mono_on (neg_le_neg hxy)
    (h.ric.neg.intervalIntegrable (-y) (-x) (μ:=volume))
    ((h.ric.neg.max (continuous_const (y:=(0:ℝ)))).intervalIntegrable (-y) (-x))
    (fun t _ => le_max_left (-R t) 0)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at he
  unfold cut at ha hb
  unfold negative
  linarith

theorem Optical.thin_exception (h : Optical m θ Q R) (hh : UnitBudget (negative R) C)
    (a b : ℝ) (hb : - cost Q a < b) :
    ThinStrip (fun u v => 0 ≤ u ∧ 0 ≤ v ∧ a ≤ u ∧ a ≤ v ∧ b ≤ cut R u v) := by
  let c := (b + cost Q a)/4
  have hc : 0 < c := by unfold c; linarith
  have hl := high_volume (h.expansion.comp continuous_neg) (h.bulk.comp continuous_neg)
    (fun x => h.nonneg (-x)) (fun x => h.trace (-x)) h.dim hc a
  have hr := high_volume h.expansion.neg h.bulk h.nonneg
    (fun x => by simpa using h.trace x) h.dim hc a
  have hn : Continuous (negative R) := h.ric.neg.max continuous_const
  obtain ⟨K,g,hg⟩ := bounded_grid
    ((h.expansion.comp continuous_neg).sub (primitive_cont (h.bulk.comp continuous_neg) a))
    (hn.comp continuous_neg) (fun t => le_max_right _ _) hh.flip (h.left_down a) hc
    (lt_of_le_of_lt hl ENNReal.ofReal_lt_top).ne
  obtain ⟨J,g',hg'⟩ := bounded_grid
    (h.expansion.neg.sub (primitive_cont h.bulk a))
    hn (fun t => le_max_right _ _) hh (h.right_down a) hc
    (lt_of_le_of_lt hr ENNReal.ofReal_lt_top).ne
  refine ⟨K,J,g,g',?_⟩
  rintro u v ⟨hu,hv,ha,hv',hi⟩
  rw [h.split_cut a] at hi
  by_cases hx : 2*c ≤ credit a (fun x => θ (-x)) (fun x => Q (-x)) u
  · exact Or.inl (hg u hu ha hx)
  · exact Or.inr (hg' v hv hv' (by
      change 2*c ≤ credit a (fun x => -θ x) Q v
      unfold c at hx ⊢
      linarith))

def DetectsL1 (m : ℝ) (Γ : ℝ → ℝ → Prop) : Prop :=
  ∀ θ Q R : ℝ → ℝ, Optical m θ Q R → (∃ C, UnitBudget (negative R) C) →
    ∀ a b r : ℝ, -cost Q a < b → ∃ u v, Tail Γ r u v ∧ cut R u v < b

theorem detectsL1_of_no_thin (hg : ∀ s, ¬ ThinStrip (Tail Γ s)) : DetectsL1 m Γ := by
  rintro θ Q R h ⟨C,hb⟩ a b r hr
  by_contra hn
  obtain ⟨K,J,g,g',hs⟩ := h.thin_exception hb a b hr
  refine hg (max 0 (max a r)) ⟨K,J,g,g',?_⟩
  rintro u v ⟨huv,hu,hv⟩
  obtain ⟨hu₀,hu⟩ := max_le_iff.mp hu
  obtain ⟨hv₀,hv⟩ := max_le_iff.mp hv
  obtain ⟨hua,hur⟩ := max_le_iff.mp hu
  obtain ⟨hva,hvr⟩ := max_le_iff.mp hv
  exact hs u v ⟨hu₀,hv₀,hua,hva,le_of_not_gt fun hlt => hn ⟨u,v,⟨huv,hur,hvr⟩,hlt⟩⟩

#print axioms detectsL1_of_no_thin
end Gravity
