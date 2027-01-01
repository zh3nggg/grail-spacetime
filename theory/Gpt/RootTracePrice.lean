import Gpt.RootShear

/-! The trace can be nonpositive, smooth, and as small as desired
simultaneously in L¹ and L∞ on the entire real line. -/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

def TracePrice {n : ℕ} (D : ℝ → Mat n) (ε : ℝ) :=
  Integrable (ric D) ∧ (∀ t, -ε ≤ ric D t ∧ ric D t ≤ 0) ∧
    (∫ t, |ric D t|) < ε

namespace Shear
variable {n : ℕ} {f : ℝ → ℝ} {Γ : ℝ → ℝ → Prop} {ε : ℝ}

theorem trace_price (i : Fin n) (hn : 1 < n)
    (hf : ContDiff ℝ ∞ f) (hi : Integrable f) (hi2 : Integrable (isoQ 1 f))
    (hb : ∀ t, |f t| ≤ 1) (hs : ∀ t, |f t| ≤ ε/((n:ℝ)*(n-1)))
    (ha : (∫ t, ‖f t‖) < ε/((n:ℝ)*(n-1))) : TracePrice (field i f) ε := by
  let A : ℝ := n*(n-1:ℝ)
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < A := mul_pos (by linarith) (by linarith)
  have e : ric (field i f) = fun t => -A * isoQ 1 f t := by
    funext t
    rw [ric_eq i hf,isoQ,div_one]
  have hnn (t : ℝ) : ric (field i f) t ≤ 0 := by
    rw [ric_eq i hf]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (sq_nonneg _)
  have bound (t : ℝ) : |ric (field i f) t| ≤ A * ‖f t‖ := by
    rw [abs_of_nonpos (hnn t),ric_eq i hf,neg_mul,neg_neg,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    rw [← sq_abs]
    rw [sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb t)
  have hr : Integrable (ric (field i f)) := e.symm ▸ hi2.const_mul _
  refine ⟨hr,fun t => ⟨?_,hnn t⟩,?_⟩
  · have hh := bound t
    rw [abs_of_nonpos (hnn t),Real.norm_eq_abs] at hh
    have := (le_div_iff₀ hp).mp (hs t)
    linarith
  · apply lt_of_le_of_lt (integral_mono hr.abs (hi.norm.const_mul A) bound)
    rw [integral_const_mul,mul_comm]
    exact (lt_div_iff₀ hp).mp ha

theorem cofinal_witness (hΓ : ∃ r, ClosedStrip (Tail Γ r)) :
    ∃ Δ, Cofinal Δ ∧ (∃ r, ClosedStrip (Tail Δ r)) ∧ ∀ u v, Γ u v → Δ u v := by
  obtain ⟨r,A,B,hA,hB,a,b,h⟩ := hΓ
  obtain ⟨X,Y,hX,hY,x,y,g⟩ := dyadicBoxes_closedStrip
  refine ⟨fun u v => Γ u v ∨ dyadicBoxes u v,?_,⟨r,A ∪ X,B ∪ Y,hA.union hX,hB.union hY,
    measure_union_ne_top a x, measure_union_ne_top b y,?_⟩,fun _ _ => Or.inl⟩
  · intro s
    obtain ⟨u,v,hh,hu,hv⟩ := dyadicBoxes_cofinal s
    exact ⟨u,v,Or.inr hh,hu,hv⟩
  · rintro u v ⟨hh|hh,hu,hv⟩
    · exact (h u v ⟨hh,hu,hv⟩).imp Or.inl Or.inl
    · exact (g u v hh).imp Or.inr Or.inr

theorem positive_somewhere {R : ℝ → ℝ} (hc : Cofinal Γ) (h : Mask Γ R) : ∃ t, 0 < R t := by
  obtain ⟨s,d,hd,hs⟩ := h
  obtain ⟨u,v,h,hu,hv⟩ := hc (max s 0)
  obtain ⟨hus,hu⟩ := max_le_iff.mp hu
  obtain ⟨hvs,hv⟩ := max_le_iff.mp hv
  have hpos := hd.trans_le (hs u v ⟨h,hus,hvs⟩)
  by_contra! hneg
  have hnn := intervalIntegral.integral_nonneg (μ:=volume) (show -u ≤ v by linarith)
    (f:=fun t => -R t) (fun x _ => neg_nonneg.mpr (hneg x))
  rw [intervalIntegral.integral_neg] at hnn
  exact hpos.not_ge (neg_nonneg.mp hnn)

#print axioms trace_price
#print axioms cofinal_witness
#print axioms positive_somewhere
end Shear
end Gravity.Parallel
