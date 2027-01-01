import Gpt.RootTraceSharp

/-!
Expose the single sample-independent hyperplane in the small-trace
countermodel. The distinguished axis can be prescribed in advance.
The larger cofinal relation ensures genuinely sampled pairs exist
even when the originally prescribed relation has an empty tail.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {Γ : ℝ → ℝ → Prop} {D : ℝ → Mat n} {ε u v : ℝ}

namespace Shear
variable (i : Fin n) {f : ℝ → ℝ}

theorem axis_codim : finrank ℝ (LinearMap.ker (ev i)) = n - 1 := by
  have he : LinearMap.range (ev i) = ⊤ := LinearMap.range_eq_top.mpr fun b =>
    ⟨fun _ => b,rfl⟩
  have h := (ev i).finrank_range_add_finrank_ker
  rw [he,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at h
  omega

theorem cut_component (hf : ContDiff ℝ ∞ f) (j : Fin n) (x : Vec n) (u v : ℝ) :
    (mCut (field i f) u v *ᵥ x) j = cut (isoR 1 (row i j f)) u v * x j := by
  have he := (action x j).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    ((smooth i hf).continuous.intervalIntegrable (-u) v)
  change (∫ t in -u..v, (field i f t *ᵥ x) j) = (mCut (field i f) u v *ᵥ x) j at he
  rw [← he]
  simp_rw [component, intervalIntegral.integral_mul_const]
  rfl

theorem negative_axis (hn : 1 < n) (hf : ContDiff ℝ ∞ f) (huv : -u ≤ v) :
    cut (isoR 1 (scaled n f)) u v ≤ (1-(n:ℝ)) * cut (isoR 1 f) u v := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  change cut (isoR 1 (scaled n f)) u v ≤ weight n * cut (isoR 1 f) u v
  unfold cut
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on huv
    ((isoR_smooth (scaled_smooth n hf) 1).continuous.intervalIntegrable _ _)
    (((isoR_smooth hf 1).continuous.const_mul (weight n)).intervalIntegrable _ _)
  intro t _
  rw [scaled_eq hf]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn'.le) (Nat.cast_nonneg _)) (sq_nonneg _))

end Shear

/-- One fixed hyperplane, one fixed complementary axis, and one uniform
strict gap. Only the two scalar eigenvalues may depend on the pair. -/
def FixedPlaneSplit (Γ : ℝ → ℝ → Prop) (i : Fin n) (D : ℝ → Mat n) : Prop :=
  ∃ r c : ℝ, 0 < c ∧ ∀ u v, Tail Γ r u v →
    ∃ p q : ℝ, c ≤ p ∧ q ≤ (1-(n:ℝ))*p ∧
      (∀ x ∈ LinearMap.ker (Shear.ev i), mCut D u v *ᵥ x = p • x) ∧
      mCut D u v *ᵥ Pi.single i (1:ℝ) = q • Pi.single i (1:ℝ)

theorem Shear.fixed_split (i : Fin n) {f : ℝ → ℝ} (hn : 1 < n)
    (hf : ContDiff ℝ ∞ f) (hm : Mask Γ (isoR 1 f)) : FixedPlaneSplit Γ i (Shear.field i f) := by
  obtain ⟨r,c,hc,h⟩ := hm
  refine ⟨max r 0,c,hc,?_⟩
  rintro u v ⟨huv,hu,hv⟩
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
  refine ⟨_,_,h u v ⟨huv,hu,hv⟩,Shear.negative_axis hn hf (by linarith : -u ≤ v),?_,?_⟩
  · intro x hx
    change x i = 0 at hx
    ext j
    rw [Shear.cut_component i hf]
    by_cases hj : j = i
    · subst j
      simp [hx]
    · simp [Shear.row,hj]
  · ext j
    rw [Shear.cut_component i hf]
    by_cases hj : j = i
    · subst j
      simp [Shear.row]
    · simp [hj]

theorem FixedPlaneSplit.mono {i : Fin n} {Δ : ℝ → ℝ → Prop} (h : FixedPlaneSplit Δ i D)
    (hs : ∀ u v, Γ u v → Δ u v) : FixedPlaneSplit Γ i D := by
  obtain ⟨r,c,hc,h⟩ := h
  exact ⟨r,c,hc,fun u v h' => h u v ⟨hs u v h'.1,h'.2⟩⟩

theorem FixedPlaneSplit.all_ranks {i : Fin n} (h : FixedPlaneSplit Γ i D) :
    ∃ r c : ℝ, 0 < c ∧ ∀ u v, Tail Γ r u v → ∀ k : ℕ, k < n → KHigh k c (mCut D u v) := by
  obtain ⟨r,c,hc,h⟩ := h
  refine ⟨r,c,hc,?_⟩
  intro u v huv k hk
  obtain ⟨p,_,hp,_,hh,_⟩ := h u v huv
  refine ⟨_,Shear.dim_ker i hk,?_⟩
  intro x hx
  rw [hh x hx,dotProduct_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hp (self_nonneg x)

/-- A single field realizes the split for all ranks below n, on a cofinal
extension of the prescribed relation. The particular axis is an input. -/
theorem fixed_plane_obstruction (i : Fin n) (hn : 1 < n) (he : 0 < ε)
    (hΓ : ∃ s, ClosedStrip (Tail Γ s)) :
    ∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ TracePrice D ε ∧
      (∃ t, ∀ x : Vec n, x ≠ 0 → D t *ᵥ x ≠ 0) ∧ (∀ a b, ¬ Conjugate D a b) ∧
      ∃ Δ, Cofinal Δ ∧ (∀ u v, Γ u v → Δ u v) ∧ FixedPlaneSplit Δ i D := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  let p := ε/((n:ℝ)*(n-1))
  have hp : 0 < p := div_pos he (mul_pos (by linarith) (by linarith))
  obtain ⟨Δ,hc,hs,sub⟩ := Shear.cofinal_witness hΓ
  obtain ⟨f,hf,hi,hb,ha,hi2,hm⟩ := smooth_mask zero_lt_one (lt_min zero_lt_one hp) hs
  rw [one_mul] at ha
  have hh (t) : |f t| ≤ min 1 p := by simpa using hb t
  obtain ⟨t,ht⟩ := Shear.positive_somewhere hc hm
  exact ⟨Shear.field i f,Shear.smooth i hf,Shear.symm i f,Shear.trace_price i hn hf hi hi2
    (fun t => (hh t).trans (min_le_left _ _)) (fun t => (hh t).trans (min_le_right _ _))
    (ha.trans_le (min_le_right _ _)),⟨t,Shear.nonsingular i hn hf ht⟩,
    Shear.no_pair i hf,Δ,hc,sub,Shear.fixed_split i hn hf hm⟩

theorem fixed_plane_iff (i : Fin n) (hn : 1 < n) (he : 0 < ε) :
    (∃ D : ℝ → Mat n, ContDiff ℝ ∞ D ∧ (∀ t, (D t).IsSymm) ∧ TracePrice D ε ∧
      (∃ t, ∀ x : Vec n, x ≠ 0 → D t *ᵥ x ≠ 0) ∧ (∀ a b, ¬ Conjugate D a b) ∧
      FixedPlaneSplit Γ i D) ↔ ∃ s, ClosedStrip (Tail Γ s) := by
  constructor
  · rintro ⟨D,hd,hs,_,⟨t,ht⟩,ha,hf⟩
    by_contra! h
    obtain ⟨r,c,hc,hg⟩ := hf.all_ranks
    have hh : PersistentlyHigh Γ 1 D := ⟨r,c,hc,fun u v hu => hg u v hu 1 hn⟩
    have he := (multiplicity_iff h hd.continuous hs ha).mp hh.weak
    rw [trivial_common (D := D) (t := t) ht] at he
    omega
  · intro h
    obtain ⟨D,hd,hs,hp,hg,ha,Δ,_,hsub,hf⟩ := fixed_plane_obstruction i hn he h
    exact ⟨D,hd,hs,hp,hg,ha,hf.mono hsub⟩

end Gravity.Parallel
