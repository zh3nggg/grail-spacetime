import Gpt.GravityAuditConformalSmall
import Gpt.GravityObservation

/-!
The contrast is already exact at finite phase, past the fixed slab.
No exceptional endpoints and no choice of extrapolating filter are
needed to see it in the curvature integrals.
-/
noncomputable section
namespace Gravity.Plane.Conformal
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {U ρ b : ℝ → ℝ} {n : ℕ} {d : ℝ} {D : ℝ → Mat n}

theorem Chart.observed (h : Chart U ρ b) (n : ℕ) : Observed (tide n b) := by
  obtain ⟨hd,hs,hb⟩ := tide_regular n h.smoothb
  exact (observed_iff _).mpr ⟨hd,hs,(whole_iff_disconjugate hd.continuous hs).mp ⟨_,hb⟩⟩

theorem Chart.exact_cut (h : Chart U ρ b) (hf : FixedOutside U ρ b)
    (n : ℕ) {r s : ℝ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    mCut (tide n b) r s = (-(∫ t, isoQ 1 b t)) • (1 : Mat n) := by
  have he : cut (isoQ 1 b) r s = ∫ t, isoQ 1 b t := by
    rw [cut,intervalIntegral.integral_of_le (by linarith : -r ≤ s)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hh : 1 < |t| := by
      by_contra! hle
      exact ht ⟨by linarith [(abs_le.mp hle).1],by linarith [(abs_le.mp hle).2]⟩
    simp [isoQ,(hf t hh).2.2]
  have hr' : 1 < |-r| := by rw [abs_neg]; linarith [le_abs_self r]
  have hs' : 1 < |s| := by linarith [le_abs_self s]
  have hw : cut (isoR 1 b) r s = -(∫ t, isoQ 1 b t) := by
    rw [(shear_free zero_lt_one h.smoothb).cut_formula,he,(hf _ hr').2.2,(hf _ hs').2.2]
    ring
  unfold mCut tide
  rw [intervalIntegral.integral_smul_const]
  exact congrArg (fun t : ℝ => t • (1 : Mat n)) hw

theorem observed_exact (h : Observed D)
    (hm : ∀ r s : ℝ, 2 ≤ r → 2 ≤ s → mCut D r s = d • (1 : Mat n)) :
    ∀ j, h.level j = (d:EReal) ∧
      ∀ r s : ℝ, 2 ≤ r → 2 ≤ s → h.read j (r,s) = (d:EReal) := by
  intro j
  have ht (r s : ℝ) (hr : 2 ≤ r) (hs : 2 ≤ s) : h.read j (r,s) = (d:EReal) :=
    congrArg (fun t : ℝ => (t:EReal)) (scalar_eigen
      (mCut_hermitian h.smooth.continuous h.symm r s) j (hm r s hr hs))
  refine ⟨?_,ht⟩
  have hf : ∀ᶠ t : ℝ in affineEnd, 2 ≤ t :=
    (eventually_ge_atTop _).filter_mono affineEnd_le_atTop
  have he : Tendsto (h.read j) (affineEnd ×ˢ affineEnd) (𝓝 (d:EReal)) := by
    apply tendsto_const_nhds.congr'
    exact eventually_prod_iff.mpr ⟨_,hf,_,hf,by intro r hr s hs; exact (ht r s hr hs).symm⟩
  exact he.liminf_eq

theorem observed_flat (n : ℕ) : Observed (0 : ℝ → Mat n) := by
  have h₀ : ∀ t, ((0 : ℝ → Mat n) t).IsSymm := fun _ => by simp [Matrix.IsSymm]
  exact (observed_iff _).mpr ⟨contDiff_const,h₀,
    (whole_iff_disconjugate (by exact continuous_const) h₀).mp ⟨_,flat_beam n⟩⟩

theorem flat_exact (n : ℕ) :
    ∀ j, (observed_flat n).level j = 0 ∧
      ∀ r s : ℝ, 2 ≤ r → 2 ≤ s → (observed_flat n).read j (r,s) = 0 := by
  simpa only [EReal.coe_zero] using observed_exact (d := 0) (observed_flat n)
    (fun _ _ _ _ => by simp [mCut])

theorem common_zero (h : Observed D) (hd : d ≠ 0)
    (hm : mCut D 2 2 = d • (1 : Mat n)) : common D = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have he := common_action h.smooth.continuous hx 2 2
  rw [hm,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  exact (smul_eq_zero.mp he).resolve_left hd

end Gravity.Plane.Conformal
