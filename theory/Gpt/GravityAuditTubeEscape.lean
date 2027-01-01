import Gpt.GravityAuditTubeWidth

/-!
When an aperture fails the affine criterion, even nonlinear graphs
with a positive lower slope must exit. The cubic estimate is uniform
over the compact source slab. No symmetry of the aperture is used.
-/
noncomputable section
namespace Gravity.Tube
open Set

variable {W η : ℝ → ℝ} {M K δ R x : ℝ}

theorem Fast.exit (h : Fast η δ) (hc : Continuous η) (hd : 0 < δ)
    (hk : ∀ R ≥ 1, ∀ δ > 0, ∀ β : ℝ, K ≤ δ*R^3 → ¬ Fits W β δ R)
    (hr : 1 ≤ R) (hK : K ≤ δ*R^3) :
    ∃ z ∈ Icc (-R) R, W z ≤ |η z| := by
  by_contra! hne
  obtain ⟨β,hf⟩ := h.insert hc hd (zero_le_one.trans hr) hne
  exact hk _ hr _ hd β hK hf

private theorem close_bound {z : ℝ} (hz : z ∈ Icc (-R) R) (hr : 1 ≤ R)
    (hx : |x| ≤ 2) (hd : 0 < δ) :
    δ * |x-z|^3 ≤ 27 * (δ*R^3) := by
  have hh : |x-z| ≤ 3*R := (abs_sub x z).trans (by linarith [abs_le.mpr hz])
  calc
    _ ≤ δ * (3*R)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh _) hd.le
    _ = _ := by ring

private theorem steep_exit (hm : 0 < M) (hw : ∀ t ∈ Icc (-3:ℝ) 3, W t ≤ M)
    (h : Fast η δ) (hd : 0 < δ) (hδ : 4*M ≤ δ) (hx : |x| ≤ 2) :
    ∃ z : ℝ, W z ≤ |η z| ∧ δ * |x-z|^3 ≤ 4*M := by
  let d := 4*M/δ
  have hp : 0 < d := by unfold d; positivity
  have h₁ : d ≤ 1 := (div_le_one hd).mpr hδ
  have he : δ*d = 4*M := mul_div_cancel₀ _ hd.ne'
  obtain ⟨hxl,hxr⟩ := abs_le.mp hx
  by_cases h₀ : W x ≤ |η x|
  · exact ⟨x,h₀,by simp; positivity⟩
  have hh : W (x+d) ≤ |η (x+d)| := by
    have hu := h x (x+d) (by linarith)
    rw [add_sub_cancel_left,he] at hu
    have hl := hw x ⟨by linarith,by linarith⟩
    have hr := hw (x+d) ⟨by linarith,by linarith⟩
    linarith [neg_le_abs (η x),le_abs_self (η (x+d))]
  refine ⟨x+d,hh,?_⟩
  rw [show x-(x+d) = -d by ring,abs_neg,abs_of_pos hp]
  calc
    δ * d^3 = δ*d*d^2 := by ring
    _ ≤ δ*d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp.le h₁) (by positivity)
    _ = 4*M := by rw [he,mul_one]

theorem escape_bound (hw : Continuous W) (hn : ¬ Wide W) :
    ∃ C > 0, ∀ δ > 0, ∀ η : ℝ → ℝ, Continuous η → Fast η δ →
      ∀ x : ℝ, |x| ≤ 2 → ∃ z : ℝ, W z ≤ |η z| ∧ δ * |x-z|^3 ≤ C := by
  unfold Wide at hn
  push Not at hn
  obtain ⟨K,hK,hk⟩ := hn
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hw.continuousOn (s := Icc (-3:ℝ) 3))).bddAbove
  let m := max M 1
  have hm : 0 < m := zero_lt_one.trans_le (le_max_right _ _)
  have hh (t : ℝ) (ht : t ∈ Icc (-3:ℝ) 3) : W t ≤ m :=
    (hM (mem_image_of_mem W ht)).trans (le_max_left _ _)
  refine ⟨27*K + 108*m,by positivity,?_⟩
  intro δ hd η hc h x hx
  rcases le_or_gt δ K with h₁|h₁
  · let R := (K/δ)^(((3:ℕ):ℝ)⁻¹)
    have hp : 0 < R := by unfold R; positivity
    have hr : R^3 = K/δ := Real.rpow_inv_natCast_pow (by positivity) (by decide)
    have hR : 1 ≤ R := by
      by_contra! hl
      have hh' : R^3 < 1 := pow_lt_one₀ hp.le hl (by decide)
      rw [hr] at hh'
      exact h₁.not_gt ((div_lt_one hd).mp hh')
    have he : δ * R^3 = K := by rw [hr,mul_div_cancel₀ _ hd.ne']
    obtain ⟨z,hz,hz'⟩ := h.exit hc hd hk hR he.ge
    exact ⟨z,hz',(close_bound hz hR hx hd).trans (by rw [he];linarith)⟩
  rcases le_or_gt δ (4*m) with h₂|h₂
  · obtain ⟨z,hz,hz'⟩ := h.exit hc hd hk (R := 1) le_rfl (by simpa using h₁.le)
    exact ⟨z,hz',(close_bound hz le_rfl hx hd).trans (by linarith)⟩
  obtain ⟨z,hz,hz'⟩ := steep_exit hm hh h hd h₂.le hx
  exact ⟨z,hz,hz'.trans (by linarith)⟩

end Gravity.Tube
