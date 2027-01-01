import Gpt.GravityAuditTubeEscape
import Gpt.GrailQTest

/-!
Scalar inequalities supported inside the open aperture. A bound on
the integral of the absolute value suffices for the inverse examples.
-/
noncomputable section
namespace Gravity.Tube
open Set MeasureTheory QEI

variable {W T η f : ℝ → ℝ} {M K δ R x : ℝ}

def AxisLaw (W T : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β δ : ℝ, 0 < δ → ∀ f, Test f →
    (∀ x ∈ tsupport f, |β + δ*x| < W x) →
    -(K/δ) * penalty f ≤ ∫ x, T x * f x ^ 2

def GraphLaw (W T : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ δ > 0, ∀ η : ℝ → ℝ, Continuous η → Fast η δ →
    ∀ f, Test f → (∀ x ∈ tsupport f, |η x| < W x) →
      -(K/δ) * penalty f ≤ ∫ x, T x * f x ^ 2

theorem GraphLaw.axis (h : GraphLaw W T K) : AxisLaw W T K := by
  intro β δ hd
  refine h δ hd (fun t => β + δ*t) (continuous_const.add (continuous_const.mul continuous_id)) ?_
  intro a b _
  dsimp
  linarith

theorem Wide.long (h : Wide W) {A : ℝ} (ha : 0 < A) (hk : 0 < K) :
    ∃ R ≥ A, ∃ δ > 0, ∃ β : ℝ, K ≤ δ*R^3 ∧ Fits W β δ R := by
  let M := |W (-1)| + |W 1| + 1
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨R,hr,δ,hd,β,hK,hf⟩ := h (K + M*A^3) (by positivity)
  have he : Fits W β δ 1 := fun t ht => hf t (Icc_subset_Icc (neg_le_neg hr) hr ht)
  have hd' : δ ≤ M := by
    unfold M
    linarith [he.bound zero_le_one,le_abs_self (W (-1)),le_abs_self (W 1)]
  refine ⟨R,?_,δ,hd,β,by linarith [show 0 < M*A^3 by positivity],hf⟩
  by_contra! hne
  have hr' : 0 ≤ R := zero_le_one.trans hr
  have h' := mul_le_mul hd' (pow_le_pow_left₀ hr' hne.le 3) (pow_nonneg hr' _) hm.le
  linarith

theorem aperture_price (hw : Continuous W) (hn : ¬ Wide W) :
    ∃ C > 0, ∀ δ > 0, ∀ η : ℝ → ℝ, Continuous η → Fast η δ →
      ∀ f, Test f → (∀ z ∈ tsupport f, |η z| < W z) →
      ∀ x : ℝ, |x| ≤ 2 → f x ^ 2 ≤ C / δ * penalty f := by
  obtain ⟨C,hC,he⟩ := escape_bound hw hn
  refine ⟨C,hC,?_⟩
  intro δ hd η hc hs f hf hh x hx
  obtain ⟨z,hz,hz'⟩ := he δ hd η hc hs x hx
  have hm : z ∉ tsupport f := fun hm => hz.not_gt (hh z hm)
  have ht := taylor hf z x
  rw [image_eq_zero_of_notMem_tsupport hm,deriv_of_notMem_tsupport hm,
    mul_zero,sub_zero,sub_zero] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hd).mpr (by rw [mul_comm];exact hz')) (penalty_pos f))

theorem graph_small (hw : Continuous W) (hn : ¬ Wide W) (hk : 0 < K) :
    ∃ ε > 0, ∀ T : ℝ → ℝ, Continuous T → (∀ t, 2 < |t| → T t = 0) →
      (∫ t, |T t|) ≤ ε → GraphLaw W T K := by
  obtain ⟨C,hC,hp⟩ := aperture_price hw hn
  refine ⟨K/C,by positivity,?_⟩
  intro T hc ho hm δ hd η hη hs f hf ht
  have hcompact : HasCompactSupport T := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2:ℝ)) (b := 2))
    exact fun t hh => abs_le.mp (le_of_not_gt (fun h => hh (ho t h)))
  have hi : Integrable (fun t => |T t|) :=
    (hc.integrable_of_hasCompactSupport hcompact).abs
  let c := C/δ * penalty f
  have he (t : ℝ) : -(c * |T t|) ≤ T t * f t ^ 2 := by
    by_cases h : |t| ≤ 2
    · have h₁ : f t ^ 2 ≤ c := hp δ hd η hη hs f hf ht t h
      have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (T t))
      have h₃ := mul_le_mul_of_nonneg_right (neg_le_abs (T t)) (sq_nonneg (f t))
      linarith
    · simp [ho t (lt_of_not_ge h)]
  have he' := integral_mono (hi.const_mul c).neg (hf.weighted hc) he
  change (∫ x, -(c * |T x|)) ≤ _ at he'
  rw [integral_neg,integral_const_mul] at he'
  refine le_trans ?_ he'
  have hu := mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hm) (penalty_pos f)
  unfold c
  field_simp
  linarith

end Gravity.Tube
