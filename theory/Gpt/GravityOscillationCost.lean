import Gpt.GravityOscillation

/-!
Arbitrarily small total bulk cost suffices for arbitrarily large
positive and negative sampled curvature values.
-/
noncomputable section
namespace Gravity
open Filter MeasureTheory Set Function
open scoped Topology ContDiff

variable {Γ : ℝ → ℝ → Prop}

def growingPulse (p : ℝ → ℝ) (d t : ℝ) := d * (-t) * p ((-t)^3)

theorem pulse_cost {p : ℝ → ℝ} (hc : Continuous p) (hi : Integrable (fun t => p t ^ 2))
    (d : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cut (isoQ 1 (growingPulse p d)) u v ≤ d^2 * (∫ t, p t ^ 2) := by
  let f (t : ℝ) := t^3
  let g (t : ℝ) := p t ^ 2
  have he : (∫ t in -v..u, (g ∘ f) t * (3 * t^2)) = ∫ s in (-v)^3..u^3, g s := by
    refine intervalIntegral.integral_comp_mul_deriv (f := f) (f' := fun t => 3 * t^2) ?_
      (by fun_prop) (hc.pow 2)
    intro t _
    simpa [f] using! (hasDerivAt_id' t).pow 3
  have hb : (∫ s in (-v)^3..u^3, g s) ≤ ∫ t, p t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by
      have hh := pow_nonneg hu 3
      have hv' := pow_nonneg hv 3
      linarith)]
    exact setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  have heq : isoQ 1 (growingPulse p d) =
      fun t => d^2 / 3 * ((g ∘ f) (-t) * (3 * (-t)^2)) := by
    funext t
    unfold isoQ growingPulse
    simp only [Function.comp_apply,f,g]
    ring
  unfold cut
  rw [heq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun x => (g ∘ f) x * (3 * x^2)),neg_neg,he]
  have hp : 0 ≤ ∫ t, p t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ d^2/3)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) hp)

theorem scalar_extremes (hΓ : Cofinal Γ) {ε : ℝ} (he : 0 < ε) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      ((-ε:ℝ) : EReal) < deficit (isoQ 1 θ) ∧ deficit (isoQ 1 θ) < 0 ∧
      ∀ r M : ℝ, (∃ u v, Tail Γ r u v ∧ M ≤ cut (isoR 1 θ) u v) ∧
        ∃ u v, Tail Γ r u v ∧ cut (isoR 1 θ) u v ≤ -M := by
  obtain ⟨p,hp,hi,hz,ho⟩ := signed_selector hΓ
  let K := ∫ t, p t ^ 2
  have hk : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  let d := Real.sqrt (ε/(K+1))
  have hd : 0 < d := by unfold d; positivity
  have hdk : d^2 * K < ε := by
    rw [show d^2 = ε/(K+1) from Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
      div_lt_iff₀ (by linarith : 0 < K + 1)]
    linarith
  let θ := growingPulse p d
  have ht : ContDiff ℝ ∞ θ :=
    (contDiff_const.mul contDiff_id.neg).mul (hp.comp (contDiff_id.neg.pow 3))
  have hh := shear_free zero_lt_one ht
  have hb (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      cut (isoQ 1 θ) u v ≤ d^2 * K := pulse_cost hp.continuous hi d hu hv
  have h₀ (v : ℝ) (hv : 0 ≤ v) : θ v = 0 := by
    have hu : (-v)^3 ≤ 0 := by rw [neg_pow]; norm_num; positivity
    simp [θ,growingPulse,hz _ hu]
  refine ⟨θ,ht,?_,?_,?_⟩
  · have hl : ((-(d^2 * K):ℝ) : EReal) ≤ deficit (isoQ 1 θ) := by
      exact le_iInf fun a => EReal.coe_le_coe_iff.mpr (neg_le_neg (hb a a a.property a.property))
    exact (EReal.coe_lt_coe_iff.mpr (neg_lt_neg hdk)).trans_le hl
  · apply lt_of_le_of_ne (deficit_nonpos _)
    intro h
    obtain ⟨⟨u,_,hu,hp'⟩,_⟩ := ho 1 le_rfl
    have hs := hh.deficit_zero.mp h (-u)
    have hu' := zero_lt_one.trans_le hu.2.1
    simp [isoQ,θ,growingPulse,hp',hd.ne',hu'.ne'] at hs
  · intro r M
    let a := max r (max 1 ((M+ε)/d))
    have ha : 1 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
    have hz' : 0 ≤ a := zero_le_one.trans ha
    obtain ⟨⟨u,v,⟨h,hu,hv⟩,hp'⟩,⟨x,y,⟨h',hx,hy⟩,hq⟩⟩ := ho a ha
    have hr : r ≤ a := le_max_left _ _
    have hl : (M+ε)/d ≤ a := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨⟨u,v,⟨h,hr.trans hu,hr.trans hv⟩,?_⟩,⟨x,y,⟨h',hr.trans hx,hr.trans hy⟩,?_⟩⟩
    · rw [hh.cut_formula,h₀ _ (hz'.trans hv)]
      have hg := hb u v (hz'.trans hu) (hz'.trans hv)
      simp only [θ,growingPulse,neg_neg,hp',mul_one]
      linarith [(div_le_iff₀ hd).mp (hl.trans hu)]
    · rw [hh.cut_formula,h₀ _ (hz'.trans hy)]
      have hg : 0 ≤ cut (isoQ 1 θ) x y := intervalIntegral.integral_nonneg
        (by linarith : -x ≤ y) fun t _ => hh.nonneg t
      simp only [θ,growingPulse,neg_neg,hq,mul_neg,mul_one]
      linarith [(div_le_iff₀ hd).mp (hl.trans hx)]

end Gravity
