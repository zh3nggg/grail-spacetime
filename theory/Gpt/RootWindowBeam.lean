import Gpt.GravityScalarIVP
import Gpt.RootWindowRate

/-!
A quantitative, finite-slab positivity test. Only the total mass on the
chosen slab is needed, even for arbitrarily concentrated continuous data.
-/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set intervalIntegral Filter

variable {a b x M : ℝ} {y z u f : ℝ → ℝ}

theorem integral_domination (hx : x ∈ Icc a b) (hu : Continuous u) (hf : Continuous f)
    (hp : ∀ s, 0 ≤ f s) (h : ∀ s ∈ Icc a b, |u s| ≤ f s) :
    |∫ s in a..x,u s| ≤ ∫ s in a..b,f s := by
  apply (abs_integral_le_integral_abs hx.1).trans
  refine (integral_mono_on hx.1 (hu.abs.intervalIntegrable a x)
    (hf.intervalIntegrable a x) ?_).trans ?_
  · exact fun s hs => h s ⟨hs.1,hs.2.trans hx.2⟩
  · exact integral_mono_interval le_rfl hx.1 hx.2 (Eventually.of_forall hp)
      (hf.intervalIntegrable a b)

theorem speed_bound (hx : x ∈ Icc a b) (hf : Continuous f)
    (hp : ∀ s, 0 ≤ f s) (hy : Continuous y) (ha : z a = 0)
    (he : ∀ t, HasDerivAt z (-(f t * y t)) t)
    (hm : 0 ≤ M) (hb : ∀ s ∈ Icc a b, |y s| ≤ M) :
    |z x| ≤ (∫ s in a..b,f s)*M := by
  have hc : Continuous (fun t => -(f t*y t)) := (hf.mul hy).neg
  have eq : (∫ t in a..x,-(f t*y t)) = z x :=
    (integral_eq_sub_of_hasDerivAt (fun t _ => he t) (hc.intervalIntegrable a x)).trans
      (by rw [ha,sub_zero])
  have hg := hf.mul (continuous_const (y:=M))
  rw [← eq,← intervalIntegral.integral_mul_const]
  refine integral_domination hx hc hg (fun s => mul_nonneg (hp s) hm) ?_
  intro s hs
  rw [abs_neg,abs_mul,abs_of_nonneg (hp s)]
  exact mul_le_mul_of_nonneg_left (hb s hs) (hp s)

theorem slab_pos (hab : a ≤ b) (hf : Continuous f) (hp : ∀ s, 0 ≤ f s)
    (small : (b-a)*(∫ s in a..b,f s) ≤ 1/4)
    (h₀ : y a = 1) (h₁ : z a = 0)
    (hy : ∀ t, HasDerivAt y (z t) t) (hz : ∀ t, HasDerivAt z (-(f t * y t)) t) :
    ∀ x ∈ Icc a b, 1/2 < y x := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  obtain ⟨p,hp',hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cy.abs.continuousOn
  have hi : 0 ≤ ∫ s in a..b,f s := integral_nonneg hab fun s _ => hp s
  have bd (x : ℝ) (hx : x ∈ Icc a b) : |y x - 1| ≤ (1/4)*|y p| := by
    have hc : (∫ t in a..x,z t) = y x-y a :=
      integral_eq_sub_of_hasDerivAt (fun t _ => hy t) (cz.intervalIntegrable a x)
    have hm : ∀ s ∈ Icc a b, |y s| ≤ |y p| := fun s hs => hmax hs
    have h := integral_domination hx cz continuous_const
      (fun _ => mul_nonneg hi (abs_nonneg (y p)))
      (fun t ht => speed_bound ht hf hp cy h₁ hz (abs_nonneg _) hm)
    rw [hc,h₀,intervalIntegral.integral_const,smul_eq_mul,← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right small (abs_nonneg _))
  have hs : |y p| ≤ 4/3 := by
    have ht := abs_sub_abs_le_abs_sub (y p) 1
    rw [abs_one] at ht
    linarith [bd p hp']
  intro x hx
  linarith [(abs_le.mp (bd x hx)).1]

theorem positive_ivp (hab : a ≤ b) (hf : Continuous f) (hp : ∀ s, 0 ≤ f s)
    (small : (b-a)*(∫ s in a..b,f s) ≤ 1/4) :
    ∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧ y a = 1 ∧ deriv y a = 0 ∧
      (∀ t, HasDerivAt (deriv y) (-(f t * y t)) t) ∧ ∀ x ∈ Icc a b, 1/2 < y x := by
  obtain ⟨y,hy,h₀,h₁,hz⟩ := scalar_ivp hf a 1 0
  exact ⟨y,hy,h₀,h₁,hz,slab_pos hab hf hp small h₀ h₁
    (fun t => ((hy.differentiable (by decide)) t).hasDerivAt) hz⟩

#print axioms positive_ivp
end Gravity.Windows
