import Gpt.RootFlashParam
import Gpt.RootFlashSwap

/-!
Uniform vanishing of the potential outside a time interval passes to
all its spatial derivatives. This supplies compact support also for
the integrals of the mixed derivatives on complete probe lines.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {b v : Space} {P f : Event → ℝ} {R t : ℝ}

def Silent (P : Event → ℝ) (v b : Space) (R : ℝ) :=
  ∀ᶠ c in 𝓝 b, ∀ t : ℝ, R < |t| → P (line v c t) = 0

theorem Stable.silent (h : Stable f v b) (K : Mollifier) :
    ∃ R : ℝ, 0 < R ∧ Silent (K.avg f) v b R := by
  obtain ⟨R,hr,p⟩ := h
  refine ⟨R,hr,p.mono ?_⟩
  intro c hc t ht
  have he (q : Event) : K.k q * f (line v c t-q) = 0 := by
    by_cases hq : K.k q = 0
    · simp [hq]
    exact mul_eq_zero_of_right _ (hc t q ht (K.domain q hq))
  simp only [Mollifier.avg,he,integral_zero]

theorem Silent.grad (h : Silent P v b R) (hp : ContDiff ℝ ∞ P) (a : Space) :
    Silent (Flash.grad a P) v b R := by
  filter_upwards [eventually_eventually_nhds.mpr h] with c hc
  intro t ht
  have hd : Tendsto (fun r : ℝ => c+r • a) (𝓝 0) (𝓝 c) := by
    have h₀ : Continuous (fun r : ℝ => c+r • a) := by fun_prop
    simpa using h₀.continuousAt (x:=(0:ℝ)) |>.tendsto
  have he : (fun r : ℝ => P (line v (c+r • a) t)) =ᶠ[𝓝 0] fun _ => 0 :=
    (hd.eventually hc).mono (fun _ hw => hw t ht)
  simpa only [zero_smul,add_zero] using
    (line_derivative hp v c a 0 t).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem Silent.compact (h : Silent P v b R) :
    HasCompactSupport (fun t => P (line v b t)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-R) (b:=R))
  intro t ht
  exact abs_le.mp (le_of_not_gt fun hw => ht (h.self_of_nhds t hw))

theorem Silent.integrable (h : Silent P v b R) (hp : Continuous P) :
    Integrable (fun t => P (line v b t)) :=
  (hp.comp (continuous_line v b)).integrable_of_hasCompactSupport h.compact

theorem Silent.at_zero (h : Silent P v b R) (a : Space) :
    window P v b a R 0 = scan P v b := by
  simp only [window,zero_smul,add_zero,scan]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    h.self_of_nhds t (lt_of_not_ge fun he => ht (abs_le.mp he)))

theorem Silent.along (h : Silent P v b R) (a : Space) :
    window P v b a R =ᶠ[𝓝 0] fun s => scan P v (b+s • a) := by
  have hd : Tendsto (fun r : ℝ => b+r • a) (𝓝 0) (𝓝 b) := by
    have h₀ : Continuous (fun r : ℝ => b+r • a) := by fun_prop
    simpa using h₀.continuousAt (x:=(0:ℝ)) |>.tendsto
  filter_upwards [hd.eventually h] with s hs
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    hs t (lt_of_not_ge fun he => ht (abs_le.mp he)))

#print axioms Silent.grad
#print axioms Silent.along
end Gravity.Flash
