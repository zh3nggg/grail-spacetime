import Gpt.RootFlashQuiet
import Gpt.RootFlashCurvature

/-!
The second symmetric difference identity for the transformed potential
is local in the transverse coordinate. Its quadratic coefficient gives
the integrated directional Hessian on the full probe line.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

theorem scalar_second {f g : ℝ → ℝ} {a c : ℝ}
    (h : ∀ s, HasDerivAt f (g s) s) (h' : HasDerivAt g a 0)
    (e : ∀ᶠ s in 𝓝 (0:ℝ), diff f s = s^2*c) : a = c := by
  have hd (s : ℝ) : HasDerivAt (diff f) (g s-g (-s)) s := by
    have dn : HasDerivAt (fun t => f (-t)) (-g (-s)) s := by
      simpa only [Function.comp_def, mul_neg, mul_one] using! (h (-s)).comp s (hasDerivAt_id' s).neg
    simpa only [diff,sub_eq_add_neg, Pi.add_apply] using! ((h s).add dn).sub_const (f 0+f 0)
  have e' : (fun s => g s-g (-s)) =ᶠ[𝓝 (0:ℝ)] (fun s => 2*s*c) := by
    filter_upwards [eventually_eventually_nhds.mpr e] with s hs
    have d : HasDerivAt (fun t : ℝ => t^2*c) (2*s*c) s := by
      simpa using (((hasDerivAt_id' s).pow 2).mul_const c)
    exact (hd s).unique (d.congr_of_eventuallyEq hs)
  have dn : HasDerivAt (fun t => g (-t)) (-a) 0 := by
    have h₀ : HasDerivAt g a (-(0:ℝ)) := by simpa
    simpa [Function.comp_def] using! h₀.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have dc : HasDerivAt (fun s => 2*s*c) (2*c) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const c)
  linarith [(h'.sub dn).unique (dc.congr_of_eventuallyEq e')]

variable {P : Event → ℝ} {a b v : Space} {R c : ℝ}

theorem integrated (h : ContDiff ℝ ∞ P) (hs : Silent P v b R)
    (e : ∀ s, diff (fun z => scan P v (b+z • a)) s = s^2*c) :
    scan (spatial a a P) v b = c := by
  let F := window P v b a R
  let G := fun z : ℝ => scan P v (b+z • a)
  have he : F =ᶠ[𝓝 0] G := hs.along a
  have en : ∀ᶠ s in 𝓝 (0:ℝ), F (-s) = G (-s) := by
    have d : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
    exact d.eventually he
  have hg := grad_smooth h a
  rw [spatial, ← ((hs.grad h a).grad hg a).at_zero a]
  apply scalar_second (window_derivative h v b a R) (window_derivative hg v b a R 0)
  filter_upwards [he,en] with s h₁ h₂
  change diff F s = _
  rw [diff,h₁,h₂,he.self_of_nhds]
  exact e s

namespace Mollifier
variable (K : Mollifier)

theorem time_second (hv : ‖v‖ < 1) (b a : Space) :
    scan (spatial a a (K.avg raw)) v b = 0 := by
  obtain ⟨_,_,p⟩ := (stable_time hv b).silent K
  apply integrated (K.regular raw_input) p
  intro s
  simp only [diff,K.time hv]
  ring

theorem null_second (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0) (hb : |⟪b,v⟫| < 1/2) :
    2*‖a‖^2 ≤ scan (spatial a a (K.avg raw)) v b := by
  obtain ⟨_,_,p⟩ := (stable_null hv hb).silent K
  obtain ⟨low,e⟩ := K.curvature hv ha hb
  have k := integrated (a:=a) (K.regular shifted_input) p e
  rw [K.shifted_avg,spatial,grad_add_one] at k
  exact low.trans_eq k.symm

#print axioms time_second
#print axioms null_second
end Mollifier
end Gravity.Flash
