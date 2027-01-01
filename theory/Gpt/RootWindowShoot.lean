import Gpt.RootWindowLyapunov
import Gpt.RootWindowRiccati

/-! A positive Dirichlet solution at the classical Lyapunov threshold. -/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set intervalIntegral Filter Topology
open scoped ContDiff

variable {a b : ℝ} {w z q : ℝ → ℝ}

theorem Lyapunov.nonzero (h : Lyapunov q a b) (hab : a < b) (hq : Continuous q)
    (hp : ∀ t, 0 ≤ q t) (ha : w a = 0) (hd : z a = 1)
    (hw : ∀ t, HasDerivAt w (z t) t) (hz : ∀ t, HasDerivAt z (-(q t * w t)) t) :
    w b ≠ 0 := by
  intro hb
  have hh := h.minimum hab hq hp le_rfl ha hb hw hz
  have hn : ∀ t ∈ Icc a b, 0 ≤ -w t := h.minimum (y:=fun x => -w x) (z:=fun x => -z x)
    hab hq hp le_rfl (by simp [ha]) (by simp [hb]) (fun t => (hw t).neg)
    (fun t => (hz t).neg.congr_deriv (by ring))
  have eq (x : ℝ) (hx : x ∈ Icc a b) : w x = 0 :=
    le_antisymm (by linarith [hn x hx]) (hh x hx)
  have he : HasDerivWithinAt w 0 (Icc a b) a :=
    (hasDerivAt_const a (0:ℝ)).hasDerivWithinAt.congr eq ha
  have hu := uniqueDiffOn_Icc hab a ⟨le_rfl,hab.le⟩
  have hh' := ((hw a).hasDerivWithinAt.derivWithin hu).symm.trans (he.derivWithin hu)
  exact zero_ne_one (hh'.symm.trans hd)

theorem Lyapunov.shooting (h : Lyapunov q a b) (hab : a < b) (hq : Continuous q)
    (hp : ∀ t, 0 ≤ q t) :
    ∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧ y a = 1 ∧ y b = 1 ∧
      (∀ t, HasDerivAt (deriv y) (-(q t * y t)) t) ∧ ∀ x ∈ Icc a b, 1 ≤ y x := by
  obtain ⟨w,hw,ha,hd,hz⟩ := scalar_ivp hq a 0 1
  obtain ⟨v,hv,hv₀,_,hvd⟩ := scalar_ivp hq a 1 0
  have dw : ∀ t, HasDerivAt w (deriv w t) t :=
    fun t => (hw.differentiable (by decide) t).hasDerivAt
  have dv : ∀ t, HasDerivAt v (deriv v t) t :=
    fun t => (hv.differentiable (by decide) t).hasDerivAt
  have nz := h.nonzero hab hq hp ha hd dw hz
  let k := (1-v b)/w b
  let y : ℝ → ℝ := fun t => v t + k*w t
  let z : ℝ → ℝ := fun t => deriv v t + k*deriv w t
  have h₀ : y a = 1 := by simp [y,ha,hv₀]
  have h₁ : y b = 1 := by simp [y,k,nz]
  have dy (t : ℝ) : HasDerivAt y (z t) t := (dv t).add ((dw t).const_mul k)
  have dz (t : ℝ) : HasDerivAt z (-(q t * y t)) t := by
    exact ((hvd t).add ((hz t).const_mul k)).congr_deriv (by unfold y; ring)
  refine ⟨y,hv.add (contDiff_const.mul hw),h₀,h₁,?_,
    h.minimum hab hq hp zero_le_one h₀ h₁ dy dz⟩
  rw [show deriv y = z from funext fun t => (dy t).deriv]
  exact dz

theorem shooting (hab : a < b) (hq : Continuous q) (hp : ∀ t, 0 < q t)
    (hm : (b-a)*(∫ t in a..b,q t) ≤ 4) :
    ∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧ y a = 1 ∧ y b = 1 ∧
      (∀ t, HasDerivAt (deriv y) (-(q t * y t)) t) ∧ ∀ x ∈ Icc a b, 1 ≤ y x := by
  exact (of_mass hab hq hp hm).shooting hab hq (fun t => (hp t).le)

#print axioms Lyapunov.shooting
#print axioms Lyapunov.nonzero
#print axioms shooting
end Gravity.Windows
