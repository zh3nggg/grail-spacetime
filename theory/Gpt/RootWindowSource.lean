import Gpt.RootWindowVertex
import Gpt.RootWindowVacuum

/-!
Scalar data for a point source. On the way from the vertex to the
observations the shear is switched off wherever the Jacobi scale is
too small for its logarithmic derivative to be used.
-/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set Plane MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator ContDiff

structure Source (R o : ℝ) (y v : ℝ → ℝ) : Prop where
  prior : o < -R
  regular : ContDiff ℝ 3 v
  scale : ContDiff ℝ 2 y
  acceleration : ∀ t, HasDerivAt (deriv y) (-(v t^2 * y t)) t
  zero : y o = 0
  leaves : 0 < deriv y o
  positive : ∀ t ∈ Ioc o R, 0 < y t
  away : ∀ t ∈ Icc (-R) R, 1 ≤ y t
  quiet : ∀ t, t ≤ R → v t ≠ 0 → 1 ≤ y t

def expansion (y : ℝ → ℝ) (t : ℝ) := deriv y t / denom (y t)

variable {o R t : ℝ} {y v : ℝ → ℝ}

theorem source_exists (hr : 0 < R) (hv : ContDiff ℝ 3 v) (hp : ∀ t, 0 < v t)
    (small : (2*R)*(∫ t in (-R)..R, v t^2) < 4) :
    ∃ o y w, Source R o y w ∧ ∀ t, -R ≤ t → w t = v t := by
  obtain ⟨c,hc,w,hw,hpw,hz,he,h⟩ := switch (a:=-R) (b:=R) (by linarith) hv hp
    (by rw [show R - -R = 2*R by ring];exact small)
  have hc' : c < R := by linarith
  obtain ⟨y,hy,ha,hb,hd,hl⟩ := h.shooting hc' (hw.continuous.pow 2) (fun _ => sq_nonneg _)
  obtain ⟨o,ho,h₀,hs,hy'⟩ := vertex hc' hw.continuous hpw hz hy ha hb hd hl
  refine ⟨o,y,w,⟨ho.trans hc,hw,hy,hd,h₀,hs,hy',?_,?_⟩,he⟩
  · exact fun t ht => hl t ⟨hc.le.trans ht.1,ht.2⟩
  · exact fun t ht hn => hl t ⟨le_of_not_ge (fun hu => hn (hz t hu)),ht⟩

namespace Source

variable (s : Source R o y v)
include s

theorem exp_regular : ContDiff ℝ 2 (expansion y) := by
  have hf : ContDiff ℝ 1 (fun t => v t^2) :=
    ((s.regular.of_le (by decide : (1:WithTop ℕ∞) ≤ 3)).pow 2)
  have hd : ContDiff ℝ 2 (deriv y) := by
    have eq : deriv (deriv y) = fun t => -(v t^2*y t) := funext fun t => (s.acceleration t).deriv
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,eq]
    exact ⟨fun t => (s.acceleration t).differentiableAt,by simp,
      (hf.mul (s.scale.of_le (by decide))).neg⟩
  exact hd.div (denom_regular.comp s.scale) (fun t => (denom_pos _).ne')

theorem exp_product (ht : t ≤ R) :
    expansion y t * v t * y t = deriv y t * v t := by
  by_cases hn : v t = 0
  · simp [hn]
  have hl := s.quiet t ht hn
  rw [expansion,denom_eq (by linarith : 1/2 ≤ y t)]
  have he : y t ≠ 0 := by linarith
  field_simp

theorem exp_rate (ht : t ∈ Icc (-R) R) :
    expansion y t * y t = deriv y t := by
  have hl := s.away t ht
  rw [expansion,denom_eq (by linarith : 1/2 ≤ y t)]
  exact div_mul_cancel₀ _ (by linarith)

theorem exp_ode (t : ℝ) (ht : t ∈ Icc (-R) R) :
    HasDerivAt (expansion y) (-(expansion y t^2 + v t^2)) t := by
  have hl := s.away t ht
  have hn : y t ≠ 0 := by linarith
  have he : expansion y =ᶠ[𝓝 t] fun u => deriv y u / y u := by
    filter_upwards [s.scale.continuous.continuousAt.eventually
      (lt_mem_nhds (show 1/2 < y t by linarith))] with u hu
    rw [expansion,denom_eq hu.le]
  have hd := (s.acceleration t).div (s.scale.differentiable (by decide) t).hasDerivAt hn
  apply HasDerivAt.congr_of_eventuallyEq _ he
  exact hd.congr_deriv (by rw [he.eq_of_nhds]; field_simp; ring)

theorem vacuum : VacuumSlab R (beamForm (expansion y) v) (waveCoefficient (expansion y) v) :=
  vacuum_pencil s.exp_regular s.regular s.exp_ode

#print axioms source_exists
#print axioms vacuum
end Source
end Gravity.Windows
