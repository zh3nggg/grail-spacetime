import Gpt.RootWindowGate
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
The full spacetime is smooth and exactly flat outside a compact range
of its null coordinate. The expansion and the shear extend smoothly
as matrix data, but the Riccati equation is needed only on the slab.
-/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set Plane MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

structure Sandwich (R : ℝ) (B D : ℝ → Mat 2) : Prop extends PointSlab R B D where
  smooth : ContDiff ℝ ∞ D
  compact : HasCompactSupport D
  smoothB : ContDiff ℝ ∞ B
  smoothMetric : ∀ i j, ContDiff ℝ ∞ (fun p => g D p i j) ∧
    ContDiff ℝ ∞ (fun p => inverse D p i j)
  positivePower : ∀ t ∈ Icc (-R) R, 0 < shearPower B t

variable {α R o : ℝ} {D B : ℝ → Mat 2} {y v f : ℝ → ℝ}

theorem Source.smooth_scale (s : Source R o y v) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ y := by
  have dy := s.scale.differentiable (by decide)
  have dz : Differentiable ℝ (deriv y) := fun t => (s.acceleration t).differentiableAt
  have e : deriv (deriv y) = fun t => -(v t^2*y t) := funext fun t => (s.acceleration t).deriv
  have reg (n : ℕ) : ContDiff ℝ n y ∧ ContDiff ℝ n (deriv y) := by
    induction n with
    | zero => simp [contDiff_zero,dy.continuous,dz.continuous]
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv,e]
      exact ⟨⟨dy,by simp,ih.2⟩,⟨dz,by simp,
        (((contDiff_infty.mp hv n).pow 2).mul ih.1).neg⟩⟩
  exact contDiff_infty.mpr (fun n => (reg n).1)

theorem Source.smooth_expansion (s : Source R o y v) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (expansion y) := by
  have hy := s.smooth_scale hv
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n:=⊤)
  have hc : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2*t)) :=
    h.comp (contDiff_const.mul contDiff_id)
  have hd : ContDiff ℝ ∞ denom := (contDiff_const.sub hc).add (hc.mul contDiff_id)
  exact (contDiff_infty_iff_deriv.mp hy).2.div (hd.comp hy) (fun t => (denom_pos _).ne')

theorem wave_compact (r : ℝ → ℝ) (h : HasCompactSupport v) :
    HasCompactSupport (waveCoefficient r v) := by
  have k : HasCompactSupport (fun t => 2*r t*v t) :=
    (show HasCompactSupport ((fun t => 2*r t)*v) from h.mul_left)
  have l : HasCompactSupport (fun t => -(deriv v t + 2*r t*v t)) :=
    (h.deriv.add k).neg
  exact (show HasCompactSupport ((fun t => -(deriv v t+2*r t*v t)) • (fun _ => J)) from l.smul_right)

theorem Source.sandwich (s : Source R o y v) (hv : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) (hp : ∀ t ∈ Icc (-R) R, 0 < v t) :
    Sandwich R (beamForm (expansion y) v) (waveCoefficient (expansion y) v) := by
  have hr := s.smooth_expansion hv
  have hd : ContDiff ℝ ∞ (waveCoefficient (expansion y) v) :=
    ((contDiff_infty_iff_deriv.mp hv).2.add ((contDiff_const.mul hr).mul hv)).neg.smul contDiff_const
  refine ⟨s.point,hd,wave_compact _ hk,(hr.smul contDiff_const).add (hv.smul contDiff_const),
    fun i j => ⟨metric_C hd i j,inverse_C hd i j⟩,?_⟩
  intro t ht
  rw [power_beam]
  exact mul_pos (by norm_num) (pow_pos (hp t ht) _)

theorem smooth_realize (ha : 0 < α) (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hp : ∀ t, 0 < f t)
    (small : R*α*(∫ s in (-R)..R, f s) < 4) :
    ∃ B D, Sandwich R B D ∧ EqOn (measured α B) f (Icc (-R) R) := by
  let q : ℝ → ℝ := fun t => α/2 * f t
  let v : ℝ → ℝ := fun t => Real.sqrt (q t)
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul hf
  have pq (t : ℝ) : 0 < q t := mul_pos (half_pos ha) (hp t)
  have hv : ContDiff ℝ ∞ v := hq.sqrt (fun t => (pq t).ne')
  have pv (t : ℝ) : 0 < v t := Real.sqrt_pos.mpr (pq t)
  have sqv : (fun t => v t^2) = q := funext fun t => Real.sq_sqrt (pq t).le
  have hs : (2*R)*(∫ t in (-R)..R, v t^2) < 4 := by
    rw [sqv]
    unfold q
    rw [intervalIntegral.integral_const_mul]
    linarith
  obtain ⟨o,y,w,s,hw,hk,e⟩ := sandwich_source hR hv pv hs
  have pw (t : ℝ) (ht : t ∈ Icc (-R) R) : 0 < w t := by rw [e ht];exact pv _
  refine ⟨_,_,s.sandwich hw hk pw,fun t ht => ?_⟩
  rw [measured,power_beam,e ht,show v t ^ 2 = q t from congrFun sqv t]
  unfold q
  field_simp

#print axioms Source.smooth_scale
#print axioms Source.sandwich
#print axioms smooth_realize
end Gravity.Windows
