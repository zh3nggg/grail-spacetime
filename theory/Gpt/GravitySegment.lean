import Gpt.GravityJacobi
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The local version is needed for geometric conjugacy. The Jacobi field
is only assumed to solve the equation on the *open* segment and to
extend continuously to its endpoints. No global extension is used.
-/

noncomputable section
namespace Gravity
open Set

def SegmentSolution (k x : ℝ → ℝ) (u v : ℝ) : Prop :=
  ContinuousOn x (Icc u v) ∧
  ∀ t ∈ Ioo u v, DifferentiableAt ℝ x t ∧ HasDerivAt (deriv x) (k t * x t) t

def NoSegmentZeros (k : ℝ → ℝ) : Prop :=
  ∀ x : ℝ → ℝ, ∀ u v, u < v → SegmentSolution k x u v →
    x u = 0 → x v = 0 → ∀ t ∈ Icc u v, x t = 0

theorem Jacobi.no_segment_zeros {a k : ℝ → ℝ} (ha : Jacobi k a) (hp : ∀ t, 0 < a t) :
    NoSegmentZeros k := by
  intro x u v huv hx hu hv
  let W (t : ℝ) := deriv x t * a t - x t * deriv a t
  have hw : ∀ t ∈ Ioo u v, HasDerivAt W 0 t := by
    intro t ht
    obtain ⟨d, dd⟩ := hx.2 t ht
    have H := (dd.mul (ha.1 t).hasDerivAt).sub (d.hasDerivAt.mul (ha.2 t))
    convert H using 1
    ring
  have hd : ∀ t ∈ Ioo u v, HasDerivAt (x/a) (W t / a t ^ 2) t := fun t ht =>
    (hx.2 t ht).1.hasDerivAt.div (ha.1 t).hasDerivAt (hp t).ne'
  have hc : ContinuousOn (x/a) (Icc u v) :=
    hx.1.div ha.1.continuous.continuousOn (fun t _ => (hp t).ne')
  obtain ⟨z, hzen, hz⟩ := exists_hasDerivAt_eq_zero (f' := fun t => W t / a t ^ 2)
    huv hc (by simp [hu, hv]) hd
  have wz : W z = 0 := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (hp z).ne')
  have wall : ∀ t ∈ Ioo u v, W t = 0 := fun t ht =>
    (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (show DifferentiableOn ℝ W (Ioo u v) from
        fun s hs => (hw s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hw s hs).deriv) ht hzen).trans wz
  intro t ht
  rcases ht.1.eq_or_lt with he | hlt
  · exact he ▸ hu
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope (x/a) (fun _ => 0) hlt
    (hc.mono (Icc_subset_Icc_right ht.2)) (fun s hs => by
      have hh : s ∈ Ioo u v := ⟨hs.1, hs.2.trans_le ht.2⟩
      simpa only [wall s hh, zero_div] using hd s hh)
  have he := (div_eq_zero_iff.mp hs'.symm).resolve_right (sub_pos.mpr hlt).ne'
  simp only [Pi.div_apply, hu, zero_div, sub_zero] at he
  exact (div_eq_zero_iff.mp he).resolve_right (hp t).ne'

theorem free_no_segment_zeros : NoSegmentZeros (fun _ => 0) := by
  apply Jacobi.no_segment_zeros (a := fun _ => 1) _ (fun _ => zero_lt_one)
  exact ⟨differentiable_const _, fun t => by simpa using hasDerivAt_const t (0:ℝ)⟩

end Gravity
