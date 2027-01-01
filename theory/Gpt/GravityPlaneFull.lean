import Gpt.GravityPlaneFlow

/-!
For arbitrary real affine initial data first solve the linear
transverse system, then integrate the remaining scalar acceleration.
This yields a curve on all of R; uniqueness is handled separately.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n}

theorem scalar_primitive {f : ℝ → ℝ} (hf : Continuous f) (s x : ℝ) :
    ∃ z : ℝ → ℝ, z s = x ∧ ∀ t, HasDerivAt z (f t) t := by
  refine ⟨fun t => x + ∫ r in s..t, f r,by simp,fun t => ?_⟩
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add _

theorem scalar_acceleration {f : ℝ → ℝ} (hf : Continuous f) (s x y : ℝ) :
    ∃ z w : ℝ → ℝ, z s = x ∧ w s = y ∧
      ∀ t, HasDerivAt z (w t) t ∧ HasDerivAt w (f t) t := by
  obtain ⟨w,hw,hv⟩ := scalar_primitive hf s y
  obtain ⟨z,hz,hd⟩ := scalar_primitive
    (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt) s x
  exact ⟨z,w,hz,hw,fun t => ⟨hd t,hv t⟩⟩

theorem transverse_ivp (hc : Continuous D) (s : ℝ) (x y : FieldVec n) :
    ∃ X Y : ℝ → FieldVec n, X s = x ∧ Y s = y ∧
      ∀ t, HasDerivAt X (Y t) t ∧ HasDerivAt Y (-(D t *ᵥ X t)) t := by
  obtain ⟨z,hz,hv⟩ := exists_global_state hc s (x,y)
  refine ⟨fun t => (z t).1,fun t => (z t).2,congrArg Prod.fst hz,congrArg Prod.snd hz,fun t => ?_⟩
  exact ⟨(ContinuousLinearMap.fst ℝ (FieldVec n) (FieldVec n)).hasFDerivAt.comp_hasDerivAt t (hv t),
    (ContinuousLinearMap.snd ℝ (FieldVec n) (FieldVec n)).hasFDerivAt.comp_hasDerivAt t (hv t)⟩

theorem drift_cont (hd : ContDiff ℝ 1 D) {U : ℝ → ℝ} {X Y : ℝ → FieldVec n}
    (hu : Continuous U) (hx : Continuous X) (hy : Continuous Y) (c : ℝ) :
    Continuous (fun t => drift D (U t) c (X t) (Y t)) := by
  have hc := (contDiff_one_iff_deriv.mp hd).2
  have ha := hx.dotProduct ((hc.comp hu).matrix_mulVec hx)
  have hb := ((hd.continuous.comp hu).matrix_mulVec hx).dotProduct hy
  exact ((((ha.div_const 2).mul continuous_const).mul continuous_const).add
    (hb.mul continuous_const) |>.add (hb.mul continuous_const)).neg

theorem full_geodesic (hd : ContDiff ℝ 1 D) (hs : ∀ t, (D t).IsSymm)
    (s : ℝ) (p ξ : Point n) :
    ∃ P V : ℝ → Point n, P s = p ∧ V s = ξ ∧
      ∀ t, GeodesicAt (g D) (inverse D) P V t := by
  obtain ⟨U,hu,hU⟩ := scalar_primitive (continuous_const (y := ξ u)) s (p u)
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun t => (hU t).continuousAt
  have hw : Continuous (fun t => (ξ u)^2 • D (U t)) :=
    (continuous_const (y := (ξ u)^2)).smul (hd.continuous.comp hc)
  obtain ⟨X,Y,hx,hy,hxy⟩ := transverse_ivp hw s (trans p) (trans ξ)
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun t => (hxy t).1.continuousAt
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hxy t).2.continuousAt
  obtain ⟨Z,W,hz,hw',hzw⟩ := scalar_acceleration (drift_cont hd hc cx cy (ξ u)) s (p v) (ξ v)
  refine ⟨fun t => co (U t) (Z t) (X t),fun t => co (ξ u) (W t) (Y t),
    by simp only [hu,hz,hx,co_trans],by simp only [hw',hy,co_trans],fun t => ?_⟩
  rw [geodesic_iff (hd.differentiable one_ne_zero) hs,point_rate_iff]
  exact ⟨⟨hU t,(hzw t).1,(hxy t).1⟩,hasDerivAt_const _ _,(hzw t).2,(hxy t).2⟩

end Gravity.Plane
