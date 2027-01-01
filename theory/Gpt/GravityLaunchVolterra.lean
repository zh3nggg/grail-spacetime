import Gpt.GravityLaunchPrecision
import Gpt.GravityLaunchRicci

/-!
A short-interval expansion using Volterra iterates. No derivatives
of the profile enter this argument. Keeping the first two iterates
intact will permit cancellations on entire short intervals.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

abbrev Tide := ℝ → Mat 2

variable {a t : ℝ} {M N : Mat 2} {D E J V C W X Y G H : Tide} {n m : ℕ}

def prim (a : ℝ) (X : Tide) : Tide := fun t => ∫ s in a..t, X s
def step (a : ℝ) (D X : Tide) := prim a (prim a (fun t => -(D t * X t)))

private theorem prim_deriv_aux {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] {f : ℝ → U} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun x => ∫ s in a..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem prim_deriv (h : Continuous X) (a t : ℝ) : HasDerivAt (prim a X) (X t) t :=
  prim_deriv_aux h a t

theorem prim_cont (h : Continuous X) (a : ℝ) : Continuous (prim a X) :=
  continuous_iff_continuousAt.mpr fun t => (prim_deriv h _ t).continuousAt

theorem step_cont (hd : Continuous D) (hx : Continuous X) (a : ℝ) : Continuous (step a D X) :=
  prim_cont (prim_cont (hd.mul hx).neg a) a

theorem prim_eq (hc : Continuous Y) (h : ∀ t, HasDerivAt X (Y t) t) (hz : X a = 0) :
    X = prim a Y := by
  have hh (t : ℝ) : HasDerivAt (X - prim a Y) 0 t := by
    exact ((h t).sub (prim_deriv hc a t)).congr_deriv (sub_self _)
  ext1 t
  have he := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) t a
  simpa [hz,prim,sub_eq_zero] using he

theorem prim_sub (a : ℝ) (hx : Continuous X) (hy : Continuous Y) :
    prim a (X-Y) = prim a X - prim a Y := by
  symm
  exact prim_eq (hx.sub hy) (fun t => (prim_deriv hx a t).sub (prim_deriv hy a t))
    (by simp [prim])

theorem step_sub (hd : Continuous D) (hx : Continuous X) (hy : Continuous Y) :
    step a D (X-Y) = step a D X - step a D Y := by
  have he : (fun t => -(D t * (X-Y) t)) =
      (fun t => -(D t * X t)) - fun t => -(D t * Y t) := by
    ext1 t
    simp only [Pi.sub_apply,mul_sub,neg_sub]
    abel
  unfold step
  have hc : Continuous (fun t => -(D t * X t)) := (hd.mul hx).neg
  have hv : Continuous (fun t => -(D t * Y t)) := (hd.mul hy).neg
  rw [he,prim_sub a hc hv,prim_sub a (prim_cont hc a) (prim_cont hv a)]

theorem integral_form (hd : Continuous D) (h : MatrixField D X Y)
    (z : Tide) (hp : z a = X a) (hz : ∀ t, HasDerivAt z (Y a) t) :
    X - z = step a D X := by
  have hc : Continuous X := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
  have hv : Continuous Y := continuous_iff_continuousAt.mpr fun t => (h t).2.continuousAt
  have he : (fun t => Y t - Y a) = prim a (fun t => -(D t * X t)) :=
    prim_eq (hd.mul hc).neg (fun t => (h t).2.sub_const _) (sub_self _)
  unfold step
  rw [← he]
  exact prim_eq (hv.sub continuous_const) (fun t => (h t).1.sub (hz t)) (by simp [hp])

def Lead (a : ℝ) (n : ℕ) (X : Tide) (M : Mat 2) : Prop :=
  Tendsto (fun t => ((t-a)^n)⁻¹ • X t) (𝓝[>] a) (𝓝 M)

theorem Lead.sub (h : Lead a n X M) (g : Lead a n Y N) :
    Lead a n (X-Y) (M-N) :=
  (Tendsto.sub h g).congr' (Eventually.of_forall fun _ => (smul_sub _ _ _).symm)

theorem Lead.mul (h : Lead a n X M) (g : Lead a m Y N) :
    Lead a (n+m) (X*Y) (M*N) := by
  apply (Tendsto.mul h g).congr'
  exact Eventually.of_forall fun t => by
    simp only [Pi.mul_apply,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_add,mul_inv]
    rw [mul_comm]

def shift (a : ℝ) (X : Tide) : Tide := fun t => (t-a)⁻¹ • X t

theorem Lead.shift (h : Lead a (n+1) X M) : Lead a n (Seventh.shift a X) M := by
  apply Tendsto.congr' _ h
  exact Eventually.of_forall fun t => by simp only [Seventh.shift,smul_smul,pow_succ,mul_inv]

theorem Lead.integrate (h : Lead a n X M) (hx : Continuous X) :
    Lead a (n+1) (prim a X) (((n:ℝ)+1)⁻¹ • M) :=
  primitive_coeff n (prim_deriv hx a) (by simp [prim]) h

def weight (n : ℕ) : ℝ := (((n:ℝ)+1)+1)⁻¹ * ((n:ℝ)+1)⁻¹

theorem Lead.iterate (h : Lead a n X M) (hd : Continuous D) (hx : Continuous X) :
    Lead a (n+2) (step a D X) ((-weight n) • (D a * M)) := by
  have ht : Tendsto D (𝓝[>] a) (𝓝 (D a)) := hd.continuousWithinAt
  have hg : Lead a n (fun t => -(D t * X t)) (-(D a * M)) := by
    apply (ht.mul h).neg.congr'
    exact Eventually.of_forall fun _ => by simp only [Matrix.mul_smul,smul_neg]
  have hh := (hg.integrate (hd.mul hx).neg).integrate (prim_cont (hd.mul hx).neg a)
  simpa only [step,weight,Nat.cast_add,Nat.cast_one,smul_neg,smul_smul,neg_smul] using hh

theorem three_steps (hd : Continuous D) (hx : Continuous X) (hy : Continuous Y)
    (he : X-Y = step a D X) (hl : Lead a n X 1) (hk : Lead a n Y 1) :
    Lead a (n+2) (step a D Y) ((-weight n) • D a) ∧
    Lead a (n+4) (step a D (step a D Y)) ((weight (n+2)*weight n) • (D a * D a)) ∧
    Lead a (n+2) (X-Y) ((-weight n) • D a) ∧
    Lead a (n+4) (X-Y-step a D Y) ((weight (n+2)*weight n) • (D a * D a)) ∧
    Lead a (n+6) (X-Y-step a D Y-step a D (step a D Y))
      ((-(weight (n+4)*weight (n+2)*weight n)) • (D a * D a * D a)) := by
  have h₁ := hk.iterate hd hy
  rw [mul_one] at h₁
  have h₂ := h₁.iterate hd (step_cont hd hy a)
  rw [Matrix.mul_smul,smul_smul,neg_mul_neg] at h₂
  have h₃ := hl.iterate hd hx
  rw [mul_one,← he] at h₃
  have h₄ := h₃.iterate hd (hx.sub hy)
  rw [step_sub hd hx hy,← he,Matrix.mul_smul,smul_smul,neg_mul_neg] at h₄
  have h₅ := h₄.iterate hd ((hx.sub hy).sub (step_cont hd hy a))
  rw [step_sub hd (hx.sub hy) (step_cont hd hy a),step_sub hd hx hy,← he,Matrix.mul_smul,
    smul_smul,← Matrix.mul_assoc,neg_mul,← mul_assoc] at h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

end Gravity.Plane.Seventh
end

noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t : ℝ} {M N : Mat 2} {D E J V C W X Y G H : Tide} {n m : ℕ}

def tangent (a : ℝ) : Tide := fun t => (t-a) • (1 : Mat 2)
def firstTerm (a : ℝ) (D : Tide) : Tide := step a D 1 - shift a (step a D (tangent a))

def secondTerm (a : ℝ) (D : Tide) : Tide :=
  step a D (step a D 1) - shift a (step a D (step a D (tangent a))) -
    shift a (step a D (tangent a)) * firstTerm a D

def normalized (a : ℝ) (G : Tide) : Tide := fun t => (t-a) • G t - 1

theorem shift_sub (a : ℝ) (X Y : Tide) : shift a (X-Y) = shift a X - shift a Y := by
  ext1 t
  exact smul_sub _ _ _

theorem normalized_mul (hu : IsUnit (J t).det) (ht : a < t) (C : Tide) :
    (1+shift a (J-tangent a) t) * (1+normalized a (sourceMatrix J C) t) = C t := by
  have hn := (sub_pos.mpr ht).ne'
  simp only [Pi.sub_apply,shift,tangent,smul_sub,inv_smul_smul₀ hn,
    normalized,sourceMatrix,← add_sub_assoc]
  rw [add_comm 1,add_sub_cancel_right,add_comm 1,add_sub_cancel_right]
  rw [Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ hn,mul_nonsing_inv_cancel_left _ _ hu]

theorem normalized_second (hu : IsUnit (J t).det) (ht : a < t) (C D : Tide) :
    (C-1-step a D 1-shift a (J-tangent a-step a D (tangent a)) -
      shift a (J-tangent a) * normalized a (sourceMatrix J C)) t =
      (normalized a (sourceMatrix J C)-firstTerm a D) t := by
  have hh := normalized_mul hu ht C
  rw [add_mul,one_mul,mul_add,mul_one] at hh
  simp only [shift_sub,firstTerm,Pi.sub_apply,Pi.one_apply,Pi.mul_apply]
  rw [← hh]
  simp only [shift_sub,Pi.sub_apply]
  abel

theorem normalized_third (hu : IsUnit (J t).det) (ht : a < t) (C D : Tide) :
    (C-1-step a D 1-step a D (step a D 1)-
      shift a (J-tangent a-step a D (tangent a)-step a D (step a D (tangent a))) -
      shift a (J-tangent a-step a D (tangent a)) * normalized a (sourceMatrix J C) -
      shift a (step a D (tangent a)) * (normalized a (sourceMatrix J C)-firstTerm a D)) t =
      (normalized a (sourceMatrix J C)-firstTerm a D-secondTerm a D) t := by
  have hh := normalized_mul hu ht C
  rw [add_mul,one_mul,mul_add,mul_one] at hh
  simp only [shift_sub,secondTerm,Pi.sub_apply,Pi.one_apply,Pi.mul_apply,sub_mul,mul_sub]
  rw [← hh]
  simp only [firstTerm,shift_sub,Pi.sub_apply,sub_mul,mul_sub]
  abel

theorem Lead.congr (h : Lead a n X M) (he : X =ᶠ[𝓝[>] a] Y) : Lead a n Y M := by
  apply Tendsto.congr' _ h
  filter_upwards [he] with t ht
  simp only [ht]

def Expansion (D : Tide) (a : ℝ) (G : Tide) : Prop :=
  Lead a 2 (normalized a G) ((-(1/3):ℝ) • D a) ∧
  Lead a 4 (normalized a G-firstTerm a D) ((-(1/45):ℝ) • (D a * D a)) ∧
  Lead a 6 (normalized a G-firstTerm a D-secondTerm a D)
    ((-(2/945):ℝ) • (D a * D a * D a))

theorem Lead.lead_eq (h : Lead a n X M) (he : M = N) : Lead a n X N := he ▸ h

theorem coef2 (M : Mat 2) : (weight (0+2)*weight 0) • (M * M) -
      (weight (1+2)*weight 1) • (M * M) -
      ((-weight 1) • M * ((-(1/3):ℝ) • M)) =
      ((-(1/45):ℝ) • (M * M)) := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,weight]
  norm_num
  module

theorem coef3 (M : Mat 2) : (-(weight (0+4)*weight (0+2)*weight 0)) • (M * M * M) -
    (-(weight (1+4)*weight (1+2)*weight 1)) • (M * M * M) -
    ((weight (1+2)*weight 1) • (M * M) * ((-(1/3):ℝ) • M)) -
    ((-weight 1) • M * ((-(1/45):ℝ) • (M * M))) =
    ((-(2/945):ℝ) • (M * M * M)) := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,weight,← Matrix.mul_assoc]

  norm_num
  module

set_option maxHeartbeats 700000 in
theorem expansion (h : VertexPair D a J V C W) (hd : Continuous D)
    (ha : ∀ s t, ¬ Conjugate D s t) : Expansion D a (sourceMatrix J C) := by
  have hc : Continuous C := continuous_iff_continuousAt.mpr fun t =>
    (h.2.2.2.1 t).1.continuousAt
  have hj : Continuous J := continuous_iff_continuousAt.mpr fun t => (h.1 t).1.continuousAt
  have eqC := integral_form (a := a) hd h.2.2.2.1 1 (by simp [h.2.2.2.2.1])
    (fun t => by rw [h.2.2.2.2.2]; exact hasDerivAt_const t _)
  have eqJ := integral_form (a := a) hd h.1 (tangent a) (by simp [tangent,h.2.1])
    (fun t => by
      rw [h.2.2.1]
      apply (((hasDerivAt_id' t).sub_const a).smul (hasDerivAt_const t (1 : Mat 2))).congr_deriv
      simp)
  have he : Lead a 0 C 1 := by
    have hh : Tendsto C (𝓝[>] a) (𝓝 (C a)) := hc.continuousWithinAt
    rw [h.2.2.2.2.1] at hh
    simpa [Lead] using hh
  have hk : Lead a 1 J 1 := by
    have hh := matrix_rate (h.1 a).1 h.2.1
    rw [h.2.2.1] at hh
    simpa [Lead] using hh
  have ht : Lead a 1 (tangent a) 1 := by
    apply (tendsto_const_nhds (x := (1 : Mat 2))).congr'
    filter_upwards [self_mem_nhdsWithin] with t h₁
    simp only [tangent,pow_one,inv_smul_smul₀ (sub_pos.mpr (show a < t from h₁)).ne']
  have hv : Continuous (tangent a) := (continuous_id.sub continuous_const).smul continuous_const
  have hu : Continuous (1 : Tide) := continuous_const
  obtain ⟨_,_,_,hc₂,hc₃⟩ := three_steps hd hc hu eqC he (by simp [Lead])
  obtain ⟨hj₀,_,hj₁,hj₂,hj₃⟩ := three_steps hd hj hv eqJ hk ht
  have h₁ : Lead a 2 (normalized a (sourceMatrix J C)) ((-(1/3):ℝ) • D a) := by
    apply (h.source_limit hd ha).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hn := (sub_pos.mpr (show a < t from ht')).ne'
    ext i j
    simp only [normalized,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    field_simp
  have h₂ : Lead a 4 (normalized a (sourceMatrix J C)-firstTerm a D)
      ((-(1/45):ℝ) • (D a * D a)) := by
    have hh := (hc₂.sub (Lead.shift (n := 4) hj₂)).sub ((Lead.shift (n := 2) hj₁).mul h₁)
    have hq := hh.lead_eq (coef2 (D a))
    apply Lead.congr hq
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact normalized_second (h.regular ha ht') ht' C D
  refine ⟨h₁,h₂,?_⟩
  have hh := ((hc₃.sub (Lead.shift (n := 6) hj₃)).sub ((Lead.shift (n := 4) hj₂).mul h₁)).sub ((Lead.shift (n := 2) hj₀).mul h₂)
  have hq := hh.lead_eq (coef3 (D a))
  apply Lead.congr hq
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact normalized_third (h.regular ha ht') ht' C D

end Gravity.Plane.Seventh
end

/-!
Interval cancellation is stronger than pointwise cancellation of
the Taylor coefficients. It lets us use continuous profiles in
the positive part of the classification.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

abbrev Space := Submodule ℝ (Mat 2)
def scalar : Space := Submodule.span ℝ {(1:Mat 2)}
def Near (a : ℝ) (U : Space) (X : Tide) : Prop := ∀ᶠ t in 𝓝 a, X t ∈ U

variable {a t : ℝ} {M N : Mat 2} {D E J V C W X Y G H : Tide} {U : Space}

theorem dual_separate (hm : M ∉ U) :
    ∃ L : Mat 2 →ₗ[ℝ] ℝ, L M = 1 ∧ ∀ x ∈ U, L x = 0 := by
  have hn : U.mkQ M ≠ 0 := by
    intro hh
    exact hm (by rw [← Submodule.ker_mkQ U,LinearMap.mem_ker]; exact hh)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  refine ⟨u.comp U.mkQ,hu,fun x hx => ?_⟩
  have hz : U.mkQ x = 0 := by rw [← LinearMap.mem_ker,Submodule.ker_mkQ]; exact hx
  rw [LinearMap.comp_apply,hz,map_zero]

theorem Near.integrate (h : Near a U X) (hx : Continuous X) : Near a U (prim a X) := by
  obtain ⟨⟨l,r⟩,ht,hg⟩ := (nhds_basis_Ioo a).mem_iff.mp h
  change a ∈ Ioo l r at ht
  filter_upwards [isOpen_Ioo.mem_nhds ht] with b hb
  by_contra hn
  obtain ⟨L,hL,hz⟩ := dual_separate hn
  let f (t : ℝ) := L (prim a X t)
  have he (t : ℝ) (hu : t ∈ Ioo l r) : HasDerivAt f 0 t := by
    exact (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (prim_deriv hx a t)).congr_deriv
      (hz _ (hg hu))
  have hi := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ f (Ioo l r) from
      fun t hu => (he t hu).differentiableAt.differentiableWithinAt)
    (fun t hu => (he t hu).deriv) hb ht
  have ha : f a = 0 := by simp [f,prim]
  exact one_ne_zero (hL.symm.trans (hi.trans ha))

theorem Near.sub (h : Near a U X) (k : Near a U Y) : Near a U (X-Y) := by
  filter_upwards [h,k] with t hx hy
  exact U.sub_mem hx hy

theorem Near.shift (h : Near a U X) : Near a U (Seventh.shift a X) := by
  filter_upwards [h] with t hx
  exact U.smul_mem _ hx

theorem scalar_left (hm : M ∈ scalar) (hn : N ∈ U) : M*N ∈ U := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
  rw [Matrix.smul_mul,one_mul]
  exact U.smul_mem _ hn

theorem scalar_right (hm : M ∈ U) (hn : N ∈ scalar) : M*N ∈ U := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hn
  rw [Matrix.mul_smul,mul_one]
  exact U.smul_mem _ hm

theorem near_product (hd : Near a U (D-E)) (hs : Near a scalar (D+E))
    (hx : Near a U (X-Y)) (ht : Near a scalar (X+Y)) :
    Near a U (D*X-E*Y) := by
  filter_upwards [hd,hs,hx,ht] with t he hf hg hh
  have hr := U.smul_mem (1/2:ℝ) (U.add_mem (scalar_left hf hg) (scalar_right he hh))
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,add_mul,mul_add,mul_sub,sub_mul] at hr ⊢
  exact (show (1/2:ℝ) • (D t * X t + E t * X t - (D t * Y t + E t * Y t) +
    (D t * X t - E t * X t + (D t * Y t - E t * Y t))) = D t * X t - E t * Y t by
    module) ▸ hr

theorem step_difference (hd : Continuous D) (he : Continuous E)
    (hx : Continuous X) (hy : Continuous Y) (h : Near a U (D*X-E*Y)) :
    Near a U (step a D X - step a E Y) := by
  have hh : Near a U (-(D*X) - -(E*Y)) := by
    filter_upwards [h] with t ht
    simpa [sub_eq_add_neg,add_comm] using U.neg_mem ht
  have hf := (hd.mul hx).neg
  have hg := (he.mul hy).neg
  have hi := (hh.integrate (hf.sub hg)).integrate (prim_cont (hf.sub hg) a)
  rw [prim_sub a hf hg,prim_sub a (prim_cont hf a) (prim_cont hg a)] at hi
  exact hi

theorem step_sum (hd : Continuous D) (he : Continuous E)
    (hx : Continuous X) (hy : Continuous Y) (h : Near a U (D*X+E*Y)) :
    Near a U (step a D X + step a E Y) := by
  have hh : Near a U (D*X-E*(-Y)) := by simpa [mul_neg] using h
  have hi := step_difference hd he hx hy.neg hh
  have hr : step a E (-Y) = -step a E Y := by
    ext1 t
    simp [step,prim]
  rwa [hr,sub_neg_eq_add] at hi

theorem step_diff_scalar (hd : Continuous D) (he : Continuous E) (hx : Continuous X)
    (hz : Near a scalar X) (h : Near a U (D-E)) :
    Near a U (step a D X - step a E X) := by
  apply step_difference hd he hx hx
  rw [← sub_mul]
  exact (Eventually.mono (Eventually.and h hz) fun _ hh => scalar_right hh.1 hh.2)

theorem step_sum_scalar (hd : Continuous D) (he : Continuous E) (hx : Continuous X)
    (hz : Near a scalar X) (h : Near a scalar (D+E)) :
    Near a scalar (step a D X + step a E X) := by
  apply step_sum hd he hx hx
  rw [← add_mul]
  exact (Eventually.mono (Eventually.and h hz) fun _ hh => scalar_right hh.1 hh.2)

theorem step_twice (hd : Continuous D) (he : Continuous E) (hx : Continuous X)
    (hz : Near a scalar X) (h : Near a U (D-E)) (hs : Near a scalar (D+E)) :
    Near a U (step a D (step a D X) - step a E (step a E X)) :=
  step_difference hd he (step_cont hd hx a) (step_cont he hx a)
    (near_product h hs (step_diff_scalar hd he hx hz h) (step_sum_scalar hd he hx hz hs))

theorem near_one (a : ℝ) : Near a scalar 1 :=
  Eventually.of_forall fun _ => Submodule.mem_span_singleton_self _

theorem near_tangent (a : ℝ) : Near a scalar (tangent a) :=
  Eventually.of_forall fun _ => scalar.smul_mem _ (Submodule.mem_span_singleton_self _)

theorem tangent_cont (a : ℝ) : Continuous (tangent a) :=
  (continuous_id.sub continuous_const).smul continuous_const

theorem first_near (hd : Continuous D) (he : Continuous E) (h : Near a U (D-E)) :
    Near a U (firstTerm a D - firstTerm a E) := by
  have hr := (step_diff_scalar hd he continuous_const (near_one a) h).sub
    (step_diff_scalar hd he (tangent_cont a) (near_tangent a) h).shift
  rw [shift_sub] at hr
  unfold firstTerm
  rwa [sub_sub_sub_comm] at hr

theorem shift_add (a : ℝ) (X Y : Tide) : shift a (X+Y) = shift a X + shift a Y := by
  ext1 t
  exact smul_add _ _ _

theorem second_near (hd : Continuous D) (he : Continuous E) (h : Near a U (D-E))
    (hs : Near a scalar (D+E)) : Near a U (secondTerm a D-secondTerm a E) := by
  have hh := (step_twice hd he continuous_const (near_one a) h hs).sub
    (step_twice hd he (tangent_cont a) (near_tangent a) h hs).shift
  have ht := (step_sum_scalar hd he (tangent_cont a) (near_tangent a) hs).shift
  have hv := (step_diff_scalar hd he (tangent_cont a) (near_tangent a) h).shift
  rw [shift_add] at ht
  rw [shift_sub] at hv hh
  have hu : Near a scalar (firstTerm a D + firstTerm a E) := by
    have hr := (step_sum_scalar hd he continuous_const (near_one a) hs).sub ht
    unfold firstTerm
    rwa [sub_add_sub_comm]
  have hw := hh.sub (near_product hv ht (first_near hd he h) hu)
  unfold secondTerm
  rwa [sub_sub_sub_comm,sub_sub_sub_comm (step a D _)]

end Gravity.Plane.Seventh
end

noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t : ℝ} {M N : Mat 2} {D E J V C W X Y G H : Tide} {U : Space}

def Slope (a : ℝ) (G : Tide) : Prop :=
  (∀ t, a < t → DifferentiableAt ℝ G t) ∧
  Tendsto (fun t => (t-a)^2 • deriv G t) (𝓝[>] a) (𝓝 (-1))

theorem source_slope (h : VertexPair D a J V C W)
    (ha : ∀ s t, ¬ Conjugate D s t) : Slope a (sourceMatrix J C) := by
  have he (t : ℝ) (ht : a < t) :
      HasDerivAt (sourceMatrix J C) (-((J t)⁻¹ * V t * (J t)⁻¹) * C t + (J t)⁻¹ * W t) t :=
    (inv_deriv (h.1 t).1 ((Matrix.isUnit_iff_isUnit_det _).mpr (h.regular ha ht))).fun_mul
      (h.2.2.2.1 t).1
  refine ⟨fun t ht => (he t ht).differentiableAt,?_⟩
  have hj := matrix_rate (h.1 a).1 h.2.1
  rw [h.2.2.1] at hj
  have hi : ContinuousAt (fun m : Mat 2 => m⁻¹) 1 := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ (n := 1) (1 : (Mat 2)ˣ)).continuousAt
  have hu := hi.tendsto.comp hj
  have hv : Tendsto V (𝓝[>] a) (𝓝 (V a)) := (h.1 a).2.continuousAt.continuousWithinAt
  have hc : Tendsto C (𝓝[>] a) (𝓝 (C a)) := (h.2.2.2.1 a).1.continuousAt.continuousWithinAt
  have hw : Tendsto W (𝓝[>] a) (𝓝 (W a)) := (h.2.2.2.1 a).2.continuousAt.continuousWithinAt
  have hh := ((((hu.mul hv).mul hu).neg).mul hc).add (hu.mul ((time_right a).smul hw))
  simp only [h.2.2.1,h.2.2.2.2.1,inv_one,one_mul,mul_one,zero_smul,add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := (sub_pos.mpr (show a < t from ht)).ne'
  simp only [Function.comp_apply,(he t ht).deriv,inv_rescale hn (h.regular ha ht),
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,neg_mul,smul_neg,pow_two]

def Rich (D : Tide) (a : ℝ) (G : Tide) : Prop :=
  SignalCurve D a G ∧ Slope a G ∧
    ∃ B : Tide, B =ᶠ[𝓝 a] D ∧ Continuous B ∧ Expansion B a G

theorem rich (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (a : ℝ) :
    ∃ G, Rich D a G := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd hs a
  obtain ⟨J,V,C,W,h⟩ := vertex_pair he a
  have hl : D =ᶠ[𝓝 a] E := mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hx => hi hx)
  refine ⟨sourceMatrix J C,⟨h.continuous ha,?_,?_⟩,source_slope h ha,E,hl.symm,he,
    expansion h he ha⟩
  · rw [hi ht]
    exact h.source_limit he ha
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩] with b hb
  obtain ⟨P,hP⟩ := receiver_coordinates he hu ha hb.1
  obtain ⟨h₁,h₂⟩ := h.source he hu ha hb.1
  have heq := hi.mono (Icc_subset_Ioo ht.1 hb.2)
  refine ⟨h₁,fun z => ?_,P,fun p z v => ?_⟩
  · rw [flight_replace heq,h₂]
  rw [reach_eq_on (p := co a v z) (q := co b p.2 p.1) heq,latest_iff he hu ha hb.1,hP,h₂]

end Gravity.Plane.Seventh
end
