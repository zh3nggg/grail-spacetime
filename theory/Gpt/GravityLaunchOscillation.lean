import Gpt.GravityLaunchFinite
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Sharpness of the one-sided sign condition for binary records.
Use the decreasing determinant of a short Jacobi bridge as a
positive weight. A flat oscillatory Weyl profile then separates
two pointwise positively proportional vacuum waves.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
variable {X Y J V C W : Tide}

theorem det_rate (h : MatrixField D X Y) (t : ℝ) :
    HasDerivAt (fun s => (X s).det) (Y t * (X t).adjugate).trace t := by
  have he := entry_deriv (h t).1
  simp only [Matrix.det_fin_two]
  apply (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).congr_deriv
  simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Matrix.trace_fin_two,Fin.sum_univ_two]
  ring

theorem bridge_fall (h : MatrixField D X Y) (hd : Continuous D)
    (ht : t < b) (h₂ : X b = 0) (hp : 0 < (X t).det)
    (hk : 0 ≤ K) (hb : ∀ s ∈ Icc t b, ‖D s‖ ≤ K)
    (hu : K * (b-t)^2 < 1/6) :
    (Y t * (X t).adjugate).trace < 0 := by
  have hx : IsUnit (X t).det := isUnit_iff_ne_zero.mpr hp.ne'
  have h₀ (i : Fin 2) : (Y t * (X t)⁻¹) i i < 0 := by
    let x := (X t)⁻¹ *ᵥ basis i
    obtain ⟨hy,hv⟩ := h.applied hd x
    have ha : X t *ᵥ x = basis i := by
      unfold x
      rw [mulVec_mulVec,mul_nonsing_inv _ hx,one_mulVec]
    have he : X b *ᵥ x = 0 := by rw [h₂,zero_mulVec]
    have hh := short_velocity hy ht (by rw [ha]; exact basis_norm i)
      (by rw [he]; norm_num) hk hb (by linarith) (left_mem_Icc.mpr ht.le) i
    rw [hv,ha,he] at hh
    change |(Y t *ᵥ x) i - ((0 : FieldVec 2) i - basis i i)/(b-t)| ≤ _ at hh
    have hy' : (Y t *ᵥ x) i = (Y t * (X t)⁻¹) i i := by
      unfold x basis
      rw [mulVec_mulVec]
      simp
    rw [hy'] at hh
    simp only [Pi.zero_apply,basis,Pi.single_eq_same,zero_sub,neg_div,sub_neg_eq_add] at hh
    have hi : 6*K*(b-t) < 1/(b-t) := by
      rw [lt_div_iff₀ (sub_pos.mpr ht)]
      linarith
    linarith [le_trans (le_abs_self _) hh]
  have h₁ : (Y t * (X t)⁻¹).trace < 0 := by
    rw [trace_fin_two]
    exact add_neg (h₀ 0) (h₀ 1)
  have he : (X t).adjugate = (X t).det • (X t)⁻¹ := by
    calc
      _ = (X t)⁻¹ * (X t * (X t).adjugate) := (nonsing_inv_mul_cancel_left _ _ hx).symm
      _ = _ := by rw [mul_adjugate,mul_smul_comm,mul_one]
  rw [he,mul_smul_comm,trace_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg hp h₁

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
variable {X Y J V C W : Tide}

set_option maxHeartbeats 600000 in
theorem primitive_mean (h : VertexPair D a J V C W) (hd : Continuous D)
    (ha : ∀ s t, ¬ Conjugate D s t) (hab : a < b) (hL : L 1 = 0)
    (hk : 0 ≤ K) (hb : ∀ t ∈ Icc a b, ‖D t‖ ≤ K) (hu : K * (b-a)^2 < 1/6)
    {F : ℝ → ℝ} (hf : Continuous F) (h₀ : F a = 0)
    (h' : ∀ t ∈ Ioo a b, HasDerivAt F (L (D t)) t) :
    ∃ t ∈ Ioo a b, ∃ d > (0:ℝ), L (sourceMatrix J C b) = -d * F t := by
  let A := sourceMatrix J C b
  let X (s : ℝ) := C s - J s * A
  let Y (s : ℝ) := W s - V s * A
  have hX : MatrixField D X Y := h.2.2.2.1.minus h.1 A
  have hx : X a = 1 := by unfold X; rw [h.2.1,h.2.2.2.2.1,zero_mul,sub_zero]
  have hy : Y a = -A := by unfold Y; rw [h.2.2.1,h.2.2.2.2.2,one_mul,zero_sub]
  have h₂ : X b = 0 := by
    unfold X A sourceMatrix
    rw [mul_nonsing_inv_cancel_left _ _ (h.regular ha hab),sub_self]
  let R (t : ℝ) := L (Y t * (X t).adjugate) + F t * (X t).det
  let v (t : ℝ) := (Y t * (X t).adjugate).trace
  have hr (t : ℝ) : ContinuousAt R t :=
    (adj_deriv hX hL t).continuousAt.add (hf.continuousAt.mul (det_rate hX t).continuousAt)
  have he (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt R (v t * F t) t := by
    apply ((adj_deriv hX hL t).add ((h' t ht).mul (det_rate hX t))).congr_deriv
    unfold v
    ring
  obtain ⟨t,ht,he'⟩ := exists_hasDerivAt_eq_slope R (fun t => v t * F t) hab
    (fun s _ => (hr s).continuousWithinAt) he
  have hdet := det_positive hX hd ha hx h₂ (Ioo_subset_Ico_self ht)
  have hlt : K * (b-t)^2 < 1/6 := by
    refine lt_of_le_of_lt ?_ hu
    have := ht.1
    have := ht.2
    gcongr
  have hc : v t < 0 := bridge_fall hX hd ht.2 h₂ hdet hk
    (fun s hs => hb s ⟨ht.1.le.trans hs.1,hs.2⟩) hlt
  have hz : (0 : Mat 2).adjugate = 0 := adjLinear.map_zero
  have ha' : R a = -L A := by simp [R,hx,hy,h₀]
  have hb' : R b = 0 := by simp [R,h₂,hz]
  rw [ha',hb',zero_sub,neg_neg,eq_div_iff (sub_pos.mpr hab).ne'] at he'
  refine ⟨t,ht,(-v t)*(b-a),mul_pos (neg_pos.mpr hc) (sub_pos.mpr hab),?_⟩
  change L A = _
  rw [← he']
  ring

theorem short_primitive (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hg : SignalCurve D a G) (hL : L 1 = 0)
    {F : ℝ → ℝ} (hf : Continuous F) (h₀ : F a = 0)
    (h' : ∀ t > a, HasDerivAt F (L (D t)) t) :
    ∀ᶠ b in 𝓝[>] a, ∃ t ∈ Ioo a b, ∃ d > (0:ℝ), L (G b) = -d * F t := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd hs a
  obtain ⟨J,V,C,W,h⟩ := vertex_pair he a
  obtain ⟨x,hx,hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.2.le)
    he.norm.continuousOn
  have hq := ((time_right a).pow 2).const_mul ‖E x‖
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩,hg.2.2,
    hq.eventually (gt_mem_nhds (show ‖E x‖*(0:ℝ)^2 < 1/6 by norm_num))]
    with b hb' hg' hk
  obtain ⟨h₁,h₂⟩ := h.source he hu ha hb'.1
  have heq := hi.mono (Icc_subset_Ioo ht.1 hb'.2)
  have hv : G b = sourceMatrix J C b := by
    apply symmetric_ext hg'.1 h₁
    intro z
    have hh := hg'.2.1 z
    rw [flight_replace heq,h₂] at hh
    linarith
  rw [hv]
  exact primitive_mean h he ha hb'.1 hL (norm_nonneg _) (fun s hs' =>
    hb ⟨hs'.1,hs'.2.trans hb'.2.le⟩) hk hf h₀
    (fun t hu' => by rw [← heq (Ioo_subset_Icc_self hu')]; exact h' t hu'.1)

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Polynomial

def wavelet (p : ℝ[X]) (k c t : ℝ) :=
  p.eval t⁻¹ * expNegInvGlue t * Real.sin (k*t⁻¹ + c)

theorem wavelet_limit (p : ℝ[X]) (k c : ℝ) :
    Tendsto (wavelet p k c) (𝓝 0) (𝓝 0) := by
  have hh := (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm
  rw [norm_zero] at hh
  refine squeeze_zero_norm (fun t => ?_) hh
  unfold wavelet
  rw [norm_mul,Real.norm_eq_abs (Real.sin _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)

theorem wavelet_deriv (p : ℝ[X]) (k c x : ℝ) :
    HasDerivAt (wavelet p k c)
      (wavelet (X^2 * (p - Polynomial.derivative p)) k c x -
       k * wavelet (p*X^2) k (c+Real.pi/2) x) x := by
  by_cases hx : x = 0
  · subst x
    have hz (q : ℝ[X]) (d : ℝ) : wavelet q k d 0 = 0 := by simp [wavelet]
    rw [hz,hz,mul_zero,sub_zero,hasDerivAt_iff_tendsto_slope]
    apply ((wavelet_limit (p*X) k c).mono_left nhdsWithin_le_nhds).congr
    intro t
    simp [slope_def_field,wavelet,div_eq_mul_inv]
    ring
  have h₀ := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x
  have h₁ := (((hasDerivAt_inv hx).const_mul k).add_const c).sin
  apply (h₀.mul h₁).congr_deriv
  simp only [wavelet,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    ← add_assoc,Real.sin_add_pi_div_two]
  ring

theorem wavelet_smooth (p : ℝ[X]) (k c : ℝ) :
    ContDiff ℝ ∞ (wavelet p k c) := by
  apply contDiff_all_iff_nat.2 (fun n => ?_) ⊤
  induction n generalizing p c with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.mpr fun t =>
      (wavelet_deriv p k c t).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.2
      ⟨fun t => (wavelet_deriv p k c t).differentiableAt, by simp, ?_⟩
    rw [show deriv (wavelet p k c) = fun t =>
      wavelet (X^2 * (p - Polynomial.derivative p)) k c t -
      k * wavelet (p*X^2) k (c+Real.pi/2) t from funext fun t => (wavelet_deriv p k c t).deriv]
    exact (ih _ _).sub (contDiff_const.mul (ih _ _))

def ripple (d t : ℝ) : ℝ :=
  (t⁻¹)^2 * expNegInvGlue t * (Real.sin (10*t⁻¹) + d*Real.sin (10*t⁻¹)^2/2)

theorem ripple_smooth (d : ℝ) : ContDiff ℝ ∞ (ripple d) := by
  have hh : ripple d = fun t =>
      wavelet (X^2) 10 0 t + (d/4)*(((X^2:ℝ[X]).eval t⁻¹)*expNegInvGlue t -
        wavelet (X^2) 20 (Real.pi/2) t) := by
    funext t
    simp [ripple,wavelet,Real.sin_sq_eq_half_sub,Real.sin_add_pi_div_two,
      show 2*(10*t⁻¹) = 20*t⁻¹ by ring]
    ring
  rw [hh]
  exact (wavelet_smooth _ _ _).add (contDiff_const.mul
    ((expNegInvGlue.contDiff_polynomial_eval_inv_mul _).sub (wavelet_smooth _ _ _)))

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def baseline (d t : ℝ) :=
  expNegInvGlue t * ((Real.sin (10*t⁻¹) + 10*Real.cos (10*t⁻¹))/101 +
    d/4*(1 - (Real.cos (20*t⁻¹) - 20*Real.sin (20*t⁻¹))/401))

theorem baseline_cont (d : ℝ) : Continuous (baseline d) := by
  have he : baseline d = fun t =>
      (wavelet 1 10 0 t + 10*wavelet 1 10 (Real.pi/2) t)/101 +
      d/4*(expNegInvGlue t - (wavelet 1 20 (Real.pi/2) t-20*wavelet 1 20 0 t)/401) := by
    funext t
    simp [baseline,wavelet,Real.sin_add_pi_div_two]
    ring
  rw [he]
  have hc (k c : ℝ) := (wavelet_smooth 1 k c).continuous
  exact ((hc _ _).add (continuous_const.mul (hc _ _))).div_const _ |>.add
    (continuous_const.mul
      ((expNegInvGlue.contDiff (n := ⊤)).continuous.sub
      (((hc _ _).sub (continuous_const.mul (hc _ _))).div_const _)))

theorem baseline_deriv (d : ℝ) (ht : 0 < t) :
    HasDerivAt (baseline d) (ripple d t) t := by
  have h₀ : HasDerivAt expNegInvGlue ((t⁻¹)^2*expNegInvGlue t) t := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  have ha := (hasDerivAt_inv ht.ne').const_mul 10
  have hb := (hasDerivAt_inv ht.ne').const_mul 20
  have hc := (ha.sin.add (ha.cos.const_mul 10)).div_const 101
  have hd := ((hb.cos.sub (hb.sin.const_mul 20)).div_const 401).const_sub 1
  apply (h₀.mul (hc.add (hd.const_mul (d/4)))).congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,ripple,Real.sin_sq_eq_half_sub,show 2*(10*t⁻¹) = 20*t⁻¹ by ring]
  ring

theorem baseline_sign (ht : 0 < t) :
    0 < baseline 1 t ∧ baseline (-1) t < 0 := by
  have hx := abs_le.mp (Real.abs_sin_le_one (10*t⁻¹))
  have hy := abs_le.mp (Real.abs_cos_le_one (10*t⁻¹))
  have hv := abs_le.mp (Real.abs_sin_le_one (20*t⁻¹))
  have hw := abs_le.mp (Real.abs_cos_le_one (20*t⁻¹))
  constructor
  · exact mul_pos (expNegInvGlue.pos_of_pos ht) (by linarith)
  exact mul_neg_of_pos_of_neg (expNegInvGlue.pos_of_pos ht) (by linarith)

theorem ripple_prop (t : ℝ) : ∃ c > (0:ℝ), ripple (-1) t = c*ripple 1 t := by
  have hx := abs_le.mp (Real.abs_sin_le_one (10*t⁻¹))
  have hp : 0 < 1+Real.sin (10*t⁻¹)/2 := by linarith
  have hq : 0 < 1-Real.sin (10*t⁻¹)/2 := by linarith
  refine ⟨_,div_pos hq hp,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne']
  unfold ripple
  ring

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def flicker (M : Mat 2) (d t : ℝ) := ripple d t • M

theorem flicker_mean (hs : M.IsSymm) (hl : L 1 = 0) (hm : L M = 1)
    (hg : SignalCurve (flicker M d) 0 G) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ t ∈ Ioo (0:ℝ) b, ∃ k > (0:ℝ), L (G b) = -k * baseline d t := by
  apply short_primitive (D := flicker M d) ((ripple_smooth d).continuous.smul continuous_const)
    (polarized_symm hs (ripple d)) hg hl (baseline_cont d) (by simp [baseline])
  intro t ht
  rw [flicker,map_smul,hm,smul_eq_mul,mul_one]
  exact baseline_deriv d ht

theorem flicker_test (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0) :
    ∃ z, ∀ᶠ b in 𝓝[>] (0:ℝ), ¬ contrast (flicker M 1) 0 b z ∧
      contrast (flicker M (-1)) 0 b z := by
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  let L : Mat 2 →ₗ[ℝ] ℝ := p.comp freePart
  have he : freePart M = M := by simp [freePart_apply,halfTrace_apply,hz]
  have hl : L 1 = 0 := by simp [L]
  have hm : L M = 1 := by simp [L,he,hp]
  obtain ⟨z,hz'⟩ := contrast_linear hl
  obtain ⟨G,hG⟩ := signal_curve (D := flicker M 1) ((ripple_smooth 1).continuous.smul continuous_const)
    (polarized_symm hs (ripple 1)) 0
  obtain ⟨H,hH⟩ := signal_curve (D := flicker M (-1)) ((ripple_smooth (-1)).continuous.smul continuous_const)
    (polarized_symm hs (ripple (-1))) 0
  refine ⟨z,?_⟩
  filter_upwards [hG.2.2,hH.2.2,flicker_mean hs hl hm hG,flicker_mean hs hl hm hH]
    with b hb hc hu hv
  obtain ⟨s,hs',k,hk,h₁⟩ := hu
  obtain ⟨t,ht',m,hm',h₂⟩ := hv
  rw [contrast_iff hb,contrast_iff hc]
  constructor
  · rw [← sub_pos,hz' _ hb.1,h₁]
    exact not_lt.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) (baseline_sign hs'.1).1).le
  rw [← sub_pos,hz' _ hc.1,h₂]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hm') (baseline_sign ht'.1).2

theorem smooth_exception :
    ∃ D E : Tide, VacuumProfile D ∧ VacuumProfile E ∧
      (∀ t, SameRay (D t) (E t)) ∧ Oriented D E ∧
      (∃ z, ∀ᶠ b in 𝓝[>] (0:ℝ), ¬ BinaryBook D E (four z) 0 b) ∧ ¬ EveryFinite D E 0 := by
  let M : Mat 2 := !![1,0;0,-1]
  have hs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : M.trace = 0 := by norm_num [M,trace_fin_two]
  have hm : M ≠ 0 := by
    intro he
    have hh := congrArg (fun N => N 0 0) he
    norm_num [M] at hh
  have hh (t) : SameRay (flicker M 1 t) (flicker M (-1) t) := by
    obtain ⟨c,hc,he⟩ := ripple_prop t
    exact ⟨c,hc,by rw [flicker,flicker,he,smul_smul]⟩
  obtain ⟨z,hz'⟩ := flicker_test hs hz hm
  have hi : ∀ᶠ b in 𝓝[>] (0:ℝ), ¬ BinaryBook (flicker M 1) (flicker M (-1)) (four z) 0 b :=
    hz'.mono fun _ hv hb => hv.1 (hb.symm.contrast hv.2)
  refine ⟨flicker M 1,flicker M (-1),vacuum_polarized hs hz (ripple_smooth 1),
    vacuum_polarized hs hz (ripple_smooth (-1)),hh,?_,⟨z,hi⟩,?_⟩
  · intro t
    apply subset_closure
    obtain ⟨c,hc,he⟩ := hh t
    exact ⟨c,hc,by rw [he,map_smul]⟩
  exact fun h => (h (four z) (by simp [four])).frequently hi

end Gravity.Plane.Grid
end

/-!
For the converse it is enough for one of the two Weyl profiles to
avoid sign oscillation. The other profile can be merely continuous.
The preceding witness shows failure if both are only smooth.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem SameRay.value (h : SameRay (freePart A) (freePart B)) (hl : L 1 = 0) :
    ∃ d > (0:ℝ), L B = d*L A := by
  obtain ⟨d,hp,he⟩ := h
  refine ⟨d,hp,?_⟩
  have hh := congrArg L he
  simpa [freePart_apply,hl] using hh

theorem Oriented.closed_side (h : Oriented D E) (he : Continuous E)
    (hl : L 1 = 0) {r : ℝ} (hh : ∀ t ∈ Ioo a r, 0 ≤ L (D t)) :
    ∀ t ∈ Ioo a r, 0 ≤ L (E t) := by
  intro t ht
  by_contra! hn
  have hc := L.continuous_of_finiteDimensional.comp he
  obtain ⟨s,h₁,h₂,h₃⟩ := Dense.inter_nhds_nonempty h
    (inter_mem (Ioo_mem_nhds ht.1 ht.2) (hc.continuousAt.eventually (gt_mem_nhds hn)))
  obtain ⟨d,hp,hq⟩ := SameRay.value h₁ hl
  exact not_lt.mpr (show 0 ≤ L (E s) from hq.symm ▸ mul_nonneg hp.le (hh s h₂)) h₃

theorem Oriented.negative_primitive (h : Oriented D E) (he : Continuous E)
    (hl : L 1 = 0) (hh : ∀ᶠ t in 𝓝[>] a, L (D t) < 0) :
    ∀ᶠ b in 𝓝[>] a, (∫ t in a..b, L (E t)) < 0 := by
  obtain ⟨r,hr,hf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  have ha := h.closed_side (a := a) (r := r) he (L := -L) (by simp [hl])
    (fun t ht => by simpa using (show L (D t) ≤ 0 from (hf ht).le))
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,Subset.rfl⟩] with b hb
  obtain ⟨t,ht,hu⟩ := Dense.exists_between h hb.1
  obtain ⟨d,hp,hq⟩ := SameRay.value ht hl
  have hi : L (E t) < 0 := by
    rw [hq]
    exact mul_neg_of_pos_of_neg hp (hf ⟨hu.1,hu.2.trans hb.2⟩)
  have hc : Continuous (fun t => L (E t)) := L.continuous_of_finiteDimensional.comp he
  have hx := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => 0) hb.1 hc.continuousOn continuousOn_const
    (fun s hs => by simpa using ha s ⟨hs.1,hs.2.trans_lt hb.2⟩) ⟨t,Ioo_subset_Icc_self hu,hi⟩
  simpa using hx

theorem Oriented.one_sided (h : Oriented D E) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (ha : OneSide D a) :
    EveryFinite D E a := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  apply (finite_signs hG hH).mpr
  intro L hl
  unfold Settled
  rcases ha L hl with hi|hi
  · let F (t : ℝ) := ∫ s in a..t, L (E s)
    have hc : Continuous (fun t => L (E t)) := L.continuous_of_finiteDimensional.comp he
    have hu (t : ℝ) : HasDerivAt F (L (E t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have hv : Continuous F := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
    obtain ⟨r,hr,hf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.negative_primitive he hl hi)
    filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,Subset.rfl⟩,
      sign_negative hd hs hG hl hi,short_primitive he ht hH hl hv (by simp [F])
        (fun t _ => hu t)] with b hb hp hq
    obtain ⟨t,ht',d,hp',he'⟩ := hq
    refine iff_of_true hp ?_
    rw [he']
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp') (hf ⟨ht'.1,ht'.2.trans hb.2⟩)
  obtain ⟨r,hr,hf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hi
  have hj : ∀ᶠ t in 𝓝[>] a, 0 ≤ L (E t) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,fun t ht' => h.closed_side he hl
      (fun s hs' => hf hs') t ht'⟩
  filter_upwards [sign_nonneg hd hs hG hl hi,sign_nonneg he ht hH hl hj] with b hp hq
  exact iff_of_false hp hq

theorem one_analytic_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (htm : Dense T)
    (hu : ∀ t ∈ T, AnalyticAt ℝ (fun x => freePart (D x)) t) :
    (∀ a ∈ T, EveryFinite D E a) ↔ Oriented D E :=
  ⟨oriented_of_dense hd hs he ht htm,fun h t ht' =>
    h.one_sided hd hs he ht (oneSide_analytic (hu t ht'))⟩

end Gravity.Plane.Grid
end

/-!
Sharpness of the four stations. Three transverse locations can
test only an affine term and one scalar curvature coefficient.
For any finite set of fixed vertical launch coordinates that
coefficient is dominated by the universal 1/h term.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
variable {U : Set Shot}

def radialAt (u : StationPoint) : Mat 2 →ₗ[ℝ] ℝ where
  toFun A := (u ⬝ᵥ (A *ᵥ u))/(u ⬝ᵥ u)
  map_add' A B := by rw [add_mulVec,dotProduct_add,add_div]
  map_smul' t A := by rw [smul_mulVec,dotProduct_smul,RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_div_assoc]

theorem radial_one {u : StationPoint} (hu : u ≠ 0) : radialAt u 1 = 1 := by
  change (u ⬝ᵥ ((1:Mat 2) *ᵥ u))/(u ⬝ᵥ u) = _
  rw [one_mulVec,div_self (dotProduct_self_eq_zero.ne.mpr hu)]

theorem radial_perp {u : StationPoint} (hu : u ≠ 0) {W : Mat 2}
    (hw : u ⬝ᵥ (W *ᵥ u) = 0) (v : StationPoint) :
    ∃ r : StationPoint, u ⬝ᵥ r = 0 ∧ v ⬝ᵥ r = v ⬝ᵥ (W *ᵥ v) := by
  let c := (u ⬝ᵥ v)/(u ⬝ᵥ u)
  let d := v-c • u
  have hc : u ⬝ᵥ d = 0 := by
    rw [show d = v-c • u from rfl,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (dotProduct_self_eq_zero.ne.mpr hu)).symm
  by_cases hd : d = 0
  · have he := sub_eq_zero.mp hd
    exact ⟨0,by simp,by rw [dotProduct_zero,he,mulVec_smul,dotProduct_smul,smul_dotProduct,hw]; simp⟩
  have hh : v ⬝ᵥ d ≠ 0 := by
    rw [show v ⬝ᵥ d = d ⬝ᵥ d by
      conv_rhs => lhs; rw [show d = v-c • u from rfl]
      rw [sub_dotProduct,smul_dotProduct,hc,smul_zero,sub_zero]]
    exact dotProduct_self_eq_zero.ne.mpr hd
  refine ⟨((v ⬝ᵥ (W *ᵥ v))/(v ⬝ᵥ d)) • d,?_,?_⟩
  · rw [dotProduct_smul,hc,smul_zero]
  rw [dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hh]

theorem three_reduce {x y : StationPoint} (h : x ≠ y) (z : StationPoint) (A : Mat 2) :
    VanishesModuloAffine {x,y,z} (A - (radialAt (y-x) A) • (1:Mat 2)) := by
  let W := A - (radialAt (y-x) A) • (1:Mat 2)
  have he : y-x ≠ 0 := sub_ne_zero.mpr h.symm
  have hw : (y-x) ⬝ᵥ (W *ᵥ (y-x)) = 0 := by
    unfold W
    rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (dotProduct_self_eq_zero.ne.mpr he)).symm
  obtain ⟨r,hu,hv⟩ := radial_perp he hw (z-x)
  refine ⟨-(x ⬝ᵥ (W *ᵥ x))-x ⬝ᵥ r,r + W *ᵥ x + Wᵀ *ᵥ x,?_⟩
  intro p hp
  have hi : (p-x) ⬝ᵥ r = (p-x) ⬝ᵥ (W *ᵥ (p-x)) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · simp
    · exact hu.trans hw.symm
    exact hv
  change p ⬝ᵥ (W *ᵥ p) = _
  have hx : p ⬝ᵥ (Wᵀ *ᵥ x) = x ⬝ᵥ (W *ᵥ p) := by
    rw [Matrix.dotProduct_mulVec p Wᵀ,Matrix.vecMul_transpose,dotProduct_comm]
  simp only [sub_dotProduct,mulVec_sub,dotProduct_sub] at hi
  rw [dotProduct_add,dotProduct_add,hx]
  linarith

theorem upto_three (h : S.encard ≤ 3) : ∃ L : Mat 2 →ₗ[ℝ] ℝ, L 1 = 1 ∧
    ∀ A : Mat 2, VanishesModuloAffine S (A - L A • (1:Mat 2)) := by
  have hu : 3 ≤ (Set.univ : Set StationPoint).encard := by
    rw [Set.encard_eq_top_iff.mpr (Set.infinite_univ (α := StationPoint))]
    exact le_top
  obtain ⟨R,hr,_,he⟩ := Set.exists_superset_subset_encard_eq (subset_univ S) h hu
  obtain ⟨x,y,z,hx,_,_,rfl⟩ := Set.encard_eq_three.mp he
  refine ⟨_,radial_one (sub_ne_zero.mpr hx.symm),fun A => ?_⟩
  obtain ⟨c,w,hcw⟩ := three_reduce hx z A
  exact ⟨c,w,fun p hp => hcw _ (hr hp)⟩

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
variable {U : Set Shot}

theorem answerMatch.trans (h : answerMatch U A B) (h' : answerMatch U B M) :
    answerMatch U A M := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := h'
  exact ⟨P.trans Q,fun s => (hP s).trans (hQ _)⟩

theorem answerMatch.symm (h : answerMatch U A B) : answerMatch U B A := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P.symm,fun s => by rw [hP,P.apply_symm_apply]⟩

theorem answer_shift (hh : VanishesModuloAffine (Prod.fst '' U) (A - B)) :
    answerMatch U A B := by
  obtain ⟨c,v,hv⟩ := hh
  let W := A-B
  let r : Level := ![-c/2,(W 0 0-v 0-c)/2,(W 1 1-v 1-c)/2]
  let P : Level ≃ Level :=
    ⟨fun s => s+r,fun y => y-r,fun s => add_sub_cancel_right s r,fun s => sub_add_cancel s r⟩
  refine ⟨P,fun s => ?_⟩
  ext i
  let z := i.val.1
  have he := hv z (mem_image_of_mem Prod.fst i.property)
  rw [sub_mulVec,dotProduct_sub] at he
  have hi : level A s z = level B (s+r) z := by
    rw [level,level,dotProduct_add]
    simp [bary,residue,W,r,dotProduct,mulVec,Fin.sum_univ_succ] at he ⊢
    linear_combination -he/2
  exact iff_of_eq (congrArg (fun t => i.val.2 ≤ t) hi)

theorem scalar_tests (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hl : L 1 = 1) :
    SameTests a (fun b => L (G b) • (1:Mat 2)) (fun b => L (H b) • (1:Mat 2)) := by
  rintro f ⟨p,c,hp⟩
  unfold Settled
  simp only [hp,map_smul,smul_eq_mul]
  by_cases hn : p 1 = 0
  · simp [hn]
  let r : Mat 2 →ₗ[ℝ] ℝ := p.comp (L.smulRight (1 : Mat 2))
  have hr : r 1 ≠ 0 := by simpa [r,hl] using hn
  filter_upwards [same_sign_limit (scaled_test hg r c) (scaled_test hh r c) hr,
    self_mem_nhdsWithin] with b hb hc
  rw [mul_pos_iff_of_pos_left (sub_pos.mpr (show a < b from hc)),
    mul_pos_iff_of_pos_left (sub_pos.mpr (show a < b from hc))] at hb
  simpa only [r,LinearMap.comp_apply,LinearMap.smulRight_apply,map_smul,smul_eq_mul] using hb

theorem three_stations (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (a : ℝ)
    (hf : U.Finite) (hu : (Prod.fst '' U).encard ≤ 3) :
    ∀ᶠ b in 𝓝[>] a, BinaryBook D E U a b := by
  obtain ⟨L,hl,h⟩ := upto_three hu
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  filter_upwards [hG.2.2,hH.2.2,(scalar_tests hG hH hl).faces hf] with b hb hc hi
  exact book_from_match hb hc ((answer_shift (h _)).trans (hi.trans (answer_shift (h _)).symm))

theorem four_minimum (n : ℕ) :
    (∃ (D E : Tide) (U : Set Shot), VacuumProfile D ∧ VacuumProfile E ∧
      (∀ t, SameRay (D t) (E t)) ∧ U.encard ≤ (n:ENat) ∧
      ∀ᶠ b in 𝓝[>] (0:ℝ), ¬ BinaryBook D E U 0 b) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨D,E,U,hd,he,_,hu,hb⟩
    by_contra! h
    have hc : (Prod.fst '' U).encard ≤ 3 :=
      ((Set.encard_image_le Prod.fst U).trans hu).trans (by exact_mod_cast (show n ≤ 3 by omega))
    exact (three_stations hd.1.continuous hd.2.1 he.1.continuous he.2.1 0
      (Set.finite_of_encard_le_coe hu) hc).frequently hb
  intro hn
  obtain ⟨D,E,hd,he,h,_,⟨z,hz⟩,_⟩ := smooth_exception
  refine ⟨D,E,four z,hd,he,h,?_,hz⟩
  unfold four
  calc
    _ ≤ _ := encard_insert_le _ _
    _ ≤ _ := add_le_add_left (encard_insert_le _ _) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1
    _ = (4:ENat) := by rw [encard_singleton]; norm_num
    _ ≤ _ := by exact_mod_cast hn

end Gravity.Plane.Grid
end
