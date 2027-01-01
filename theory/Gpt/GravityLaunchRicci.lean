import Gpt.GravityLaunchVacuum
import Gpt.GravityAuditPlaneRiemann

/-!
# Recovering Einstein sources without identifying reception phases

The main statements are `corrected_limit`, `recovered_region`,
`energy_sampling_iff`, `hidden_energy` and `energy_array_optimum`.
The proof first treats C² profiles without a sign restriction,
then specializes to smooth, nonnegative, conserved radiation.
-/

/-!
The trace is recovered from a third-order term in the longitudinal
threshold. No clock synchronisation between the two receiving events
is needed. The first calculation uses the source Jacobi matrices on
a regular patch. It requires a quadratic expansion of the tide only
at the launch time.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t : ℝ} {M P Q : Mat 2} {D E J V C W G : ℝ → Mat 2}

theorem primitive_coeff {f f' : ℝ → Mat 2} (n : ℕ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hz : f a = 0)
    (h : Tendsto (fun t => ((t-a)^n)⁻¹ • f' t) (𝓝[>] a) (𝓝 M)) :
    Tendsto (fun t => ((t-a)^(n+1))⁻¹ • f t) (𝓝[>] a)
      (𝓝 (((n:ℝ)+1)⁻¹ • M)) := by
  have hg (t : ℝ) : HasDerivAt (fun s => (s-a)^(n+1)) (((n:ℝ)+1)*(t-a)^n) t := by
    apply (((hasDerivAt_id' t).sub_const a).pow (n+1)).congr_deriv
    simp
  apply matrix_lhopital hf hg (fun t ht => by have := sub_pos.mpr ht; positivity)
    hz (by simp)
  apply ((tendsto_const_nhds (x := ((n:ℝ)+1)⁻¹)).smul h).congr'
  exact Eventually.of_forall fun t => by simp only [smul_smul,mul_inv]

def HasQuadraticProfile (D : ℝ → Mat 2) (a : ℝ) (P Q : Mat 2) : Prop :=
  Tendsto (fun t => ((t-a)^2)⁻¹ • (D t - D a - (t-a) • P))
    (𝓝[>] a) (𝓝 ((1/2:ℝ) • Q))

theorem quadratic_profile (hd : ContDiff ℝ 2 D) (a : ℝ) :
    HasQuadraticProfile D a (deriv D a) (deriv (deriv D) a) := by
  have hc := hd.differentiable (by simp)
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv] at hd
  have hv := hd.2.2.differentiable (by simp)
  have he (t : ℝ) : HasDerivAt
      (fun s => D s - D a - (s-a) • deriv D a) (deriv D t - deriv D a) t := by
    apply (((hc t).hasDerivAt.sub_const (D a)).sub
      (((hasDerivAt_id' t).sub_const a).smul (hasDerivAt_const t (deriv D a)))).congr_deriv
    simp
    rfl
  have ht := matrix_rate ((hv a).hasDerivAt.sub_const (deriv D a)) (sub_self _)
  have hh := primitive_coeff (a := a) 1 he (by simp) (M := deriv (deriv D) a)
    (by simp only [pow_one]; exact ht)
  unfold HasQuadraticProfile
  norm_num at hh ⊢
  exact hh

theorem HasQuadraticProfile.localize (h : HasQuadraticProfile D a P Q)
    (he : D =ᶠ[𝓝 a] E) : HasQuadraticProfile E a P Q := by
  unfold HasQuadraticProfile at *
  apply h.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht,he.eq_of_nhds]

theorem VertexPair.position_coeff (h : VertexPair D a J V C W) :
    Tendsto (fun t => ((t-a)^2)⁻¹ • (C t - 1)) (𝓝[>] a) (𝓝 ((-(1/2):ℝ) • D a)) := by
  have hw := matrix_rate (h.2.2.2.1 a).2 h.2.2.2.2.2
  rw [h.2.2.2.2.1,mul_one] at hw
  have hh := primitive_coeff (a := a) (f' := W) 1
    (fun t => (h.2.2.2.1 t).1.sub_const 1) (by rw [h.2.2.2.2.1,sub_self])
    (M := -D a) (by simpa only [pow_one] using hw)
  norm_num [smul_neg,neg_smul] at hh ⊢
  exact hh

def speedDefect (W : ℝ → Mat 2) (a : ℝ) (M P : Mat 2) (t : ℝ) : Mat 2 :=
  W t + (t-a) • M + ((t-a)^2/2) • P

theorem VertexPair.speed_coeff (h : VertexPair D a J V C W) (hd : Continuous D)
    (hq : HasQuadraticProfile D a P Q) :
    Tendsto (fun t => ((t-a)^3)⁻¹ • speedDefect W a (D a) P t) (𝓝[>] a)
      (𝓝 ((1/6:ℝ) • (D a * D a - Q))) := by
  let f' (t : ℝ) := -(D t * (C t - 1)) - (D t - D a - (t-a) • P)
  have he (t : ℝ) : HasDerivAt (speedDefect W a (D a) P) (f' t) t := by
    have hh := (hasDerivAt_id' t).sub_const a
    apply (((h.2.2.2.1 t).2.add (hh.smul (hasDerivAt_const t (D a)))).add
      (((hh.pow 2).div_const 2).smul (hasDerivAt_const t P))).congr_deriv
    simp only [f',mul_sub,mul_one]
    module
  have ht : Tendsto D (𝓝[>] a) (𝓝 (D a)) := hd.continuousWithinAt
  have hc := (ht.mul h.position_coeff).neg.sub hq
  have hg : Tendsto (fun t => ((t-a)^2)⁻¹ • f' t) (𝓝[>] a)
      (𝓝 ((1/2:ℝ) • (D a * D a - Q))) := by
    rw [Matrix.mul_smul,show -((-(1/2):ℝ) • (D a * D a)) - (1/2:ℝ) • Q =
      (1/2:ℝ) • (D a * D a - Q) by module] at hc
    exact hc.congr' (Eventually.of_forall fun t => by
      dsimp only [f']
      conv_rhs => rw [smul_sub,smul_neg]
      rw [Matrix.mul_smul])
  have hi := primitive_coeff 2 he (by simp [speedDefect,h.2.2.2.2.2]) hg
  rw [smul_smul] at hi
  norm_num at hi ⊢
  exact hi

def vertexRemainder (J C : ℝ → Mat 2) (a t : ℝ) := (t-a) • C t - J t

def jacobiExcess (J C : ℝ → Mat 2) (a : ℝ) (M P : Mat 2) (t : ℝ) :=
  vertexRemainder J C a t + ((t-a)^3/3) • M + ((t-a)^4/12) • P

theorem VertexPair.excess_coeff (h : VertexPair D a J V C W) (hd : Continuous D)
    (hq : HasQuadraticProfile D a P Q) :
    Tendsto (fun t => ((t-a)^5)⁻¹ • jacobiExcess J C a (D a) P t) (𝓝[>] a)
      (𝓝 ((1/30:ℝ) • (D a * D a) - (1/60:ℝ) • Q)) := by
  let f' (t : ℝ) := C t + (t-a) • W t - V t + (t-a)^2 • D a + ((t-a)^3/3) • P
  let f'' (t : ℝ) := (2:ℝ) • speedDefect W a (D a) P t - D t * vertexRemainder J C a t
  have he (t : ℝ) : HasDerivAt (jacobiExcess J C a (D a) P) (f' t) t := by
    have hh := (hasDerivAt_id' t).sub_const a
    apply ((((hh.smul (h.2.2.2.1 t).1).sub (h.1 t).1).add
      (((hh.pow 3).div_const 3).smul (hasDerivAt_const t (D a)))).add
      (((hh.pow 4).div_const 12).smul (hasDerivAt_const t P))).congr_deriv
    unfold f'
    module
  have he' (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have hh := (hasDerivAt_id' t).sub_const a
    apply (((((h.2.2.2.1 t).1.add (hh.smul (h.2.2.2.1 t).2)).sub (h.1 t).2).add
      ((hh.pow 2).smul (hasDerivAt_const t (D a)))).add
      (((hh.pow 3).div_const 3).smul (hasDerivAt_const t P))).congr_deriv
    simp only [f'',speedDefect,vertexRemainder,mul_sub,Matrix.mul_smul]
    module
  have ht : Tendsto D (𝓝[>] a) (𝓝 (D a)) := hd.continuousWithinAt
  have hh := ((tendsto_const_nhds (x := (2:ℝ))).smul (h.speed_coeff hd hq)).sub
    (ht.mul (h.remainder hd))
  have hi : Tendsto (fun t => ((t-a)^3)⁻¹ • f'' t) (𝓝[>] a)
      (𝓝 ((2:ℝ) • ((1/6:ℝ) • (D a * D a - Q)) - (-(1/3):ℝ) • (D a * D a))) := by
    rw [Matrix.mul_smul] at hh
    exact hh.congr' (Eventually.of_forall fun t => by
      dsimp only [f'',vertexRemainder]
      conv_rhs => rw [smul_sub]
      rw [smul_comm (2:ℝ),Matrix.mul_smul])
  have hv := primitive_coeff 3 he' (by simp [f',h.2.2.2.2.1,h.2.2.1]) hi
  have hw := primitive_coeff 4 he (by simp [jacobiExcess,vertexRemainder,h.2.1]) hv
  convert hw using 2
  module

end Gravity.Plane
end

/-!
The source Hessian and the next clock-independent coefficient.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t : ℝ} {M P Q : Mat 2} {D E J V C W G : ℝ → Mat 2}

def sourceTail (a : ℝ) (G : ℝ → Mat 2) (M P : Mat 2) (t : ℝ) :=
  ((t-a)^2)⁻¹ • (regularPart a G t + (1/3:ℝ) • M + ((t-a)/12) • P)

theorem tail_product (hu : IsUnit (J t).det) (ht : a < t) (M P : Mat 2) :
    ((t-a)^5)⁻¹ • jacobiExcess J C a M P t -
      (((t-a)^2)⁻¹ • (C t - 1) - ((t-a)^3)⁻¹ • vertexRemainder J C a t) *
        regularPart a (sourceMatrix J C) t =
    sourceTail a (sourceMatrix J C) M P t := by
  let d := t-a
  have hn := (sub_pos.mpr ht).ne'
  let X := d⁻¹ • J t
  let N := regularPart a (sourceMatrix J C) t
  have he : ((t-a)^2)⁻¹ • (C t - 1) - ((t-a)^3)⁻¹ • vertexRemainder J C a t =
      ((t-a)^2)⁻¹ • (X - 1) := by
    ext i j
    simp only [X,d,vertexRemainder,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp
    ring
  have hh : vertexRemainder J C a t = (t-a)^3 • (X * N) := by
    unfold X N d regularPart sourceMatrix
    rw [Matrix.smul_mul,Matrix.mul_smul,mul_sub,mul_nonsing_inv_cancel_left _ _ hu,
      Matrix.mul_smul,mul_one]
    ext i j
    simp only [vertexRemainder,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp
  rw [he,Matrix.smul_mul,sub_mul,one_mul,jacobiExcess,hh,sourceTail]
  change ((t-a)^5)⁻¹ • ((t-a)^3 • (X * N) + ((t-a)^3/3) • M + ((t-a)^4/12) • P) -
    ((t-a)^2)⁻¹ • (X * N - N) = ((t-a)^2)⁻¹ • (N + (1/3:ℝ) • M + ((t-a)/12) • P)
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ring

def thirdCoeff (M Q : Mat 2) := (-(1/45):ℝ) • (M * M) - (1/60:ℝ) • Q

theorem VertexPair.tail_limit (h : VertexPair D a J V C W) (hd : Continuous D)
    (ha : ∀ s t, ¬ Conjugate D s t) (hq : HasQuadraticProfile D a P Q) :
    Tendsto (sourceTail a (sourceMatrix J C) (D a) P) (𝓝[>] a) (𝓝 (thirdCoeff (D a) Q)) := by
  have hh := (h.excess_coeff hd hq).sub
    ((h.position_coeff.sub (h.remainder hd)).mul (h.source_limit hd ha))
  have he : (1/30:ℝ) • (D a * D a) - (1/60:ℝ) • Q -
      ((-(1/2):ℝ) • D a - (-(1/3):ℝ) • D a) * ((-(1/3):ℝ) • D a) =
      thirdCoeff (D a) Q := by
    simp only [thirdCoeff,sub_mul,Matrix.smul_mul,Matrix.mul_smul]
    module
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact tail_product (C := C) (h.regular ha ht) ht (D a) P

theorem signal_with_tail (hd : ContDiff ℝ 2 D) (hs : ∀ t, (D t).IsSymm) (a : ℝ) :
    ∃ G, SignalCurve D a G ∧
      Tendsto (sourceTail a G (D a) (deriv D a)) (𝓝[>] a)
        (𝓝 (thirdCoeff (D a) (deriv (deriv D) a))) := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd.continuous hs a
  obtain ⟨J,V,C,W,h⟩ := vertex_pair he a
  have hl : D =ᶠ[𝓝 a] E := mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hx => hi hx)
  refine ⟨sourceMatrix J C,⟨h.continuous ha,?_,?_⟩,?_⟩
  · rw [hi ht]
    exact h.source_limit he ha
  · filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩] with b hb
    obtain ⟨P,hP⟩ := receiver_coordinates he hu ha hb.1
    obtain ⟨h₁,h₂⟩ := h.source he hu ha hb.1
    have heq := hi.mono (Icc_subset_Ioo ht.1 hb.2)
    refine ⟨h₁,fun z => ?_,P,fun p z v => ?_⟩
    · rw [flight_replace heq,h₂]
    rw [reach_eq_on (p := co a v z) (q := co b p.2 p.1) heq,latest_iff he hu ha hb.1,hP,h₂]
  rw [hi ht]
  exact h.tail_limit he ha ((quadratic_profile hd a).localize hl)

end Gravity.Plane
end

/-!
The trace term is visible wherever the trace-free tidal part is
nonzero. Half the trace of the fitted Hessian determines the time
scale required by the next term, without observing the reception time.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t : ℝ} {M P Q : Mat 2} {D E G H : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ}

theorem free_square (h : M.IsSymm) :
    freePart (M * M) = (2 * halfTrace M) • freePart M := by
  have hh : M 1 0 = M 0 1 := h.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [freePart_apply,halfTrace_apply,Matrix.mul_apply,trace_fin_two,Fin.sum_univ_two,hh]
    <;> ring

def correctedRead (W V A : Mat 2) : Mat 2 :=
  (halfTrace A)^3 • freePart A + ((halfTrace A)^2/3) • W + (halfTrace A/12) • V

def correction (M P : Mat 2) (h r : ℝ) (Z : Mat 2) : Mat 2 :=
  let z := 1+h^2*r
  z^3 • freePart Z - (z^2*r/3) • freePart M - (h*z*(1+z)*r/12) • freePart P

theorem corrected_formula (G : ℝ → Mat 2) (M P : Mat 2) (ht : a < t) :
    correctedRead (freePart M) (freePart P) (G t) =
      correction M P (t-a) (halfTrace (regularPart a G t)) (sourceTail a G M P t) := by
  let h := t-a
  let τ := halfTrace (G t)
  let r := halfTrace (regularPart a G t)
  let Z := sourceTail a G M P t
  have hn : h ≠ 0 := (sub_pos.mpr ht).ne'
  have he : h*τ = 1+h^2*r := by
    unfold τ
    conv_lhs => rw [regular_decomposition G ht]
    rw [map_add,map_smul,map_smul,halfTrace_one,smul_eq_mul,smul_eq_mul]
    change h*(h⁻¹*1 + h*r) = _
    field_simp
  have hg : h^2 • Z = regularPart a G t + (1/3:ℝ) • M + (h/12) • P :=
    smul_inv_smul₀ (pow_ne_zero 2 hn) _
  have hx : freePart (G t) =
      h^3 • freePart Z - (h/3) • freePart M - (h^2/12) • freePart P := by
    have hu := congrArg freePart hg
    rw [map_smul,map_add,map_add,map_smul,map_smul] at hu
    have hv := congrArg freePart (regular_decomposition G ht)
    rw [map_add,map_smul,freePart_one,smul_zero,zero_add,map_smul] at hv
    rw [hv]
    have hi : freePart (regularPart a G t) =
        h^2 • freePart Z - (1/3:ℝ) • freePart M - (h/12) • freePart P := by
      rw [hu]
      module
    rw [hi]
    change h • _ = _
    module
  have hi : 1 - h*τ = -(h^2*r) := by linarith
  unfold correctedRead
  rw [hx]
  calc
    _ = (h*τ)^3 • freePart Z + (τ^2*(1-h*τ)/3) • freePart M +
          (τ*(1-h*τ)*(1+h*τ)/12) • freePart P := by unfold τ; module
    _ = (h*τ)^3 • freePart Z - ((h*τ)^2*r/3) • freePart M -
          (h*(h*τ)*(1+h*τ)*r/12) • freePart P := by rw [hi]; module
    _ = _ := by rw [he]; rfl

theorem correction_zero (h : M.IsSymm) (P Q : Mat 2) :
    correction M P 0 (halfTrace ((-(1/3):ℝ) • M)) (thirdCoeff M Q) =
      (halfTrace M / 15) • freePart M - (1/60:ℝ) • freePart Q := by
  simp only [correction,thirdCoeff,map_smul,map_sub,free_square h,smul_eq_mul]
  module

theorem SignalCurve.corrected_limit (h : SignalCurve D a G)
    (hs : (D a).IsSymm) (ht : Tendsto (sourceTail a G (D a) P) (𝓝[>] a)
      (𝓝 (thirdCoeff (D a) Q))) :
    Tendsto (fun b => correctedRead (freePart (D a)) (freePart P) (G b)) (𝓝[>] a)
      (𝓝 ((halfTrace (D a) / 15) • freePart (D a) - (1/60:ℝ) • freePart Q)) := by
  have hp := freePart.continuous_of_finiteDimensional
  have hc : Continuous (fun x : ℝ × ℝ × Mat 2 => correction (D a) P x.1 x.2.1 x.2.2) := by
    unfold correction
    fun_prop
  have hr := (halfTrace.continuous_of_finiteDimensional.tendsto _).comp h.2.1
  have hu := (hc.tendsto _).comp ((time_right a).prodMk_nhds (hr.prodMk_nhds ht))
  rw [← correction_zero hs P Q]
  exact hu.congr' (eventually_mem_nhdsWithin.mono fun _ hb =>
    (corrected_formula G (D a) P hb).symm)

theorem free_deriv_equal (hd : Differentiable ℝ D) (he : Differentiable ℝ E)
    (h : ∀ s, freePart (D s) = freePart (E s)) (a : ℝ) :
    freePart (deriv D a) = freePart (deriv E a) := by
  let L := freePart.toContinuousLinearMap
  have hh : L ∘ D = L ∘ E := funext h
  have hx := L.hasFDerivAt.comp_hasDerivAt a (hd a).hasDerivAt
  have hy := L.hasFDerivAt.comp_hasDerivAt a (he a).hasDerivAt
  rw [hh] at hx
  exact hx.unique hy

theorem Asynchronous.ricci (h : Asynchronous D E S a) (hq : QuadraticSites S)
    (hd : ContDiff ℝ 2 D) (hs : ∀ s, (D s).IsSymm)
    (he : ContDiff ℝ 2 E) (ht : ∀ s, (E s).IsSymm)
    (hw : ∀ s, freePart (D s) = freePart (E s)) :
    halfTrace (D a) • freePart (D a) = halfTrace (E a) • freePart (E a) := by
  obtain ⟨G,hG,hg⟩ := signal_with_tail hd hs a
  obtain ⟨H,hH,hh⟩ := signal_with_tail he ht a
  have hi := (hG.corrected_limit (hs a) hg).comp
    (tendsto_fst : Tendsto Prod.fst (𝓝[>] a ×ˢ 𝓝[>] a) (𝓝[>] a))
  have hj := (hH.corrected_limit (ht a) hh).comp
    (tendsto_snd : Tendsto Prod.snd (𝓝[>] a ×ˢ 𝓝[>] a) (𝓝[>] a))
  have h₁ := free_deriv_equal (hd.differentiable (by simp)) (he.differentiable (by simp)) hw
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv] at hd he
  have h₂ := free_deriv_equal (hd.2.2.differentiable (by simp)) (he.2.2.differentiable (by simp)) h₁
  erw [h₂ a,h₁ a,hw a] at hi
  unfold Asynchronous at h
  have hev : ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), Signal D a p.1 (G p.1) ∧ Signal E a p.2 (H p.2) :=
    eventually_prod_iff.mpr ⟨_,hG.2.2,_,hH.2.2,fun {x} hx {y} hy => And.intro hx hy⟩
  have hu := tendsto_nhds_unique_of_frequently_eq hi hj (by
    apply (h.and_eventually hev).mono
    rintro ⟨x,y⟩ ⟨hr,h₀,h₃⟩
    obtain ⟨k,v,hv⟩ := h₀.gap h₃ hr
    have hx := hq (G x - H y) k v (h₀.1.sub h₃.1) hv
    exact congrArg (correctedRead _ _) (sub_eq_zero.mp hx.1))
  have hv := congrArg (fun M => (15:ℝ) • M) (sub_left_inj.mp hu)
  rw [smul_smul,smul_smul,show 15 * (halfTrace (D a) / 15) = halfTrace (D a) by ring,
    show 15 * (halfTrace (E a) / 15) = halfTrace (E a) by ring] at hv
  rw [hw]
  exact hv

end Gravity.Plane
end

/-!
Scalar tidal intervals carry no absolute reception time in the
catalogue of records. A smooth scalar perturbation can be hidden
inside any such interval, even if all generators are queried.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b : ℝ} {M A : Mat 2} {D E G H : ℝ → Mat 2} {L : Mat 2 →ₗ[ℝ] ℝ}
  {S : Set (FieldVec 2)} {T : Set ℝ}

theorem SignalCurve.radial_lag (h : SignalCurve D a G)
    (hL : L 1 = 1) : ShortScale a (scaledLag L G) := by
  have ht := time_right a
  have hc := L.continuous_of_finiteDimensional
  have hi := (hc.tendsto _).comp h.2.1
  have ha (t : ℝ) (ht : a < t) : ContinuousAt (fun t => L (G t)) t :=
    hc.continuousAt.comp (h.1.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hh : Tendsto (fun t => (t-a) * L (G t)) (𝓝[>] a) (𝓝 1) := by
    have hh := ((ht.pow 2).mul hi).const_add 1
    rw [show (0:ℝ)^2 = 0 by norm_num,zero_mul,add_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t hs
    have h₀ := (sub_pos.mpr (show a < t from hs)).ne'
    change 1 + (t-a)^2 * L (regularPart a G t) = (t-a) * L (G t)
    conv_rhs => rw [regular_decomposition G hs]
    rw [map_add,map_smul,map_smul,hL,smul_eq_mul,smul_eq_mul,mul_one]
    field_simp
  rw [show scaledLag L G = fun t => (L (G t))⁻¹ by funext t; simp [scaledLag,hL]]
  constructor
  · have hq := ht.div hh one_ne_zero
    rw [zero_div] at hq
    apply hq.congr'
    filter_upwards [self_mem_nhdsWithin] with t hs
    have h₀ := (sub_pos.mpr (show a < t from hs)).ne'
    change (t-a) / ((t-a) * L (G t)) = (L (G t))⁻¹
    simp only [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ h₀,one_mul]
  filter_upwards [self_mem_nhdsWithin,hh.eventually (lt_mem_nhds zero_lt_one)] with t hs hv
  have hu : 0 < L (G t) :=
    pos_of_mul_pos_right (show 0 < (t-a)*L (G t) from hv) (sub_pos.mpr (show a < t from hs)).le
  exact ⟨inv_pos.mpr hu,(ha t hs).inv₀ hu.ne'⟩

theorem Signal.radial (h : Signal D a b A) (hs : ∀ t, (D t).IsSymm)
    (hm : ∀ t ∈ Icc a b, freePart (D t) = 0) : freePart A = 0 := by
  have he : EqOn (inFrame quarter D) D (Icc a b) := by
    intro t ht
    have hh := free_split (D t)
    rw [hm t ht,zero_add] at hh
    unfold inFrame
    conv_lhs => rw [← hh]
    rw [Matrix.mul_smul,mul_one,Matrix.smul_mul,quarter_unit,hh]
  have hi : A = quarterᵀ * A * quarter := by
    refine symmetric_ext h.1 (inFrame_symm (E := fun _ => A) (fun _ => h.1) quarter a) ?_
    intro z
    have hh := rotated_flight hs quarter_unit a b z
    rw [flight_replace he,h.2.1,h.2.1] at hh
    rw [inFrame_dot]
    linarith
  have h₀ : A 1 0 = A 0 1 := h.1.apply 0 1
  have hj : A - quarterᵀ * A * quarter = (2:ℝ) • freePart A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quarter,freePart_apply,halfTrace_apply,Matrix.mul_apply,trace_fin_two,
        Function.swap,Fin.sum_univ_two,h₀] <;> ring
  exact (smul_eq_zero.mp (hj.symm.trans (sub_eq_zero.mpr hi))).resolve_left (by norm_num)

theorem SignalCurve.radial_near (h : SignalCurve D a G) (hs : ∀ t, (D t).IsSymm)
    (hm : ∀ᶠ t in 𝓝 a, freePart (D t) = 0) :
    ∀ᶠ b in 𝓝[>] a, Signal D a b (G b) ∧ freePart (G b) = 0 := by
  obtain ⟨l,r,ht,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  filter_upwards [h.2.2,mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩] with b hb hi
  exact ⟨hb,hb.radial hs fun t hv => hu (Icc_subset_Ioo ht.1 hi.2 hv)⟩

theorem scalar_catalogues (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hm : ∀ᶠ t in 𝓝 a, freePart (D t) = 0) (hn : ∀ᶠ t in 𝓝 a, freePart (E t) = 0)
    (S : Set (FieldVec 2)) : CoversShort D E S a := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  intro U hu
  filter_upwards [hG.radial_near hs hm,(hG.radial_lag halfTrace_one).hit
    (hH.radial_lag halfTrace_one) (inter_mem hu (hH.radial_near ht hn))] with b hb hh
  obtain ⟨c,hc,heq⟩ := hh
  have hc' : Signal E a c (H c) ∧ freePart (H c) = 0 := hc.2
  have h₀ : G b = H c := by
    calc
      _ = _ := (free_split _).symm
      _ = _ := by rw [hb.2,scaledLag_equal heq,← hc'.2,free_split]
  refine ⟨c,hc.1,hb.1.catalogue hc'.1 ⟨0,0,?_⟩⟩
  intro z _
  rw [h₀,sub_self,zero_mulVec,dotProduct_zero,add_zero]

theorem local_catalogues_eq (he : D =ᶠ[𝓝 a] E) (S : Set (FieldVec 2)) :
    CoversShort D E S a := by
  obtain ⟨l,r,ht,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  intro U hU
  filter_upwards [hU,mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩] with b hb hi
  have hf : EqOn D E (Icc a b) := fun t hv => hu (Icc_subset_Ioo ht.1 hi.2 hv)
  refine ⟨b,hb,Equiv.refl _,fun p z _ t => ?_⟩
  exact reach_eq_on (p := co a t z) (q := co b p.2 p.1) hf

end Gravity.Plane
end

/-!
For a fixed tide, uniqueness against the full regular comparison class
holds precisely when the launch times are dense and there is no open
interval of pure trace curvature. This theorem concerns local
observations at the specified launches, without identifying a receiver
at distinct pairs of phases.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a x ε : ℝ} {M A : Mat 2} {D E : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {m : WithTop ℕ∞}

def RegularTide (m : WithTop ℕ∞) (D : ℝ → Mat 2) : Prop :=
  ContDiff ℝ m D ∧ ∀ t, (D t).IsSymm

def nonScalar (D : ℝ → Mat 2) : Set ℝ := {t | freePart (D t) ≠ 0}

theorem free_recovery (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hq : QuadraticSites S) (hu : Dense T) (hr : ∀ a ∈ T, Asynchronous D E S a) :
    ∀ a, freePart (D a) = freePart (E a) := by
  have hc := freePart.continuous_of_finiteDimensional
  have hi : T ⊆ {a | (freePart ∘ D) a = (freePart ∘ E) a} := fun a ha =>
    (hr a ha).free_eq hq hd hs he ht
  exact fun a => (isClosed_eq (hc.comp hd) (hc.comp he)).closure_subset_iff.mpr hi (hu a)

theorem ricci_recovery (hd : RegularTide 2 D) (he : RegularTide 2 E)
    (hq : QuadraticSites S) (hu : Dense T) (hr : ∀ a ∈ T, Asynchronous D E S a) :
    EqOn D E (closure (nonScalar D)) := by
  have h₀ := free_recovery hd.1.continuous hd.2 he.1.continuous he.2 hq hu hr
  have hc := freePart.continuous_of_finiteDimensional
  have ht := halfTrace.continuous_of_finiteDimensional
  have hi : T ⊆ {a | halfTrace (D a) • freePart (D a) =
      halfTrace (E a) • freePart (E a)} := fun a ha =>
    (hr a ha).ricci hq hd.1 hd.2 he.1 he.2 h₀
  have hh (t : ℝ) : halfTrace (D t) • freePart (D t) = halfTrace (E t) • freePart (E t) :=
    (isClosed_eq ((ht.comp hd.1.continuous).smul (hc.comp hd.1.continuous))
      ((ht.comp he.1.continuous).smul (hc.comp he.1.continuous))).closure_subset_iff.mpr hi (hu t)
  have heq : EqOn D E (nonScalar D) := by
    intro t ht
    have hz := hh t
    rw [← h₀ t] at hz
    have hw : halfTrace (D t) = halfTrace (E t) :=
      sub_eq_zero.mp ((smul_eq_zero.mp (show (halfTrace (D t)-halfTrace (E t)) • freePart (D t) = 0 by
        rw [sub_smul,hz,sub_self])).resolve_right ht)
    calc
      _ = _ := (free_split _).symm
      _ = _ := by rw [h₀ t,hw,free_split]
  exact heq.of_subset_closure hd.1.continuous.continuousOn
    he.1.continuous.continuousOn subset_closure Subset.rfl

def Distinguishes (m : WithTop ℕ∞) (S : Set (FieldVec 2)) (T : Set ℝ)
    (D : ℝ → Mat 2) : Prop :=
  ∀ E : ℝ → Mat 2, RegularTide m E → (∀ a ∈ T, Asynchronous D E S a) → D = E

def CatalogueDistinguishes (m : WithTop ℕ∞) (S : Set (FieldVec 2)) (T : Set ℝ)
    (D : ℝ → Mat 2) : Prop :=
  ∀ E : ℝ → Mat 2, RegularTide m E →
    (∀ a ∈ T, CoversShort D E S a ∧ CoversShort E D S a) → D = E

theorem Distinguishes.strong (h : Distinguishes m S T D) :
    CatalogueDistinguishes m S T D :=
  fun _ he hh => h _ he (fun a ha => (hh a ha).1.asynchronous)

theorem dense_recovery (hm : 2 ≤ m) (hd : RegularTide m D) (hq : QuadraticSites S)
    (hu : Dense T) (hn : Dense (nonScalar D)) : Distinguishes m S T D := by
  intro E he hh
  exact funext fun a => ricci_recovery (D := D) (E := E)
    ⟨hd.1.of_le hm,hd.2⟩ ⟨he.1.of_le hm,he.2⟩ hq hu hh (hn a)

/-- The comparison has the same trace-free curvature at every time.
Its trace increases, with a prescribed small maximum, on a compact
set. The equivalence of catalogues holds even using all sender lines. -/
theorem hidden_scalar (hreg : m ≤ ∞) (hd : RegularTide m D) (hp : 0 < ε)
    (hx : x ∉ closure T ∨ x ∉ closure (nonScalar D)) :
    ∃ (E : ℝ → Mat 2) (δ : ℝ), RegularTide m E ∧ 0 < δ ∧
      (∀ t, δ ≤ dist t x → E t = D t) ∧
      (∀ t, freePart (D t) = freePart (E t) ∧ (D t).trace ≤ (E t).trace ∧
        (E t).trace ≤ (D t).trace + ε) ∧
      (E x).trace = (D x).trace + ε ∧ D ≠ E ∧
      ∀ S : Set (FieldVec 2), ∀ a ∈ T, CoversShort D E S a ∧ CoversShort E D S a := by
  obtain ⟨U,ho,hu,hl⟩ : ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ T, a ∈ U → ∀ t ∈ U, freePart (D t) = 0 := by
    rcases hx with hx|hx
    · exact ⟨(closure T)ᶜ,isClosed_closure.isOpen_compl,hx,
        fun _ ha hv => (hv (subset_closure ha)).elim⟩
    exact ⟨(closure (nonScalar D))ᶜ,isClosed_closure.isOpen_compl,hx,
      fun _ _ _ _ hv => Classical.byContradiction fun hn => hv (subset_closure hn)⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hu)
  let f : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let d (t : ℝ) := (ε/2) * f t
  let E (t : ℝ) := D t + d t • (1 : Mat 2)
  have he : RegularTide m E := by
    have hc : ContDiff ℝ m d :=
      (contDiff_const (c := ε/2)).mul ((show ContDiff ℝ ∞ f from f.contDiff).of_le hreg)
    refine ⟨hd.1.add (hc.smul (contDiff_const (c := (1 : Mat 2)))),fun t => ?_⟩
    unfold E
    rw [IsSymm,transpose_add,transpose_smul,transpose_one,(hd.2 t).eq]
  have hfar (t : ℝ) (ht : r/2 ≤ dist t x) : E t = D t := by
    have hf : f t = 0 := f.zero_of_le_dist ht
    simp [E,d,hf]
  have hw (t : ℝ) : freePart (D t) = freePart (E t) := by
    simp [E]
  have ht (t : ℝ) : (E t).trace = (D t).trace + ε * f t := by
    unfold E
    rw [trace_add,trace_smul,smul_eq_mul,trace_one]
    norm_num [d]
    ring
  have hpe : (E x).trace = (D x).trace + ε := by
    have hf : f x = 1 := f.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_self]; exact f.rIn_pos.le)
    rw [ht,hf,mul_one]
  refine ⟨E,r/2,he,by positivity,hfar,fun t => ⟨hw t,?_⟩,hpe,?_,?_⟩
  · rw [ht]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le f.nonneg),
      add_le_add_right (mul_le_of_le_one_right hp.le f.le_one) _⟩
  · intro hn
    have hh := congrArg Matrix.trace (congrFun hn x)
    linarith
  intro S a ha
  by_cases hv : a ∈ U
  · have hm : ∀ᶠ t in 𝓝 a, freePart (D t) = 0 :=
      mem_of_superset (ho.mem_nhds hv) (fun _ ht => hl a ha hv _ ht)
    have hn : ∀ᶠ t in 𝓝 a, freePart (E t) = 0 :=
      hm.mono fun t ht => (hw t).symm.trans ht
    exact ⟨scalar_catalogues hd.1.continuous hd.2 he.1.continuous he.2 hm hn S,
      scalar_catalogues he.1.continuous he.2 hd.1.continuous hd.2 hn hm S⟩
  have hi : r ≤ dist a x := le_of_not_gt fun h' => hv (hsub (Metric.mem_ball.mpr h'))
  have hh : E =ᶠ[𝓝 a] D := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_id.dist (continuous_const (y := x)))).mem_nhds
        (show a ∈ {t : ℝ | r/2 < dist t x} from by change r/2 < dist a x; linarith)] with t ht
    exact hfar _ (le_of_lt ht)
  exact ⟨local_catalogues_eq hh.symm S,local_catalogues_eq hh S⟩

theorem CatalogueDistinguishes.dense (h : CatalogueDistinguishes m S T D)
    (hreg : m ≤ ∞) (hd : RegularTide m D) : Dense T ∧ Dense (nonScalar D) := by
  have he (x : ℝ) : x ∈ closure T ∧ x ∈ closure (nonScalar D) := by
    by_contra hx
    obtain ⟨E,_,he,_,_,_,_,hne,hh⟩ :=
      hidden_scalar hreg hd zero_lt_one (not_and_or.mp hx)
    exact hne (h _ he (hh S))
  exact ⟨fun x => (he x).1,fun x => (he x).2⟩

theorem clockless_tide_iff (hm : 2 ≤ m) (hreg : m ≤ ∞) (hd : RegularTide m D) (hq : QuadraticSites S)
    (T : Set ℝ) :
    (Distinguishes m S T D ↔ Dense T ∧ Dense (nonScalar D)) ∧
    (CatalogueDistinguishes m S T D ↔ Dense T ∧ Dense (nonScalar D)) :=
  ⟨⟨fun h => h.strong.dense hreg hd,fun h => dense_recovery hm hd hq h.1 h.2⟩,
    ⟨fun h => h.dense hreg hd,fun h => (dense_recovery hm hd hq h.1 h.2).strong⟩⟩

end Gravity.Plane
end

/-!
Physical interface in four spacetime dimensions. In Brinkmann
coordinates and with zero cosmological constant, the unknown
source may be any smooth conserved stress tensor satisfying the
Einstein equations and the null energy condition. These hypotheses
determine a nonnegative radiation density once the tide is known.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {κ t : ℝ} {D E : ℝ → Mat 2} {A B : MetricField 2}
  {S : Set (FieldVec 2)} {T : Set ℝ}

/-- Four-dimensional Weyl tensor in the same index order as covRiemann. -/
def weyl4 (G inv : MetricField 2) (p : Point 2) (i j k l : Axis 2) : ℝ :=
  covRiemann G inv p i j k l -
    (G p i k * ricci G inv p j l - G p i l * ricci G inv p j k -
      G p j k * ricci G inv p i l + G p j l * ricci G inv p i k) / 2 +
    scalarCurv G inv p / 6 * (G p i k * G p j l - G p i l * G p j k)

set_option maxHeartbeats 800000 in
theorem weyl_profile (hd : RegularTide 2 D) (p : Point 2) (i j k l : Axis 2) :
    weyl4 (g D) (inverse D) p i j k l = covPattern (freePart (D (p u))) i j k l := by
  have hc := hd.1.differentiable (by simp)
  simp only [weyl4,cov_riemann_profile hc hd.2,ricci_profile hc hd.2,scalar_vanish hc hd.2]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [covPattern,radiation,g,freePart_apply,halfTrace_apply,Matrix.one_apply] <;>
    split_ifs <;> ring

def WeylActive (D : ℝ → Mat 2) : Set ℝ :=
  {t | ∃ i j k l, weyl4 (g D) (inverse D) (axis 2 t) i j k l ≠ 0}

theorem weyl_active_eq (hd : RegularTide 2 D) : WeylActive D = nonScalar D := by
  ext t
  constructor
  · rintro ⟨i,j,k,l,hn⟩ h
    apply hn
    rw [weyl_profile hd,axis_u,h]
    cases i <;> cases j <;> cases k <;> cases l <;> simp [covPattern]
  intro hn
  by_contra hh
  apply hn
  ext i j
  have hi : weyl4 (g D) (inverse D) (axis 2 t) (w i) u (w j) u = 0 :=
    not_ne_iff.mp fun he => hh ⟨_,_,_,_,he⟩
  rw [weyl_profile hd,axis_u] at hi
  exact hi

def EnergySolution (κ : ℝ) (D : ℝ → Mat 2) (A : MetricField 2) : Prop :=
  RegularTide ∞ D ∧ AllPartials (g D) (inverse D) ∧
  (∀ i j, ContDiff ℝ ∞ (fun p => A p i j)) ∧
  (∀ p i j, einstein (g D) (inverse D) p i j = κ * A p i j) ∧
  (∀ p k, divergence (g D) (inverse D) A p k = 0) ∧
  ∀ p, NullNonnegative (g D) A p

theorem RegularTide.energy (hd : RegularTide ∞ D) (hp : ∀ t, 0 ≤ (D t).trace)
    (hk : 0 < κ) : ∃ A, EnergySolution κ D A := by
  obtain ⟨A,hc,he,hv,hn,_⟩ := source_regular hd.1 hd.2 κ hk
  exact ⟨A,hd,all_partials (hd.1.of_le (by simp)) hd.2,hc,he,hv,fun p => (hn p).mpr (hp _)⟩

theorem EnergySolution.tide (h : EnergySolution κ D A) : RegularTide 2 D :=
  ⟨h.1.1.of_le (by simp),h.1.2⟩

theorem EnergySolution.geometry (h : EnergySolution κ D A) (hk : 0 < κ) :
    Brinkmann (g D) (inverse D) ∧ Complete (g D) (inverse D) ∧
      nullRay (g D) (inverse D) (axis 2) (fun _ => tangent 2) ∧
      rayTidal (g D) (inverse D) (axis 2) (fun _ => tangent 2) = D ∧
      A = radiation (fun t => (D t).trace / κ) ∧
      ∀ t, 0 ≤ (D t).trace := by
  have hb : Brinkmann (g D) (inverse D) := ⟨D,h.1.1,h.1.2,rfl,rfl⟩
  have hc := h.1.1.differentiable (by simp)
  have he := (source_iff hc h.1.2 κ hk.ne' A).mp h.2.2.2.1
  refine ⟨hb,hb.complete,axis_ray hc h.1.2,axis_tidal hc h.1.2,he,?_⟩
  intro t
  have hh := h.2.2.2.2.2 (axis 2 t)
  rw [he,radiation_nec_iff,axis_u,le_div_iff₀ hk,zero_mul] at hh
  exact hh

def IdentifiesSource (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ)
    (D : ℝ → Mat 2) (A : MetricField 2) : Prop :=
  ∀ E B, EnergySolution κ E B →
    (∀ a ∈ T, Asynchronous D E S a) → D = E ∧ A = B

def CatalogueIdentifiesSource (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ)
    (D : ℝ → Mat 2) (A : MetricField 2) : Prop :=
  ∀ E B, EnergySolution κ E B →
    (∀ a ∈ T, CoversShort D E S a ∧ CoversShort E D S a) → D = E ∧ A = B

theorem IdentifiesSource.catalogue (h : IdentifiesSource κ S T D A) :
    CatalogueIdentifiesSource κ S T D A :=
  fun _ _ he hh => h _ _ he fun a ha => (hh a ha).1.asynchronous

theorem CatalogueIdentifiesSource.dense (h : CatalogueIdentifiesSource κ S T D A)
    (hd : EnergySolution κ D A) (hk : 0 < κ) : Dense T ∧ Dense (WeylActive D) := by
  rw [weyl_active_eq hd.tide]
  have hp := (hd.geometry hk).2.2.2.2.2
  have he (x : ℝ) : x ∈ closure T ∧ x ∈ closure (nonScalar D) := by
    by_contra hx
    obtain ⟨E,_,he,_,_,ht,_,hne,hh⟩ := hidden_scalar le_rfl hd.1 zero_lt_one (not_and_or.mp hx)
    obtain ⟨B,hB⟩ := he.energy (fun t => (hp t).trans (ht t).2.1) hk
    exact hne (h _ _ hB (hh S)).1
  exact ⟨fun x => (he x).1,fun x => (he x).2⟩

theorem energy_recovery (hd : EnergySolution κ D A) (hk : 0 < κ)
    (hq : QuadraticSites S) (ht : Dense T) (hw : Dense (WeylActive D)) :
    IdentifiesSource κ S T D A := by
  intro E B he hh
  rw [weyl_active_eq hd.tide] at hw
  have hx := dense_recovery le_rfl hd.tide hq ht hw E he.tide hh
  refine ⟨hx,?_⟩
  rw [(hd.geometry hk).2.2.2.2.1,(he.geometry hk).2.2.2.2.1,hx]

theorem energy_sampling_iff (hd : EnergySolution κ D A) (hk : 0 < κ)
    (hq : QuadraticSites S) (T : Set ℝ) :
    (IdentifiesSource κ S T D A ↔ Dense T ∧ Dense (WeylActive D)) ∧
    (CatalogueIdentifiesSource κ S T D A ↔ Dense T ∧ Dense (WeylActive D)) :=
  ⟨⟨fun h => h.catalogue.dense hd hk,fun h => energy_recovery hd hk hq h.1 h.2⟩,
    ⟨fun h => h.dense hd hk,fun h => (energy_recovery hd hk hq h.1 h.2).catalogue⟩⟩

end Gravity.Plane
end

/-!
Sharpness with the field equation, including a positive-energy
counterexample on every blind interval and a six-line optimum.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {κ t ε x : ℝ} {D E : ℝ → Mat 2} {A B : MetricField 2}
  {S : Set (FieldVec 2)} {T : Set ℝ}

theorem recovered_region (hd : EnergySolution κ D A) (he : EnergySolution κ E B)
    (hk : 0 < κ) (hq : QuadraticSites S) (hu : Dense T)
    (hr : ∀ a ∈ T, Asynchronous D E S a) :
    (∀ p i j k l, weyl4 (g D) (inverse D) p i j k l =
      weyl4 (g E) (inverse E) p i j k l) ∧
    ∀ p : Point 2, p u ∈ closure (WeylActive D) →
      D (p u) = E (p u) ∧ g D p = g E p ∧ A p = B p := by
  have hw := free_recovery hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hq hu hr
  constructor
  · intro p i j k l
    rw [weyl_profile hd.tide,weyl_profile he.tide,hw]
  intro p hp
  rw [weyl_active_eq hd.tide] at hp
  have hx := ricci_recovery hd.tide he.tide hq hu hr hp
  refine ⟨hx,?_,?_⟩
  · funext i j
    cases i <;> cases j <;> simp [g,profile,hx]
  funext i j
  rw [(hd.geometry hk).2.2.2.2.1,(he.geometry hk).2.2.2.2.1]
  cases i <;> cases j <;> simp [radiation,hx]

theorem hidden_energy (hd : EnergySolution κ D A) (hk : 0 < κ)
    (hp : 0 < ε) (hx : x ∉ closure T ∨ x ∉ closure (WeylActive D)) :
    ∃ (E : ℝ → Mat 2) (B : MetricField 2) (δ : ℝ), EnergySolution κ E B ∧
      0 < δ ∧ (∀ t, δ ≤ dist t x → E t = D t) ∧ D ≠ E ∧
      (∀ p i j k l, weyl4 (g D) (inverse D) p i j k l =
        weyl4 (g E) (inverse E) p i j k l) ∧
      (∀ p, A p u u ≤ B p u u ∧ B p u u ≤ A p u u + ε) ∧
      B (axis 2 x) u u = A (axis 2 x) u u + ε ∧
      ∀ S : Set (FieldVec 2), ∀ a ∈ T, CoversShort D E S a ∧ CoversShort E D S a := by
  rw [weyl_active_eq hd.tide] at hx
  obtain ⟨E,δ,he,hδ,hf,ht,htx,hne,hh⟩ := hidden_scalar le_rfl hd.1 (mul_pos hk hp) hx
  obtain ⟨B,hB⟩ := he.energy (fun t => ((hd.geometry hk).2.2.2.2.2 t).trans (ht t).2.1) hk
  refine ⟨E,B,δ,hB,hδ,hf,hne,?_,?_,?_,hh⟩
  · intro p i j k l
    rw [weyl_profile hd.tide,weyl_profile hB.tide,(ht _).1]
  · intro p
    rw [(hd.geometry hk).2.2.2.2.1,(hB.geometry hk).2.2.2.2.1]
    simp only [radiation]
    refine ⟨div_le_div_of_nonneg_right (ht _).2.1 hk.le,?_⟩
    rw [div_le_iff₀ hk,add_mul,div_mul_cancel₀ _ hk.ne',mul_comm ε]
    exact (ht _).2.2
  rw [(hd.geometry hk).2.2.2.2.1,(hB.geometry hk).2.2.2.2.1]
  simp only [radiation,axis_u,htx]
  rw [add_div,mul_div_cancel_left₀ _ hk.ne']

theorem VacuumProfile.energy (h : VacuumProfile D) (hk : 0 < κ) : EnergySolution κ D 0 := by
  have ht := ((vacuum_profile_iff D).mp h).2.2
  obtain ⟨A,hA⟩ := (show RegularTide ∞ D from ⟨h.1,h.2.1⟩).energy
    (fun t => le_of_eq (ht t).symm) hk
  have hz : A = 0 := by
    funext p i j
    apply mul_left_cancel₀ hk.ne'
    rw [← hA.2.2.2.1,h.2.2.2]
    simp
  rwa [← hz]

theorem VacuumProfile.active (h : VacuumProfile D) (hn : ∀ t, D t ≠ 0) :
    Dense (WeylActive D) := by
  rw [weyl_active_eq (D := D) ⟨h.1.of_le (by simp),h.2.1⟩]
  intro t
  apply subset_closure
  change freePart (D t) ≠ 0
  simpa [freePart_apply,halfTrace_apply,((vacuum_profile_iff D).mp h).2.2 t] using hn t

def EnergyArray (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D A, EnergySolution κ D A → Dense (WeylActive D) → IdentifiesSource κ S T D A

/-- A nonvacuum witness with positive density and nonzero Weyl
curvature everywhere. -/
theorem active_solution (hk : 0 < κ) :
    ∃ D A, EnergySolution κ D A ∧ Dense (WeylActive D) ∧ ∀ p, 0 < A p u u := by
  let M : Mat 2 := !![2,0;0,0]
  have hs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have ht : M.trace = 2 := by norm_num [M,trace_fin_two]
  have hd : RegularTide ∞ (fun _ => M) := ⟨contDiff_const,fun _ => hs⟩
  obtain ⟨A,hA⟩ := hd.energy (fun _ => by rw [ht]; norm_num) hk
  refine ⟨_,A,hA,?_,?_⟩
  · rw [weyl_active_eq hA.tide]
    intro t
    apply subset_closure
    intro he
    have hh := congrArg (fun N => N 0 0) (show freePart M = 0 from he)
    norm_num [freePart_apply,halfTrace_apply,ht,M,trace_fin_two] at hh
  intro p
  rw [(hA.geometry hk).2.2.2.2.1]
  exact div_pos (by rw [ht]; norm_num) hk

theorem energy_array_iff (hk : 0 < κ) (S : Set (FieldVec 2)) (T : Set ℝ) :
    EnergyArray κ S T ↔ QuadraticSites S ∧ Dense T := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h _ _ hd hw => energy_recovery hd hk h.1 h.2 hw⟩
  · by_contra hn
    obtain ⟨D,E,hd,he,hx,hh,hne⟩ := asynchronous_ambiguity hn
    have heq := (h D 0 (hd.energy hk) (hd.active fun t => (hx t).1)
      E 0 (he.energy hk) (fun a _ => (hh a).1.asynchronous)).1
    exact hne id id fun t => (congrFun heq t).symm
  obtain ⟨D,A,hd,hw,_⟩ := active_solution hk
  exact ((h _ _ hd hw).catalogue.dense hd hk).1

theorem energy_array_optimum (hk : 0 < κ) (ht : Dense T) :
    (sumSites 2).encard = 6 ∧ EnergyArray κ (sumSites 2) T ∧
      ∀ S, EnergyArray κ S T → 6 ≤ S.encard := by
  refine ⟨(asynchronous_optimum ht).1,
    (energy_array_iff hk _ _).mpr ⟨sum_quadratic 2,ht⟩,fun S h => ?_⟩
  simpa [Nat.choose] using ((energy_array_iff hk _ _).mp h).1.minimum

end Gravity.Plane
end
