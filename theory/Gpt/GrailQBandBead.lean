import Gpt.GrailQBandTerm

/-! Signed profiles in the interior of a double cone. The ordinary
line moments on translated timelike lines are evaluated exactly. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}
variable {e : ℝ}

def polarity (u : ℝ) := θ u-θ (-u)

@[fun_prop] lemma polarity_reg : ContDiff ℝ ∞ polarity :=
  Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp contDiff_id.neg)

lemma polarity_pos (hu : 1 ≤ x) : polarity x = 1 := by
  rw [polarity,θ,Real.smoothTransition.one_of_one_le hu,
    Real.smoothTransition.zero_of_nonpos (by linarith : -x ≤ 0),sub_zero]

lemma polarity_neg (hu : x ≤ -1) : polarity x = -1 := by
  rw [polarity,θ,Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -x),zero_sub]

lemma polarity_odd (x : ℝ) : polarity (-x) = -polarity x := by simp [polarity]

lemma polarity_d (x : ℝ) :
    HasDerivAt polarity (Flux.slope x + Flux.slope (-x)) x := by
  convert (θ_diff x).hasDerivAt.sub ((θ_diff (-x)).hasDerivAt.comp x
    (hasDerivAt_id' x).neg) using 1
  · rfl
  simp [Flux.slope]

lemma polarity_stationary (hx : 1 ≤ |x|) : Flux.slope x + Flux.slope (-x) = 0 := by
  rcases le_abs.mp hx with hx|hx
  · rw [slope_right hx,slope_left (by linarith : -x ≤ 0),zero_add]
  rw [slope_right hx,slope_left (by linarith : x ≤ 0),zero_add]

lemma polarity_mul (hx : 1 ≤ |x|) : x * polarity x = |x| := by
  rcases le_abs.mp hx with hx|hx
  · rw [polarity_pos hx,mul_one,abs_of_pos (by linarith : 0 < x)]
  rw [polarity_neg (by linarith : x ≤ -1),mul_neg_one,abs_of_neg (by linarith : x < 0)]

def bead (H : ℝ → ℝ) (A e t : ℝ) := polarity t * H (e+A*t^2)

lemma bead_smooth (hh : Lamp H) (A e : ℝ) : ContDiff ℝ ∞ (bead H A e) :=
  polarity_reg.mul (hh.smooth.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.pow _))))

lemma bead_compact (hh : Lamp H) (ha : 0 < A) (e : ℝ) : HasCompactSupport (bead H A e) := by
  let T := sqrt ((2-e)/A)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -T) (b := T)) ?_
  intro t ht
  have he := (hh.site (e+A*t^2) (fun hz => ht (by simp [bead,hz]))).2
  have h₁ : t^2 ≤ (2-e)/A := (le_div_iff₀' ha).mpr (by linarith)
  exact abs_le.mp ((Real.sqrt_sq_eq_abs t).symm.trans_le (Real.sqrt_le_sqrt h₁))

lemma beacon (hh : Lamp H) (ha : A ≤ 1) (he : e ≤ 0) (hn : H (e+A*t^2) ≠ 0) :
    1 ≤ |t| := by
  have hu := (hh.site _ hn).1
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg t)])
    (abs_nonneg _)

lemma bead_deriv (hh : Lamp H) (ha : A ≤ 1) (he : e ≤ 0) (t : ℝ) :
    HasDerivAt (bead H A e) (2*A*t*bead (deriv H) A e t) t := by
  have hd := (polarity_d t).mul ((hh.diff _).comp t
    (((hasDerivAt_pow 2 t).const_mul A).const_add e))
  have hz : (Flux.slope t+Flux.slope (-t))*H (e+A*t^2) = 0 := by
    by_cases h : H (e+A*t^2) = 0
    · exact mul_eq_zero_of_right _ h
    exact mul_eq_zero_of_left (polarity_stationary (beacon hh ha he h)) _
  convert hd using 1
  · rfl
  simp only [bead,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,hz]
  ring

lemma bead_odd (H : ℝ → ℝ) (A e : ℝ) : Both.J (bead H A e) 0 = 0 := by
  have he (t : ℝ) : bead H A e (-t) = -bead H A e t := by
    rw [bead,bead,polarity_odd,neg_sq,neg_mul]
  have hh := integral_neg_eq_self (bead H A e) volume
  simp only [he,integral_neg] at hh
  simp only [Both.J,pow_zero,one_mul]
  linarith

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}
variable {e : ℝ}

lemma square_mass {g : ℝ → ℝ} (ha : 0 < A) (hz : ∀ x ≤ e, g x = 0)
    : (∫ x : ℝ, |x| * g (e+A*x^2)) = (∫ x, g x)/A := by
  let f := fun x : ℝ => e+A*x^2
  have hd (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (2*A*x) (Ioi 0) x := by
    refine (HasDerivAt.hasDerivWithinAt ?_)
    have hh : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
    rw [show 2*A*x=A*(2*x) by ring]
    exact (hh.const_mul _).const_add _
  have ht : StrictMonoOn f (Ioi 0) := by
    intro x hx y _ hxy
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hxy (le_of_lt (show 0<x from hx)) (by norm_num)) ha) _
  have he : f '' Ioi (0:ℝ) = Ioi e := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact lt_add_of_pos_right _ (mul_pos ha (sq_pos_of_pos (show 0<x from hx)))
    intro hy
    have hu := div_pos (sub_pos.mpr (show e<y from hy)) ha
    refine ⟨sqrt ((y-e)/A),Real.sqrt_pos.mpr hu,?_⟩
    rw [show f _ = e+A*(sqrt ((y-e)/A))^2 from rfl,Real.sq_sqrt hu.le,
      mul_div_cancel₀ _ ha.ne',add_sub_cancel]
  have hi' := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd ht.injOn g
  rw [he,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    hz x (le_of_not_gt hx))] at hi'
  have hv : 2*A * (∫ x in Ioi (0:ℝ), x * g (e+A*x^2)) = ∫ x, g x := by
    rw [←integral_const_mul]
    refine Eq.trans ?_ hi'.symm
    refine setIntegral_congr_fun (measurableSet_Ioi (a := (0:ℝ))) ?_
    intro x hx
    have hx' : 0 < x := hx
    dsimp only [f]
    rw [smul_eq_mul,abs_of_pos (by positivity : 0 < 2*A*x)]
    ring
  have he' := integral_comp_abs (f := fun x : ℝ => x * g (e+A*x^2))
  simp only [sq_abs] at he'
  rw [he',eq_div_iff ha.ne']
  linarith

lemma bead_mass (hh : Lamp H) (ha : 0 < A) (ha' : A ≤ 1) (he : e ≤ 0) :
    Both.J (bead H A e) 1 = (∫ x, H x) / A := by
  have hx (u : ℝ) : u^1 * bead H A e u = |u| * H (e+A*u^2) := by
    rw [bead,pow_one,←mul_assoc]
    by_cases hn : H (e+A*u^2) = 0
    · simp [hn]
    rw [polarity_mul (beacon hh ha' he hn)]
  unfold Both.J
  simp_rw [hx]
  exact square_mass ha (fun _ hz => hh.zero fun hc => by linarith [hc.1])

lemma bead_step (hh : Lamp H) (ha : 0 < A) (ha' : A ≤ 1) (he : e ≤ 0) (m : ℕ) :
    2*A * Both.J (bead (deriv H) A e) (m+1) =
      -(m:ℝ) * Both.J (bead H A e) (m-1) := by
  let f := fun t => t^m * bead H A e t
  have hf : ContDiff ℝ 1 f :=
    (contDiff_id.pow m).mul ((bead_smooth hh _ _).of_le (by simp))
  have hk : HasCompactSupport f := (bead_compact hh ha _).mul_left
  have hz := D.zero volume hf hk 1
  have hD (t : ℝ) : D 1 f t = (m:ℝ)*(t^(m-1)*bead H A e t) +
      (2*A)*(t^(m+1)*bead (deriv H) A e t) := by
    have hu := ((hasDerivAt_pow m t).mul (bead_deriv hh ha' he t))
    change deriv f t = _
    refine hu.deriv.trans ?_
    ring
  simp_rw [hD] at hz
  have h₁ := moment_int (bead_smooth hh A e).continuous (bead_compact hh ha e) (m-1)
  have h₂ := moment_int (bead_smooth hh.next A e).continuous (bead_compact hh.next ha e) (m+1)
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,
    integral_const_mul] at hz
  unfold Both.J
  linarith

lemma bulb_pos : 0 < ∫ s, bulb s := by
  obtain ⟨t,_,ht⟩ := slope_peak
  exact integral_pos_of_integrable_nonneg_ne_zero (x := t+1)
    lamp.cont (lamp.cont.integrable_of_hasCompactSupport lamp.compact)
    (fun s => slope_pos _) (by simp [bulb,ht])

def tip (A : ℝ) (m : ℕ) := (-1:ℝ)^m * m.factorial * (∫ x, bulb x) / A^(m+1)

lemma tip_nonzero (ha : 0 < A) (m : ℕ) : tip A m ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by positivity)) bulb_pos.ne') (pow_ne_zero _ ha.ne')

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}
variable {e : ℝ}

def jet (m : ℕ) := iteratedDeriv m bulb

lemma jet_lamp (m : ℕ) : Lamp (jet m) := lamp.all m

lemma jet_step (m : ℕ) : jet (m+1) = deriv (jet m) := iteratedDeriv_succ

theorem bead_low (ha : 0 < A) (ha' : A ≤ 1) (he : e ≤ 0)
    (m : ℕ) (hn : n < 2*m+1) : Both.J (bead (jet m) A e) n = 0 := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by omega
    rw [this,bead_odd]
  | succ k ih =>
    cases n with
    | zero => exact bead_odd ..
    | succ r =>
      have hh := bead_step (jet_lamp k) ha ha' he r
      rw [ih (n := r-1) (by omega),mul_zero,←jet_step] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by positivity)

theorem bead_top (ha : 0 < A) (ha' : A ≤ 1) (he : e ≤ 0) (m : ℕ) :
    Both.J (bead (jet m) A e) (2*m+1) = tip A m := by
  induction m with
  | zero =>
    simpa [jet,tip] using bead_mass lamp ha ha' he
  | succ k ih =>
    have hh := bead_step (jet_lamp k) ha ha' he (2*k+2)
    rw [←jet_step,show 2*k+2-1=2*k+1 by omega,ih] at hh
    rw [show 2*(k+1)+1=2*k+2+1 by omega]
    apply mul_left_cancel₀ (by positivity : 2*A ≠ 0)
    rw [hh]
    unfold tip
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma bead_term (ha : 0 < A) (ha' : A ≤ 1) (he : e ≤ 0)
    (hp : Term F (2*m+1) α) :
    (∫ t, F t * bead (jet m) A e t) = α*tip A m := by
  rw [hp.apply (bead_smooth (jet_lamp _) _ _).continuous
    (bead_compact (jet_lamp _) ha _) (fun _ hi => bead_low ha ha' he _ hi),
    bead_top ha ha' he]

lemma bead_lower (ha : 0 < A) (ha' : A ≤ 1) (he : e ≤ 0)
    (hp : Term F n α) (hn : n < 2*m+1) :
    (∫ t, F t * bead (jet m) A e t) = 0 := by
  rw [bead_term ha ha' he (hp.higher hn),zero_mul]

lemma jet_int (n : ℕ) : Integrable (jet n) :=
  (jet_lamp _).cont.integrable_of_hasCompactSupport (jet_lamp _).compact

end Gravity.QEI.Band
