import Gpt.GrailQBandFlux

/-! A leading coefficient calculus for compactly supported integrands.
`Term` carries exactly what the cancellations use, with no polynomial casts. -/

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

structure Term (p : ℝ → ℝ) (n : ℕ) (α : ℝ) : Prop where
  cont : Continuous p
  apply : ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
    (∀ i < n, Both.J f i = 0) → (∫ t, p t * f t) = α*Both.J f n

lemma Term.const (r : ℝ) : Term (fun _ => r) 0 r :=
  ⟨continuous_const,fun _ _ _ => by simp [Both.J,integral_const_mul]⟩

lemma Term.higher (hf : Term F n α) (h : n < m) : Term F m 0 := by
  refine ⟨hf.cont,fun hg hk hz => ?_⟩
  rw [hf.apply hg hk (fun i hi => hz i (hi.trans h)),hz _ h,mul_zero,zero_mul]

lemma Term.add (hf : Term F n α) (hg : Term G n β) :
    Term (fun t => F t + G t) n (α+β) := by
  refine ⟨hf.cont.add hg.cont,?_⟩
  intro f hc hk hz
  have hi : Integrable (fun t => F t * f t) :=
    (hf.cont.mul hc).integrable_of_hasCompactSupport hk.mul_left
  have hj : Integrable (fun t => G t * f t) :=
    (hg.cont.mul hc).integrable_of_hasCompactSupport hk.mul_left
  simp_rw [add_mul]
  rw [integral_add hi hj,
    hf.apply hc hk hz,hg.apply hc hk hz]

lemma J_weight (f : ℝ → ℝ) (k l : ℕ) :
    Both.J (fun t => t^k * f t) l = Both.J f (k+l) := by
  simp only [Both.J,pow_add]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma Term.weigh (hg : Term G m β) (hf : Continuous F) (hk : HasCompactSupport F)
    (hz : ∀ i < n+m, Both.J F i = 0) (k : ℕ) (h : k ≤ n) :
    Both.J (fun t => G t * F t) k = β*Both.J F (k+m) := by
  have he := hg.apply (f := fun t => t^k * F t) ((continuous_id'.pow _).mul hf)
    hk.mul_left (fun i hi => by rw [J_weight,hz _ (by omega)])
  rw [J_weight] at he
  rw [←he,Both.J]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma Term.mul (hf : Term F n α) (hg : Term G m β) :
    Term (fun t => F t * G t) (n+m) (α*β) := by
  refine ⟨hf.cont.mul hg.cont,?_⟩
  intro f hc hk hz
  have he := hf.apply (f := fun t => G t * f t) (hg.cont.mul hc) hk.mul_left (fun i hi => by
    rw [hg.weigh hc hk hz i hi.le,hz _ (by omega),mul_zero])
  rw [hg.weigh hc hk hz n le_rfl] at he
  simp only [mul_assoc]
  exact he

lemma Term.scale (hf : Term F n α) (r : ℝ) :
    Term (fun t => r * F t) n (r*α) := by
  simpa only [zero_add] using (Term.const r).mul hf

lemma Term.offset (hf : Term F n α) (hn : 0 < n) (r : ℝ) :
    Term (fun t => F t+r) n α := by
  simpa only [add_zero] using hf.add ((Term.const r).higher hn)

lemma Term.power (hf : Term F n α) (m : ℕ) :
    Term (fun t => F t^m) (n*m) (α^m) := by
  induction m with
  | zero => simpa only [pow_zero,mul_zero] using Term.const 1
  | succ k ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul hf

lemma Term.aff (a b : ℝ) : Term (fun t => a*t+b) 1 a := by
  have hu : Term (fun t => t) 1 1 :=
    ⟨continuous_id',fun _ _ _ => by simp only [Both.J,pow_one,one_mul]⟩
  simpa only [mul_one] using (hu.scale a).offset (by decide) b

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

def poly (H : ℝ → ℝ) (j : ℕ) (s y : ℝ) := taylorWithinEval H j univ s y

def coeff (H : ℝ → ℝ) (j : ℕ) (s : ℝ) := (j.factorial:ℝ)⁻¹ * iteratedDeriv j H s

lemma poly_formula (H : ℝ → ℝ) (j : ℕ) (s y : ℝ) :
    poly H j s y = ∑ i ∈ Finset.range (j+1), coeff H i s * (y-s)^i := by
  rw [poly,taylor_within_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_univ,coeff,smul_eq_mul]
  ring

lemma Lamp.poly_zero (hh : Lamp H) (j : ℕ) (hs : s ∉ Icc (1:ℝ) 2) (y : ℝ) :
    poly H j s y = 0 := by
  rw [poly_formula]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff,(hh.all i).zero hs,mul_zero,zero_mul]

lemma Term.poly (hf : Term F 2 α) (H : ℝ → ℝ) (j : ℕ) (s : ℝ) :
    Term (fun t => Band.poly H j s (F t)) (2*j) (coeff H j s * α^j) := by
  induction j with
  | zero =>
    simpa only [poly_formula,zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,
      mul_one,mul_zero] using Term.const (coeff H 0 s)
  | succ k ih =>
    have he (t : ℝ) : Band.poly H (k+1) s (F t) =
        Band.poly H k s (F t) + coeff H (k+1) s * (F t-s)^(k+1) := by
      rw [poly_formula,Finset.sum_range_succ,poly_formula]
    simp_rw [he]
    simpa only [zero_add,sub_eq_add_neg] using
      (ih.higher (show 2*k < 2*(k+1) by omega)).add
        (((hf.offset (by decide) (-s)).power (k+1)).scale (coeff H (k+1) s))

lemma Lamp.error (hh : Lamp H) (j : ℕ) :
    ∃ B, 0 < B ∧ ∀ s y : ℝ, |H y-poly H j s y| ≤ B * |y-s|^(j+1) := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport (iteratedDeriv (j+1) H))
    from (hh.all _).compact).exists_bound_of_continuousOn (hh.all _).cont.continuousOn
  let D := max C 1
  have hd : 0 < D := lt_max_of_lt_right zero_lt_one
  have hb (x : ℝ) : |iteratedDeriv (j+1) H x| ≤ D := by
    by_cases hz : x ∈ tsupport (iteratedDeriv (j+1) H)
    · rw [←Real.norm_eq_abs]
      exact (hC _ hz).trans (le_max_left ..)
    rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
    exact hd.le
  let R : ℝ := ((j+1).factorial:ℝ)
  have hr : 0 < R := by unfold R; positivity
  refine ⟨D/R,div_pos hd hr,fun s y => ?_⟩
  rcases eq_or_ne s y with rfl|hs
  · rw [poly,taylorWithinEval_self,sub_self,abs_zero]
    exact mul_nonneg (div_nonneg hd.le hr.le) (by positivity)
  obtain ⟨u,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := j) hs
    ((hh.smooth.of_le (by simp)).contDiffOn)
  have hm : taylorWithinEval H j (uIcc s y) s y = poly H j s y := by
    rw [taylor_within_apply,poly_formula]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hs)
      ((hh.smooth.of_le (by simp)).contDiffAt) left_mem_uIcc,coeff,smul_eq_mul]
    ring
  rw [hm] at he
  rw [he,abs_div,abs_mul,abs_pow,abs_of_pos hr,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb u) (by positivity)) hr.le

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

def markAt (v a b : Vel) (R : ℝ) := oval v (b-a) / R^2

def token (j k : ℕ) (R s u : ℝ) := u^k * poly (screen j k) j s (u^2/R^2)

def test (v : Vel) (j k : ℕ) := (defect v)^(2*j+k) / (j.factorial:ℝ)

def principal (S : Tensor) (v a : Vel) (j k : ℕ) (R : ℝ) (b : Vel) :=
  ∫ t : ℝ, token j k R (markAt v a b R) (clock v a b t) * line S v b t

lemma token_term (v a b : Vel) (j k : ℕ) (R s : ℝ) :
    Term (fun t => token j k R s (clock v a b t)) (2*j+k)
      (test v j k / R^(2*j) * iteratedDeriv j (screen j k) s) := by
  have hh : Term (clock v a b) 1 (defect v) := by
    unfold clock
    simpa only [sub_eq_add_neg] using
      Term.aff (defect v) (-dot v (b-a))
  have hg : Term (fun t => clock v a b t^2/R^2) 2 ((R^2)⁻¹ * defect v^2) := by
    simpa only [div_eq_inv_mul,Nat.one_mul] using (hh.power 2).scale ((R^2)⁻¹)
  have he := (hh.power k).mul (hg.poly (screen j k) j s)
  rw [Nat.one_mul,add_comm k] at he
  convert he using 1
  · rfl
  unfold test coeff
  ring

lemma oval_scale (v b : Vel) (r : ℝ) : oval v (r • b) = r^2 * oval v b := by
  have he : dot v (r • b) = r*dot v b := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [oval,oval,he,a2_smul]
  ring

lemma mark_stretch (v a z : Vel) (hr : 0 < R) :
    markAt v a (stretch a R z) R = oval v z := by
  rw [markAt,stretch,add_sub_cancel_left,oval_scale,mul_div_cancel_left₀ _
    (sq_pos_of_pos hr).ne']

lemma principal_point (h : C1 S) (hv : v ∈ Stable S) (a b : Vel) (j k : ℕ)
    (hz : ∀ i < 2*j+k, ZeroRay S i) (hp : v ∈ Patch S) (R : ℝ) :
    principal S v a j k R b = test v j k/R^(2*j) *
      (iteratedDeriv j (screen j k) (markAt v a b R) * rayMoment S (2*j+k) v b) := by
  have hh (i : ℕ) : J (line S v b) i = rayMoment S i v b := read_power h hv i b
  rw [principal,(token_term ..).apply (read_continuous h v b) (read_compact hv b)
    (fun i hi => (hh i).trans (hz i hi v hp b)),hh,mul_assoc]

lemma principal_main (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (hp : v ∈ Patch S) (a : Vel) (j k : ℕ)
    (hz : ∀ i < 2*(j+1)+k, ZeroRay S i) (hr : 0 < R) :
    (∫ b, principal S v a (j+1) k R b) =
      R^3 * (test v (j+1) k/R^(2*(j+1)) *
        (mass v (iteratedDeriv (j+1) (screen (j+1) k)) *
          rayMoment S (2*(j+1)+k) v a)) := by
  let n := 2*(j+1)+k-1
  have hn : n+1 = 2*(j+1)+k := by unfold n; omega
  have h₀ : ZeroRay S n := hz n (by omega)
  have hn' : Spent S n := by
    have hu := hz (n-1) (by omega)
    have h₁ := hu.spent (hz _ (by omega)) h hs
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h₁
  have ha := ((screen_lamp (j+1) k).all j).mean h₀ hn' h hs hc hp a R
  rw [hn,←iteratedDeriv_succ] at ha
  have he (z : Vel) : principal S v a (j+1) k R (stretch a R z) =
      test v (j+1) k/R^(2*(j+1)) *
      product S (2*(j+1)+k) v a (iteratedDeriv (j+1) (screen (j+1) k)) R z := by
    rw [principal_point h hp.1 _ _ _ _ hz hp,mark_stretch _ _ _ hr]
    rfl
  have ht := stretch_int (principal S v a (j+1) k R) a hr
  simp_rw [he] at ht
  rw [integral_const_mul,ha] at ht
  exact ht.symm

end Gravity.QEI.Band
