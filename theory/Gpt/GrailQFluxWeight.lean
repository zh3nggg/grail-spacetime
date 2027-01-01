import Gpt.GrailQFluxChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Light-speed layers. The weight K is nonnegative, may grow like 1/δ,
but its product with the null defect 1−|v|² is bounded uniformly. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

abbrev θ := Real.smoothTransition
abbrev slope := deriv θ
open Real.smoothTransition

lemma θ_diff : Differentiable ℝ θ :=
  (show ContDiff ℝ 1 θ from Real.smoothTransition.contDiff).differentiable one_ne_zero

lemma θ_one : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff

lemma slope_cont : Continuous slope := θ_one.continuous_deriv le_rfl
lemma slope_pos (t : ℝ) : 0 ≤ slope t := Real.smoothTransition.monotone.deriv_nonneg

lemma slope_left (ht : t ≤ 0) : slope t = 0 := by
  have he : IsLocalMin θ t :=
    Eventually.of_forall (fun u => (zero_of_nonpos ht).trans_le (nonneg u))
  exact he.deriv_eq_zero

lemma slope_right (ht : 1 ≤ t) : slope t = 0 := by
  have he : IsLocalMax θ t :=
    Eventually.of_forall (fun u => (le_one u).trans_eq (one_of_one_le ht).symm)
  exact he.deriv_eq_zero

lemma slope_peak : ∃ t ∈ Ioo (0:ℝ) 1, slope t = 1 := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope θ zero_lt_one θ_diff.continuous.continuousOn
    θ_diff.differentiableOn
  exact ⟨t,ht,by simpa [θ,slope] using he⟩

lemma slope_cap : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, slope t ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    slope_cont.continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro t
  rcases le_or_gt t 0 with ht|ht
  · rw [slope_left ht]
    exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt 1 t with hh|hh
  · rw [slope_right hh]
    exact zero_le_one.trans (le_max_right _ _)
  exact (le_abs_self _).trans ((hC t ⟨ht.le,hh.le⟩).trans (le_max_left _ _))

def H (δ : ℝ) (v : Vel) := θ ((1-a2 v)/δ)
def K (δ : ℝ) (v : Vel) := slope ((1-a2 v)/δ) / δ

lemma H_nonneg (δ : ℝ) (v : Vel) : 0 ≤ H δ v := nonneg _
lemma H_le (δ : ℝ) (v : Vel) : H δ v ≤ 1 := le_one _
lemma K_nonneg (hδ : 0 < δ) (v : Vel) : 0 ≤ K δ v :=
  div_nonneg (slope_pos _) hδ.le

lemma H_core (hδ : 0 < δ) (hv : a2 v ≤ 1-δ) : H δ v = 1 :=
  one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))

lemma H_off (hδ : 0 < δ) (hv : 1 ≤ a2 v) : H δ v = 0 :=
  zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

lemma K_off (hδ : 0 < δ) (hv : 1 ≤ a2 v) : K δ v = 0 := by
  unfold K
  rw [slope_left (div_nonpos_of_nonpos_of_nonneg (by linarith : 1-a2 v ≤ 0) hδ.le),
    zero_div]

lemma K_core (hδ : 0 < δ) (hv : a2 v ≤ 1-δ) : K δ v = 0 := by
  unfold K
  rw [slope_right ((le_div_iff₀ hδ).mpr (by linarith : 1*δ ≤ 1-a2 v)),zero_div]

lemma K_inside (hδ : 0 < δ) (hv : K δ v ≠ 0) : 1-δ < a2 v ∧ a2 v < 1 :=
  ⟨lt_of_not_ge (fun h => hv (K_core hδ h)),lt_of_not_ge (fun h => hv (K_off hδ h))⟩

lemma defect_bound {C : ℝ} (hc : 1 ≤ C) (h : ∀ t, slope t ≤ C) (hδ : 0 < δ) (v : Vel) :
    |(1-a2 v)*K δ v| ≤ C := by
  by_cases hv : K δ v = 0
  · simpa [hv] using zero_le_one.trans hc
  obtain ⟨hl,hu⟩ := K_inside hδ hv
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (K_nonneg hδ _))]
  refine (mul_le_mul_of_nonneg_right (by linarith : 1-a2 v ≤ δ) (K_nonneg hδ _)).trans ?_
  rw [K,mul_div_cancel₀ _ hδ.ne']
  exact h _

lemma H_smooth (δ : ℝ) : ContDiff ℝ 1 (H δ) := by
  unfold H
  exact θ_one.comp ((contDiff_const.sub (a2_smooth.of_le (by simp))).div_const δ)

lemma K_cont (δ : ℝ) : Continuous (K δ) :=
  (slope_cont.comp ((continuous_const.sub a2_cont).div_const δ)).div_const δ

lemma H_compact (hδ : 0 < δ) : HasCompactSupport (H δ) := by
  apply HasCompactSupport.of_support_subset_isCompact unit_ball
  intro v hv
  exact (lt_of_not_ge (fun h => hv (H_off hδ h))).le

lemma K_compact (hδ : 0 < δ) : HasCompactSupport (K δ) := by
  apply HasCompactSupport.of_support_subset_isCompact unit_ball
  intro v hv
  exact (K_inside hδ hv).2.le

def velDot (v n : Vel) := ∑ i, v i*n i

lemma a2_path (v n : Vel) :
    HasDerivAt (fun t : ℝ => a2 (v+t • n)) (2*velDot v n) 0 := by
  have he (i : Fin 3) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t : ℝ => ((v+t • n) i)^2) (2*v i*n i) 0 := by
    simpa [Pi.pow_apply] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (n i)).const_add (v i)).pow 2
  simpa only [a2,velDot,Finset.mul_sum,mul_assoc] using HasDerivAt.fun_sum he

lemma H_gradient (δ : ℝ) (v n : Vel) : D n (H δ) v = -2 * K δ v * velDot v n := by
  have hd := D.path (H_smooth δ) n v
  have he := ((a2_path v n).const_sub 1).div_const δ
  have hx := (θ_diff _).hasDerivAt.comp 0 he
  refine (hd.unique hx).trans ?_
  simp only [zero_smul,add_zero,K,slope]
  ring

lemma H_pull (δ : ℝ) (i : Fin 3) (p : Chart) :
    D (unitX i) (fun z : Chart => H δ z.2) p = -2 * K δ p.2 * V i p := by
  have hd := D.path ((H_smooth δ).comp contDiff_snd) (unitX i) p
  have he (r : ℝ) : (p+r • unitX i).2 = p.2+r • Pi.single i (1:ℝ) := rfl
  simp only [Function.comp_def,he] at hd
  refine (hd.unique (D.path (H_smooth δ) (Pi.single i (1:ℝ)) p.2)).trans ?_
  rw [H_gradient]
  simp [velDot,Pi.single_apply,V,mul_ite]

#print axioms H_gradient
#print axioms defect_bound

end Gravity.QEI.Flux

/-! Compact tests and exact conservation in distributions. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

def budget (S : Tensor) (o : Pt) (f : Chart → ℝ) (p : Chart) :=
  (∑ i, D (unitX i) f p * J S o i p) + f p*(correction S o p + 2*density S o p) -
    p.1 * D unitT f p * density S o p

lemma decompose (h : C1 S) (hc : Conserved S) (o : Pt)
    {f : Chart → ℝ} (hf : ContDiff ℝ 1 f) (p : Chart) :
    budget S o f p =
    (∑ i : Fin 3, D (unitX i) (fun z => f z * J S o i z) p) -
     D unitT (fun z => f z * (T z * density S o z)) p := by
  have he (i : Fin 3) := D.mul hf (h.J_smooth o i) (unitX i) p
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,divergence h hc]
  rw [D.mul hf (T.smooth.mul (h.density_smooth o)),
    D.mul T.smooth (h.density_smooth o),D.T_self]
  unfold budget T
  ring

lemma budget_zero (h : C1 S) (hc : Conserved S) (o : Pt)
    {f : Chart → ℝ} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    Integrable (budget S o f) ∧ (∫ p, budget S o f p) = 0 := by
  let := volume_chart
  let A (i : Fin 3) := fun z => f z * J S o i z
  let B := fun z => f z * (T z * density S o z)
  have ia (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (D (unitX i) (A i)) :=
    D.integrable volume (hf.mul (h.J_smooth o i)) hk.mul_right (unitX i)
  have ib : Integrable (D unitT B) :=
    D.integrable volume (hf.mul (T.smooth.mul (h.density_smooth o))) hk.mul_right unitT
  have ha (i : Fin 3) : (∫ p, D (unitX i) (A i) p) = 0 :=
    D.zero volume (hf.mul (h.J_smooth o i)) hk.mul_right (unitX i)
  have hb : (∫ p, D unitT B p) = 0 :=
    D.zero volume (hf.mul (T.smooth.mul (h.density_smooth o))) hk.mul_right unitT
  rw [show budget S o f = (fun p => (∑ i, D (unitX i) (A i) p) - D unitT B p) from
    funext (decompose h hc o hf)]
  have hs := integrable_finsetSum _ ia
  refine ⟨hs.sub ib,?_⟩
  rw [integral_sub hs ib,integral_finsetSum _ ia,hb]
  simp [ha]

lemma product_support {χ : ℝ → ℝ} {ψ : Vel → ℝ}
    (hc : HasCompactSupport χ) (hp : HasCompactSupport ψ) :
    HasCompactSupport (fun p : Chart => χ p.1 * ψ p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.prod hp)
  intro p h
  have hh : χ p.1 * ψ p.2 ≠ 0 := h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hh
  exact ⟨subset_tsupport χ h₁,subset_tsupport ψ h₂⟩

lemma product_T {χ : ℝ → ℝ} {ψ : Vel → ℝ}
    (hc : ContDiff ℝ 1 χ) (hp : ContDiff ℝ 1 ψ) (p : Chart) :
    D unitT (fun z : Chart => χ z.1 * ψ z.2) p = deriv χ p.1 * ψ p.2 := by
  have hd := D.path ((hc.comp contDiff_fst).mul (hp.comp contDiff_snd)) unitT p
  have he (r : ℝ) : p + r • unitT = (p.1+r,p.2) := by ext <;> simp [unitT]
  simp only [he,Function.comp_def] at hd
  have ht := ((hc.differentiable one_ne_zero _).hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add p.1)).mul_const (ψ p.2)
  exact (hd.unique ht).trans (by simp)

lemma product_X {χ : ℝ → ℝ} {ψ : Vel → ℝ}
    (hc : ContDiff ℝ 1 χ) (hp : ContDiff ℝ 1 ψ) (i : Fin 3) (p : Chart) :
    D (unitX i) (fun z : Chart => χ z.1 * ψ z.2) p =
      χ p.1 * D (Pi.single i (1:ℝ)) ψ p.2 := by
  have hd := D.path ((hc.comp contDiff_fst).mul (hp.comp contDiff_snd)) (unitX i) p
  have he (r : ℝ) : p + r • unitX i = (p.1,p.2+r • Pi.single i (1:ℝ)) := by
    ext <;> simp [unitX]
  simp only [he,Function.comp_def] at hd
  exact hd.unique ((D.path hp (Pi.single i (1:ℝ)) p.2).const_mul (χ p.1))

#print axioms budget_zero

end Gravity.QEI.Flux

/-! Exact cancellation of the singular light-speed layer in a compact
test plus its null contraction. The only surviving factor is s Kδ. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {ψ : Vel → ℝ} {χ : ℝ → ℝ}

def test (χ : ℝ → ℝ) (ψ : Vel → ℝ) (δ : ℝ) (p : Chart) :=
  χ p.1 * (ψ p.2 * H δ p.2)

def edge (S : Tensor) (o : Pt) (χ : ℝ → ℝ) (ψ : Vel → ℝ) (δ : ℝ) (p : Chart) :=
  2 * χ p.1 * ψ p.2 * K δ p.2 * W S o p

def cross (S : Tensor) (o : Pt) (ψ : Vel → ℝ) (p : Chart) :=
  ∑ i : Fin 3, D (Pi.single i (1:ℝ)) ψ p.2 * J S o i p

lemma test_decompose (S : Tensor) (o : Pt) (hc : ContDiff ℝ 1 χ)
    (hp : ContDiff ℝ 1 ψ) (δ : ℝ) (p : Chart) :
    budget S o (test χ ψ δ) p + edge S o χ ψ δ p =
      (χ p.1 * H δ p.2) * cross S o ψ p +
      (χ p.1 * ψ p.2 * H δ p.2) * (correction S o p + 2*density S o p) -
      (p.1 * deriv χ p.1 * ψ p.2 * H δ p.2) * density S o p +
      (2*χ p.1*ψ p.2*((1-a2 p.2)*K δ p.2)) * density S o p := by
  have he (i : Fin 3) : D (unitX i) (test χ ψ δ) p * J S o i p =
      χ p.1 * H δ p.2 * (D (Pi.single i (1:ℝ)) ψ p.2 * J S o i p) -
      2 * χ p.1 * ψ p.2 * K δ p.2 * (V i p * J S o i p) := by
    unfold test
    rw [product_X hc (hp.mul (H_smooth δ)),D.mul hp (H_smooth δ),H_gradient]
    simp [velDot,Pi.single_apply,V,mul_ite]
    ring
  unfold budget
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,radial]
  unfold edge cross test
  rw [product_T hc (hp.mul (H_smooth δ))]
  ring

def errorSize (A B C : ℝ) := 24*A + 8 + B + 2*C

structure Angular (ψ : Vel → ℝ) (A : ℝ) : Prop where
  smooth : ContDiff ℝ 1 ψ
  cap : 1 ≤ A
  pos : ∀ v, 0 ≤ ψ v
  small : ∀ v, ψ v ≤ 1
  bound : ∀ v i, |D (Pi.single i (1:ℝ)) ψ v| ≤ A

structure Annulus (χ : ℝ → ℝ) (R B : ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  compact : HasCompactSupport χ
  cap : 0 ≤ B
  vanish : ∀ t, |t| < R → χ t = 0 ∧ deriv χ t = 0
  small : ∀ t, |χ t| ≤ 1
  bound : ∀ t, |t * deriv χ t| ≤ B

variable {A B C : ℝ}

lemma Angular.cross_bound (hp : Angular ψ A) (S : Tensor) (o : Pt) (hv : a2 p.2 ≤ 1) :
    |cross S o ψ p| ≤ 24*A*gross S o p := by
  have he (i : Fin 3) : |D (Pi.single i (1:ℝ)) ψ p.2 * J S o i p| ≤ A*(8*gross S o p) := by
    rw [abs_mul]
    exact mul_le_mul (hp.bound p.2 i) (J_bound S o i hv) (abs_nonneg _) (zero_le_one.trans hp.cap)
  unfold cross
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_)
  simp
  ring

lemma Angular.abs_bound (hp : Angular ψ A) (v : Vel) : |ψ v| ≤ 1 :=
  (abs_of_nonneg (hp.pos _)).trans_le (hp.small _)

lemma tiny_product {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

lemma polarized {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma bulk_bound (S : Tensor) (o : Pt) (hp : Angular ψ A) (ht : Annulus χ R B)
    (hC : 1 ≤ C) (h : ∀ t, slope t ≤ C) (hδ : 0 < δ) (p : Chart) :
    |budget S o (test χ ψ δ) p + edge S o χ ψ δ p| ≤
      errorSize A B C * mask S o p := by
  rw [test_decompose S o ht.smooth hp.smooth]
  by_cases hu : p ∈ inside
  · rw [mask,Set.indicator_of_mem hu]
    have hv : a2 p.2 ≤ 1 := (show a2 p.2 < 1 from hu).le
    have hh := (abs_of_nonneg (H_nonneg δ p.2)).trans_le (H_le δ p.2)
    have hψ := hp.abs_bound p.2
    have hχ := ht.small p.1
    have h₁ := polarized (tiny_product hχ hh) (hp.cross_bound S o hv)
    have h₂ := polarized (tiny_product (tiny_product hχ hψ) hh)
      ((abs_add_le _ _).trans (add_le_add (correction_bound S o hv)
        (polarized (show |(2:ℝ)| ≤ 2 by norm_num) (density_bound S o hv))))
    have h₃ := polarized (polarized (polarized (ht.bound p.1) hψ) hh) (density_bound S o hv)
    have h₄ := polarized (polarized (polarized (polarized (show |(2:ℝ)| ≤ 2 by norm_num)
      hχ) hψ) (defect_bound hC h hδ p.2)) (density_bound S o hv)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq ?_)
    unfold errorSize
    ring
  have hv : 1 ≤ a2 p.2 := le_of_not_gt hu
  simp [mask,hu,H_off hδ hv,K_off hδ hv]

#print axioms test_decompose
#print axioms bulk_bound

end Gravity.QEI.Flux
