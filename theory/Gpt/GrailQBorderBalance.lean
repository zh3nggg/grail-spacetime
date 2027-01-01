import Gpt.GrailQBorderTrial

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

def main (v : Vel) (n : ℕ) (j : Fin 4) (F : Vel → ℝ)
    (H : Form) (x : ℝ) (z : Vel) :=
  x^(n+1) * scan v j F H z -
    (n+1:ℝ)*(x^n*(heat v H 0 j*F z))

def rest (v : Vel) (n : ℕ) (j : Fin 4) (F : Vel → ℝ)
    (H : Form) (x : ℝ) (z : Vel) :=
  x^(n+1) * F z * cross H (driver 0) (basis v j)

lemma main_rescale (hf : Reg F) (hn : Bias n F) (hz : z ≠ 0) (ht : t ≠ 0)
    (v : Vel) (j : Fin 4) (H : Form) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    main v n j F H (t*x) (t • z) = y*main v n j F (y⁻¹ • H) x z := by
  rw [main,main,hn.spatial hf hz ht,mul_left_comm ((t*x)^n),hn.straight hz ht,
    scan_smul,heat,heat,cross_scaled]
  field_simp

lemma rest_rescale (hn : Bias n F) (hz : z ≠ 0) (ht : t ≠ 0)
    (v : Vel) (j : Fin 4) (H : Form) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    rest v n j F H (t*x) (t • z) = t*(y*rest v n j F (y⁻¹ • H) x z) := by
  rw [rest,rest,hn.weighted hz ht,cross_scaled]
  field_simp

namespace Lab.Guard
variable {A : Lab S v} (G : A.Guard) (W : C(A.Points,ℝ) →L[ℝ] ℝ)

def bulk (n : ℕ) (j : Fin 4) (F : Vel → ℝ) : C(A.Points,ℝ) :=
  let P := G.frame W
  P.a^(n+1) * P.scan j F - (n+1:ℝ) • (P.a^n * (P.T 0 j * P.atLine F 0))

def fee (n : ℕ) (j : Fin 4) (F : Vel → ℝ) : C(A.Points,ℝ) :=
  let P := G.frame W
  P.a^(n+1)*P.atLine F 0 * (⟨fun z => cross z.val.2 (driver 0) (basis v j),
    by unfold cross; fun_prop⟩ : C(A.Points,ℝ))

lemma loc (z : A.Points) : (G.frame W).y 0 z = place v (A.source z) := by
  simpa only [off_zero] using (show (G.frame W).y 0 z = off v 0 (A.source z) from rfl)

lemma scan_at (hf : Reg F) (j : Fin 4) (z : A.Points) :
    (G.frame W).scan j F z = scan v j F z.val.2 (place v (A.source z)) := by
  simp only [Frame.scan,sum_apply,mul_apply,scan]
  apply Finset.sum_congr rfl
  intro i _
  rw [(G.frame W).reg_apply (hf.dx i) (G.frame W).zero,G.loc]
  rfl

lemma bulk_at (hf : Reg F) (n : ℕ) (j : Fin 4) (z : A.Points) :
    G.bulk W n j F z = main v n j F z.val.2 (tau v (A.source z)) (place v (A.source z)) := by
  simp only [bulk,sub_apply,smul_apply,smul_eq_mul,pow_apply,mul_apply,
    G.scan_at W hf,(G.frame W).reg_apply hf (G.frame W).zero,G.loc]
  rfl

lemma fee_at (hf : Reg F) (n : ℕ) (j : Fin 4) (z : A.Points) :
    G.fee W n j F z = rest v n j F z.val.2 (tau v (A.source z)) (place v (A.source z)) := by
  simp only [fee,pow_apply,mul_apply,(G.frame W).reg_apply hf (G.frame W).zero,G.loc]
  rfl

lemma rel_time (ht : A.N ≤ |p.1|) (hs : S (flat p) ≠ 0) :
    tau v p = p.1*tau v (A.source ⟨_,A.membership ht hs⟩) := by
  have hx := abs_pos.mp ((zero_lt_one.trans_le A.hn).trans_le ht)
  exact (congrArg (tau v) (embedded hx)).trans (map_smul (tau v) _ _)

end Lab.Guard
end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

namespace Lab.Guard.Sweep
variable {A : Lab S v} {G : A.Guard} (Q : G.Sweep) (W : C(A.Points,ℝ) →L[ℝ] ℝ)

lemma trial_late (hf : Reg F) (hn : Bias n F) (m : ℕ) (j : Fin 4)
    (hs : S (flat p) ≠ 0) (ht : A.N ≤ |p.1|) :
    A.test (G.bulk W n j F) (Q.lo m) (Q.hi m) p - costate S v j (Q.trial m n F) p =
      (p.1*deriv (Q.timed m) p.1) * (mass S p * A.pull (G.fee W n j F) (point S p)) := by
  let z : A.Points := ⟨_,A.membership ht hs⟩
  have hx := abs_pos.mp ((zero_lt_one.trans_le A.hn).trans_le ht)
  have he : place v p = p.1 • place v (A.source z) := rescaled _ hx
  have hh : main v n j F (S (flat p)) (tau v p) (place v p) =
      mass S p * A.pull (G.bulk W n j F) (point S p) := by
    rw [rel_time ht hs,he, A.pull_mem _ (A.membership ht hs), G.bulk_at W hf]
    exact main_rescale hf hn (G.base_free z) hx v j _ _ (active hs).ne'
  have hr : rest v n j F (S (flat p)) (tau v p) (place v p) =
      p.1*(mass S p * A.pull (G.fee W n j F) (point S p)) := by
    rw [rel_time ht hs,he,A.pull_mem _ (A.membership ht hs),G.fee_at W hf]
    exact rest_rescale hn (G.base_free z) hx v j _ _ (active hs).ne'
  rw [Lab.test,mul_assoc,←hh,trial,
    evaluate (Q.timed_reg m) (testPower_reg n) (hf.diff (G.window_free hs ht)),
    testPower_deriv]
  unfold main testPower
  change Q.timed m p.1 * _ - _ = _
  unfold rest at hr
  linear_combination deriv (Q.timed m) p.1 * hr

lemma trial_value (hf : Reg F) (hn : Bias n F) (m : ℕ) (j : Fin 4) (p : Chart) :
    A.test (G.bulk W n j F) (Q.lo m) (Q.hi m) p - costate S v j (Q.trial m n F) p =
      (p.1*deriv (Q.timed m) p.1) * (mass S p * A.pull (G.fee W n j F) (point S p)) := by
  by_cases hs : S (flat p) = 0
  · simp [Lab.test,hs,costate,cross_zero,mass,elt]
  rcases le_total A.N |p.1| with ht|ht
  · exact Q.trial_late W hf hn m j hs ht
  have hv : currentVec (Q.trial m n F) p = 0 := by
    ext i
    simp [currentVec,D,(Q.trial_zero m n F ht).fderiv_eq]
  have F₀ := (Q.timed_zero m ht).self_of_nhds
  have hh : deriv (Q.timed m) p.1 = 0 := by
    have hu : Q.timed m =ᶠ[𝓝 p.1] fun _ => 0 := by
      have hh : Continuous (fun t : ℝ => (t,p.2)) := by fun_prop
      exact (hh.tendsto p.1).eventually (Q.timed_zero m ht)
    simp [hu.deriv_eq]
  unfold timed at F₀
  simp [hh,F₀,costate,cross,hv,Lab.test]

lemma edge_bound (m : ℕ) (hC : 0 < K)
    (hh : ∀ t : ℝ, |2*t^2*deriv (step (Q.lo m) (Q.hi m)) (t^2)| ≤ K ∧
      (2*t^2*deriv (step (Q.lo m) (Q.hi m)) (t^2) ≠ 0 →
        t ∈ bracket (Q.lo m-1) (Q.lo m) ∨ t ∈ bracket (Q.hi m-1) (Q.hi m)))
    (p : Chart) : |p.1*deriv (Q.timed m) p.1| * mass S p ≤ K*Q.edges m p := by
  rw [Q.timed_jet]
  by_cases hz : 2*p.1^2 * deriv (step (Q.lo m) (Q.hi m)) (p.1^2) = 0
  · rw [hz,abs_zero,zero_mul]
    exact mul_nonneg hC.le (Q.edges_nonneg _ _)
  refine mul_le_mul (hh p.1).1 ?_ (mass_nonneg _ _) hC.le
  have he (r : ℝ) (hr : p.1 ∈ bracket (r-1) r) :
      tab S (r-G.K) (r+G.K) p = mass S p := by
    obtain ⟨hl,hu⟩ := mem_bracket.mp hr
    exact tab_in (mem_bracket.mpr
      ⟨(Real.exp_le_exp.mpr (by linarith [G.large])).trans hl,
        hu.trans (Real.exp_le_exp.mpr (by linarith [G.large]))⟩) _
  unfold edges
  rcases (hh p.1).2 hz with ht|ht
  · rw [he _ ht];exact le_add_of_nonneg_right (tab_nonneg ..)
  rw [he _ ht];exact le_add_of_nonneg_left (tab_nonneg ..)

end Lab.Guard.Sweep
end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

namespace Lab.Guard.Sweep
variable {A : Lab S v} {G : A.Guard} (Q : G.Sweep) {W : C(A.Points,ℝ) →L[ℝ] ℝ}

theorem flow (hw : Q.Realizes W) : (G.frame W).Flow := by
  intro n F hf hn j
  let f := G.bulk W n j F
  have he : W f = 0 := by
    apply tendsto_nhds_unique (hw f)
    obtain ⟨K,hK,hh⟩ := step_d
    apply Q.vanishing (K*(2*Q.B) * ‖G.fee W n j F‖)
    refine Eventually.of_forall fun m => ?_
    have ht := Q.trial_int m n hf j
    rw [←sub_zero (∫ p, A.test f (Q.lo m) (Q.hi m) p),← ht.2,
      ←integral_sub (A.test_int f (Q.ordered m)) ht.1,←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (((Q.edges_int m).const_mul K).mul_const ‖G.fee W n j F‖)
      (Eventually.of_forall ?_)).trans ?_
    · intro p
      rw [Q.trial_value W hf hn m j,Real.norm_eq_abs,abs_mul,abs_mul (mass S p),
        abs_of_nonneg (mass_nonneg S p),←mul_assoc]
      exact mul_le_mul (Q.edge_bound m hK (hh _ _) p) (A.pull_bound _ _)
        (abs_nonneg _) (mul_nonneg hK.le (Q.edges_nonneg _ _))
    rw [integral_mul_const,integral_const_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Q.edges_paid _) hK.le) (norm_nonneg _)
  unfold f bulk at he
  rw [map_sub,map_smul,smul_eq_mul] at he
  exact sub_eq_zero.mp he

theorem limit_link (hw : Q.Realizes W) :
    (G.frame W).link 1 (power 0 0 1) = 0 :=
  (G.frame W).obstruction (Q.angular hw) (Q.flow hw)

end Lab.Guard.Sweep
end Gravity.QEI.Border
