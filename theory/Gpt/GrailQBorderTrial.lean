import Gpt.GrailQBorderDivergence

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
variable {F : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

lemma off_zero (v : Vel) : off v 0 = place v := by
  apply ContinuousLinearMap.ext
  intro p
  simp [off_def]

lemma Bias.straight (h : Bias n F) (hz : z ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    (t*x)^n * F (t • z) = x^n * F z := by
  have he : F (t • z) = t^(-(n:ℤ))*F z := h t ht z hz
  rw [he,mul_pow,zpow_neg,zpow_natCast]
  field_simp

lemma Bias.weighted (h : Bias n F) (hz : z ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    (t*x)^(n+1) * F (t • z) = t * (x^(n+1)*F z) := by
  rw [pow_succ',mul_assoc,h.straight hz ht,pow_succ x]
  ring

lemma Bias.spatial (h : Bias n F) (hf : Reg F) (hz : z ≠ 0) (ht : t ≠ 0)
    (x : ℝ) (v : Vel) (j : Fin 4) (H : Form) :
    (t*x)^(n+1) * scan v j F H (t • z) = x^(n+1)*scan v j F H z := by
  simp only [scan,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_left_comm,(h.dx hf i).straight hz ht,mul_left_comm]

lemma scan_smul (v : Vel) (j : Fin 4) (F : Vel → ℝ) (H : Form) (z : Vel) (x : ℝ) :
    scan v j F (x • H) z = x * scan v j F H z := by
  simp only [scan,heat,cross_scaled,Finset.mul_sum,mul_assoc]

def testPower (n : ℕ) (x : ℝ) := x^(n+1)
lemma testPower_reg (n : ℕ) : ContDiff ℝ 1 (testPower n) := by unfold testPower;fun_prop

lemma testPower_deriv (n : ℕ) (x : ℝ) :
    deriv (testPower n) x = (n+1:ℝ)*x^n := by
  unfold testPower
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one] using!
    ((hasDerivAt_id' x).pow (n+1)).deriv

namespace Lab.Guard
variable {A : Lab S v} (G : A.Guard) (W : C(A.Points,ℝ) →L[ℝ] ℝ)

include G in
lemma base_free (z : A.Points) : place v (A.source z) ≠ 0 := by
  simpa only [off_zero] using G.free G.center z

include G in
lemma window_free (hs : S (flat p) ≠ 0) (ht : A.N ≤ |p.1|) : place v p ≠ 0 := by
  have he := (G.comparable G.center hs ht).1
  rw [off_zero] at he
  have hh := ht.trans' A.hn
  intro h
  have hh' : 0 < |p.1| * exp (1-G.K) := mul_pos (zero_lt_one.trans_le hh) (Real.exp_pos _)
  rw [h] at he
  have := hh'.trans_le he
  simp at this

include G in
lemma clear (ht : A.N < |p.1|) (hz : place v p = 0) : Quiet S p := by
  have he : norm3 (place v p) < |p.1| * exp (1-G.K) := by
    rw [hz]
    simpa using (mul_pos ((zero_lt_one.trans_le A.hn).trans ht) (Real.exp_pos (1-G.K)))
  have hb : Continuous (fun p : Chart => |p.1| * exp (1-G.K)) := by fun_prop
  filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds ht),
    ((norm3_cont.comp (place v).continuous).continuousAt.eventually_lt hb.continuousAt he)]
    with q hq hq'
  by_contra hs
  have hh := (G.comparable G.center hs hq.le).1
  rw [off_zero] at hh
  exact hq'.not_ge hh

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
variable {F : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

namespace Lab.Guard.Sweep
variable {A : Lab S v} {G : A.Guard} (Q : G.Sweep)

def timed (m : ℕ) (t : ℝ) := step (Q.lo m) (Q.hi m) (t^2)

def trial (m n : ℕ) (F : Vel → ℝ) :=
  testing v (Q.timed m) (testPower n) F

lemma timed_reg (m : ℕ) : ContDiff ℝ 1 (Q.timed m) :=
  (step_reg (Q.ordered m)).comp (contDiff_id.pow 2)

lemma timed_jet (m : ℕ) (t : ℝ) : t*deriv (Q.timed m) t =
    2*t^2*deriv (step (Q.lo m) (Q.hi m)) (t^2) := by
  have he := ((step_reg (Q.ordered m)).differentiable one_ne_zero _).hasDerivAt.comp t
    ((hasDerivAt_id' t).pow 2)
  have hh : deriv (Q.timed m) t = _ := he.deriv
  rw [hh]
  norm_num
  ring

lemma timed_zero (m : ℕ) (ht : |p.1| ≤ A.N) :
    ∀ᶠ q in 𝓝 p, Q.timed m q.1 = 0 := by
  have hu : |p.1| < exp (Q.lo m-1) := by
    linarith [Q.later m,G.large,Nat.cast_nonneg (α:=ℝ) m, Real.add_one_le_exp (Q.lo m-1)]
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hu)] with q hq
  change |q.1| < exp (Q.lo m-1) at hq
  exact (early (Q.ordered m) (by simpa using pow_le_pow_left₀ (abs_nonneg _) hq.le 2)).1

lemma trial_zero (m n : ℕ) (F : Vel → ℝ) (ht : |p.1| ≤ A.N) :
    Q.trial m n F =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [Q.timed_zero m ht] with q hq
  simp [trial,testing,hq]

lemma trial_valid (m n : ℕ) (hf : Reg F) : ProductOK S (Q.trial m n F) := by
  intro p
  rcases le_or_gt |p.1| A.N with h|h
  · exact Or.inr (contDiffAt_const.congr_of_eventuallyEq (Q.trial_zero m n F h))
  by_cases hz : place v p = 0
  · exact Or.inl (G.clear h hz)
  exact Or.inr (testing_smooth (Q.timed_reg m) (testPower_reg n)
    ((hf _ hz).of_le (by simp)))

lemma trial_int (m n : ℕ) (hf : Reg F) (j : Fin 4) :
    Integrable (costate S v j (Q.trial m n F)) ∧ (∫ p, costate S v j (Q.trial m n F) p) = 0 := by
  apply cancellation A.reg A.law (Q.trial_valid m n hf)
  intro a b
  apply HasCompactSupport.of_support_subset_isCompact (A.compact_box (exp (Q.hi m)))
  intro p hp
  have he : step (Q.lo m) (Q.hi m) (p.1^2) ≠ 0 :=
    fun h => hp (by simp [trial,testing,timed,h])
  exact A.in_box (fun h => hp (by simp [elt,h]))
    (mem_bracket.mp (step_support (Q.ordered m) he)).2

end Lab.Guard.Sweep
end Gravity.QEI.Border
