import Gpt.GrailQBorderBalance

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

abbrev logkernel := power 0 0 1
def lid (l r : ℝ) (z : Vel) := cap l r (a2 z)

lemma lid_reg (hl : l ≤ r) : ContDiff ℝ 1 (lid l r) :=
  (cap_reg hl).comp (qreg.of_le (by simp))

lemma lid_jet (hl : l ≤ r) (z : Vel) (i : Fin 3) :
    pd i (lid l r) z = -(step l r (a2 z)/2)*pd i logkernel z := by
  have he : pd i (lid l r) z = deriv (cap l r) (a2 z)*(2*z i) := by
    have hh := ((cap_reg hl).differentiable one_ne_zero _).hasDerivAt.comp 0 (a2_axis z i)
    have hg := D.path (lid_reg hl) (ek i) z
    simp only [zero_smul,add_zero] at hh
    exact hg.unique hh
  rw [he]
  by_cases hz : z = 0
  · have hh : a2 z ≤ exp (l-1)^2 := by rw [hz]; simp [a2]; positivity
    rw [(early hl hh).1,hz]
    simp
  have hp := a2_strict hz
  rw [logkernel,pd_power _ _ _ hz,←neg_div,←cap_d hl]
  norm_num [power]
  field_simp

lemma scan_lid (hl : l ≤ r) (v : Vel) (H : Form) (z : Vel) :
    scan v 0 (lid l r) H z = -(step l r (a2 z)/2)*scan v 0 logkernel H z := by
  simp only [scan,lid_jet hl,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def capTest (v : Vel) (l r : ℝ) :=
  testing v (fun _ => 1) id (lid l r)

def total (S : Tensor) (v : Vel) (l r : ℝ) (p : Chart) :=
  cap l r (a2 (place v p))*reading S (flat p) (driver v)

def rate (S : Tensor) (v : Vel) (p : Chart) :=
  tau v p * scan v 0 logkernel (S (flat p)) (place v p)

lemma evaluated (hl : l ≤ r) (S : Tensor) (v : Vel) (p : Chart) :
    costate S v 0 (capTest v l r) p =
      -total S v l r p - weighted v 0 l r (rate S v) p / 2 := by
  have he : heat v (S (flat p)) 0 0 = reading S (flat p) (driver v) := rfl
  rw [capTest,evaluate contDiff_const contDiff_id ((lid_reg hl).differentiable one_ne_zero _),
    scan_lid hl,he,total,weighted,off_zero,rate,lid]
  simp
  ring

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

lemma total_cont (h : C1 S) (hl : l ≤ r) (v : Vel) :
    Continuous (total S v l r) :=
  ((lid_reg hl).continuous.comp (place v).continuous).mul (cross_cont h _ _)

lemma cap_outside (hl : l ≤ r) {z : Vel} (hh : cap l r (a2 z) ≠ 0) : norm3 z ≤ exp r := by
  by_contra! h
  have he := pow_le_pow_left₀ (Real.exp_pos _).le h.le 2
  rw [norm3_sq] at he
  exact hh (late hl he).2

lemma rate_cont (h : C1 S) (v : Vel) (p : Chart) (hp : off v 0 p ≠ 0) :
    ContinuousAt (rate S v) p := by
  rw [off_zero] at hp
  have hf : Reg logkernel := smooth_power _ _ _
  have he (i : Fin 3) : ContinuousAt (fun q =>
      heat v (S (flat q)) i.succ 0 * pd i logkernel (place v q)) p :=
    (cross_cont h (basis v i.succ) (basis v 0)).continuousAt.mul
      (((hf.dx i).cont hp).comp (place v).continuous.continuousAt)
  unfold rate scan
  simp only [Fin.sum_univ_three]
  exact (tau v).continuous.continuousAt.mul (((he 0).add (he 1)).add (he 2))

lemma rate_zero (hs : S (flat p) = 0) (v : Vel) : rate S v p = 0 := by
  simp [rate,scan,heat,hs,cross_zero]

namespace Lab.Guard
variable {A : Lab S v} (G : A.Guard) (W : C(A.Points,ℝ) →L[ℝ] ℝ)

include G in
lemma total_compact (hl : l ≤ r) : HasCompactSupport (total S v l r) := by
  apply G.compact_off (M:=exp r) G.center
  intro p hp
  rw [off_zero]
  exact ⟨fun hs => hp (by simp [total,reading,hs]),
    cap_outside hl (fun he => hp (by simp [total,he]))⟩

include G in
lemma cap_cancel (hl : l ≤ r) :
    (∫ p, weighted v 0 l r (rate S v) p) = -2 * (∫ p, total S v l r p) := by
  have hg : ProductOK S (capTest v l r) := fun p => Or.inr
    (testing_smooth contDiff_const contDiff_id (lid_reg hl).contDiffAt)
  have hk (i j : Fin 4) : HasCompactSupport (fun p => capTest v l r p * elt S i j p) := by
    apply G.compact_off (M:=exp r) G.center
    intro p hp
    rw [off_zero]
    exact ⟨fun hs => hp (by simp [elt,hs]),
      cap_outside hl (fun he => hp (by simp [capTest,testing,lid,he]))⟩
  have hh := (cancellation A.reg A.law hg hk v 0).2
  have ht : Integrable (total S v l r) := (total_cont A.reg hl v).integrable_of_hasCompactSupport (G.total_compact hl)
  have hw := G.weighted_int G.center hl (g:=rate S v)
    (fun _ hs => rate_zero hs _) (rate_cont A.reg v)
  simp_rw [evaluated hl] at hh
  have hi : Integrable (fun p => -total S v l r p) := ht.neg
  rw [integral_sub hi (hw.div_const _),integral_neg,integral_div] at hh
  linarith

include G in
lemma total_read (hl : l ≤ r) :
    (∫ p, total S v l r p) = ∫ b : Vel, cap l r (a2 (place v (0,b))) * rayMoment S 0 v b := by
  apply sampled A.reg A.valid.1 (total_cont A.reg hl v) (G.total_compact hl)
  intro b t
  have he := off_shift A.hv (show lead v 0 ≠ 0 by rw [lead_zero];exact one_ne_zero) (t,b)
  rw [off_zero,speed_zero] at he
  rw [total,he]
  rfl

lemma rate_value (hs : S (flat p) ≠ 0) (ht : A.N ≤ |p.1|) :
    rate S v p = mass S p * A.pull ((G.frame W).a^1 * (G.frame W).scan 0 logkernel)
      (point S p) := by
  let z : A.Points := ⟨_,A.membership ht hs⟩
  have hx := abs_pos.mp ((zero_lt_one.trans_le A.hn).trans_le ht)
  have he : place v p = p.1 • place v (A.source z) := rescaled _ hx
  have hf : Reg logkernel := smooth_power _ _ _
  rw [rate,rel_time ht hs,he,A.pull_mem _ (A.membership ht hs),mul_apply,
    pow_one,G.scan_at W hf]
  change _ = mass S p * (tau v (A.source z) *
    scan v 0 logkernel ((mass S p)⁻¹ • S (flat p)) (place v (A.source z)))
  rw [scan_smul]
  have hb : ∀ i, p.1*pd i logkernel (p.1 • place v (A.source z)) =
      pd i logkernel (place v (A.source z)) := by
    intro i
    simpa [logkernel] using (bias_log i).straight (G.base_free z) hx 1
  have hc : p.1*scan v 0 logkernel (S (flat p)) (p.1 • place v (A.source z)) =
      scan v 0 logkernel (S (flat p)) (place v (A.source z)) := by
    simp only [scan,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm,hb]
  rw [mul_comm p.1, mul_assoc,hc]
  field_simp [(active hs).ne']
  exact mul_comm _ _

end Lab.Guard
end Gravity.QEI.Border
