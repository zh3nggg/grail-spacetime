import Gpt.GrailQBorderExchange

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

lemma Hom.bound (hf : Hom F) (hc : ContinuousOff F) : ∃ C : ℝ, 0 < C ∧ ∀ z ≠ 0, |F z| ≤ C := by
  let s := {z : Vel | norm3 z = 1}
  have hk : IsCompact s := by
    refine (isCompact_closedBall (0:Vel) 1).of_isClosed_subset
      (isClosed_eq norm3_cont continuous_const) ?_
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact (norm3_sup _).trans_eq hz
  have hh : ContinuousOn F s := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply hc
    intro he
    change norm3 z = 1 at hz
    simp [he] at hz
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hh
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro z hz
  have hp : 0 < norm3 z := Real.sqrt_pos.mpr (a2_strict hz)
  rw [←hf z hz (norm3 z)⁻¹ (by positivity),←Real.norm_eq_abs]
  exact (hC _ (show norm3 _ = 1 by rw [norm3_mul,abs_inv,abs_of_pos hp,inv_mul_cancel₀ hp.ne'])).trans
    (le_max_left ..)

lemma cross_cont (h : C1 S) (X Y : Pt) :
    Continuous (fun p : Chart => cross (S (flat p)) X Y) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (reg h i j).continuous).mul continuous_const

lemma cross_zero (p q : Pt) : cross 0 p q = 0 := by simp [cross]

lemma cross_scaled (H : Form) (p q : Pt) (x : ℝ) :
    cross (x • H) p q = x * cross H p q := by
  simp only [cross,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma heat_mass (hv : S (flat p) ≠ 0) (v : Vel) (i j : Fin 4) :
    mass S p * heat v (point S p).2 i j = heat v (S (flat p)) i j := by
  rw [point,heat,heat]
  simp only [cross_scaled,mul_inv_cancel_left₀ (active hv).ne']

lemma sampled {H : Chart → ℝ} (h : C1 S) (hv : v ∈ Stable S)
    (hc : Continuous H) (hk : HasCompactSupport H) {k : Vel → ℝ}
    (ht : ∀ b t, H (shear v (t,b)) = k b * line S v b t) :
    (∫ p, H p) = ∫ b, k b * rayMoment S 0 v b := by
  let μ : Measure Chart := (volume : Measure ℝ).prod (volume : Measure Vel)
  have hi : Integrable H μ := hc.integrable_of_hasCompactSupport hk
  have hj : Integrable (fun z => H (shear v z)) μ :=
    (hc.comp (shear_cont v)).integrable_of_hasCompactSupport (shear_support hk v)
  have he (b : Vel) : k b * rayMoment S 0 v b = ∫ t, H (shear v (t,b)) := by
    simp_rw [ht,integral_const_mul]
    rw [←read_power h hv 0 b]
    simp
  simp_rw [he]
  rw [←integral_prod_symm _ hj,integral_prod _ hj]
  refine Eq.trans (integral_prod _ hi) ?_
  exact integral_congr_ae (Eventually.of_forall fun t =>
    (integral_add_right_eq_self (fun b => H (t,b)) (t • v)).symm)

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

def along (S : Tensor) (v u : Vel) (F : Vel → ℝ) (p : Chart) :=
  lead v u^2 * cross (S (flat p)) (driver (speed v u)) (driver (speed v u)) *
    F (off v u p)

def price (v u : Vel) (F : Vel → ℝ) (l r : ℝ) (b : Vel) :=
  step l r (a2 (off v u (0,b))) * lead v u^2 * F (off v u (0,b))

lemma along_cont (h : C1 S) (hc : ContinuousOff F) (v u : Vel) (p : Chart)
    (hp : off v u p ≠ 0) : ContinuousAt (along S v u F) p :=
  (continuous_const.mul (cross_cont h _ _)).continuousAt.mul
    ((hc _ hp).comp (off v u).continuous.continuousAt)

lemma along_zero (hs : S (flat p) = 0) (v u : Vel) (F : Vel → ℝ) :
    along S v u F p = 0 := by simp [along,hs,cross_zero]

lemma along_shift (hv : a2 v < 1) (hl : lead v u ≠ 0)
    (S : Tensor) (F : Vel → ℝ) (l r : ℝ) (b : Vel) (t : ℝ) :
    weighted v u l r (along S v u F) (shear (speed v u) (t,b)) =
      price v u F l r b * line S (speed v u) b t := by
  rw [weighted,along,off_shift hv hl,price]
  change _ * (_ * cross (S _) _ _ * _) = _ * cross (S _) _ _
  ring

lemma price_bound (hl : l ≤ r) {C : ℝ} (hC : 0 < C) (hf : ∀ z ≠ 0, |F z| ≤ C)
    (v u b : Vel) : |price v u F l r b| ≤ lead v u^2*C := by
  unfold price
  by_cases he : off v u (0,b) = 0
  · have hh := early hl (show a2 (off v u (0,b)) ≤ exp (l-1)^2 by
      rw [he];simp [a2]; positivity)
    rw [hh.1,zero_mul,zero_mul,abs_zero]
    positivity
  obtain ⟨ha,hb⟩ := step_bounds hl (a2 (off v u (0,b)))
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (mul_le_of_le_one_left (sq_nonneg _) hb) (hf _ he)
    (abs_nonneg _) (sq_nonneg _)

namespace Lab.Guard
variable {A : Lab S v} (G : A.Guard) (W : C(A.Points,ℝ) →L[ℝ] ℝ)

lemma ray_at (u : Vel) (z : A.Points) :
    (G.frame W).ray u z = obs (heat v z.val.2) u := by
  simp only [Frame.ray,Frame.row,add_apply,sum_apply,smul_apply,smul_eq_mul]
  rfl

lemma along_value (hf : Hom F) (hc : ContinuousOff F) (hu : u ∈ G.allowed)
    (hs : S (flat p) ≠ 0) (ht : A.N ≤ |p.1|) :
    along S v u F p = mass S p * A.pull ((G.frame W).ray u * (G.frame W).atLine F u) (point S p) := by
  let z : A.Points := ⟨_,A.membership ht hs⟩
  have ha := (G.fit hu).1.ne'
  have hx := abs_pos.mp ((zero_lt_one.trans_le A.hn).trans_le ht)
  have he : off v u p = p.1 • (G.frame W).y u z := rescaled _ hx
  rw [A.pull_mem _ (A.membership ht hs),mul_apply,G.ray_at,
    (G.frame W).at_apply hc (show u ∈ (G.frame W).U from hu),along,he,
    hf _ ((G.frame W).away (show u ∈ (G.frame W).U from hu) z) _ hx,observation z.property.2.2.1 v u ha]
  change _ = mass S p * (_ * cross ((mass S p)⁻¹ • S (flat p)) _ _ * _)
  rw [cross_scaled]
  field_simp [(active hs).ne']
  rfl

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
variable {A : Lab S v} {G : A.Guard} (Q : G.Sweep) {W : C(A.Points,ℝ) →L[ℝ] ℝ}

theorem angular (hw : Q.Realizes W) : (G.frame W).Angular := by
  intro u hu F hc hf
  change u ∈ G.allowed at hu
  have hh := Q.exchange hw ((G.frame W).ray u * (G.frame W).atLine F u) hu
    (g:=along S v u F) (fun _ hs => along_zero hs _ _ _) (along_cont A.reg hc _ _)
    (fun _ hs ht => G.along_value W hf hc hu hs ht)
  apply tendsto_nhds_unique hh
  have hs := (G.fit hu).2.1
  have hi := bounded_integrable A.out A.hp A.hl A.reg A.law hs
    (A.supply.bounded A.reg A.out A.hp)
  obtain ⟨C,hC,hb⟩ := hf.bound hc
  apply Q.vanishing (∫ b, (lead v u^2*C)*‖rayMoment S 0 (speed v u) b‖)
  refine Eventually.of_forall fun n => ?_
  have hk : HasCompactSupport (weighted v u (Q.lo n) (Q.hi n) (along S v u F)) := by
    apply G.compact_off (M:=exp (Q.hi n)) hu
    intro p hp
    refine ⟨fun h => hp (by rw [weighted,along_zero h,mul_zero]),?_⟩
    by_contra! h
    have he := pow_le_pow_left₀ (Real.exp_pos _).le h.le 2
    rw [norm3_sq] at he
    exact hp (by rw [weighted,(late (Q.ordered n) he).1,zero_mul])
  rw [sampled A.reg hs.1
    (weighted_cont (Q.ordered n) (along_cont A.reg hc v u)) hk
      (along_shift A.hv (G.fit hu).1.ne' S F _ _),←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (Eventually.of_forall fun b => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (price_bound (Q.ordered n) hC hb v u _) (norm_nonneg _)

end Lab.Guard.Sweep
end Gravity.QEI.Border
