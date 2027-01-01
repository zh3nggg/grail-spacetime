import Gpt.GrailQBorderCap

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

def recovered (n : ℕ) (b : Vel) :=
  cap (Q.lo n) (Q.hi n) (a2 (place v (0,b))) * rayMoment S 0 v b / Q.span n

lemma data (n : ℕ) : (∫ p, weighted v 0 (Q.lo n) (Q.hi n) (rate S v) p)/Q.span n =
    -2 * (∫ b, Q.recovered n b) := by
  rw [G.cap_cancel (Q.ordered _),G.total_read (Q.ordered _),mul_div_assoc]
  unfold recovered
  rw [integral_div]

lemma recover :
    Tendsto (fun n => ∫ b, Q.recovered n b) horizon (𝓝 (∫ b, rayMoment S 0 v b)) := by
  have hc := (rayMoment_smooth A.reg A.valid.1 0).continuous
  have hi := bounded_integrable A.out A.hp A.hl A.reg A.law A.valid
    (A.supply.bounded A.reg A.out A.hp)
  apply Tendsto.mono_left _ along_top
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖rayMoment S 0 v z‖) _ _ hi.norm
  · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (a2 (place v (0,z))))] with n hn
    have hu : a2 (place v (0,z)) ≤ exp (Q.lo n-1)^2 := by
      change a2 _ ≤ (n:ℝ) at hn
      nlinarith [Q.later n,G.large,A.hn,Real.add_one_le_exp (Q.lo n-1),
        sq_nonneg (exp (Q.lo n-1)-1),a2_pos (place v (0,z))]
    rw [recovered,(early (Q.ordered n) hu).2]
    exact (mul_div_cancel_left₀ _ (Q.width_pos n).ne').symm
  · refine Eventually.of_forall fun n => ?_
    have he : Continuous (fun z : Vel => cap (Q.lo n) (Q.hi n) (a2 (place v (0,z)))) :=
      (lid_reg (Q.ordered n)).continuous.comp ((place v).continuous.comp
        (continuous_const.prodMk continuous_id'))
    exact ((he.mul hc).div_const _).aestronglyMeasurable
  refine Eventually.of_forall fun n => Eventually.of_forall fun z => ?_
  have hb := cap_bounds (Q.ordered n) (a2 (place v (0,z)))
  rw [recovered,norm_div,norm_mul,Real.norm_eq_abs,abs_of_nonneg hb.1,
    Real.norm_eq_abs (Q.span _),abs_of_pos (Q.width_pos n),
    div_le_iff₀ (Q.width_pos n),mul_comm]
  exact mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _)

theorem at_zero {W : C(A.Points,ℝ) →L[ℝ] ℝ} (hw : Q.Realizes W) :
    (∫ b, rayMoment S 0 v b) = 0 := by
  have he := Q.exchange hw ((G.frame W).a^1 * (G.frame W).scan 0 logkernel)
    G.center (g:=rate S v) (fun _ hs => rate_zero hs _) (rate_cont A.reg v)
    (fun _ hs ht => G.rate_value W hs ht)
  have hh := Q.limit_link hw
  change W _ = 0 at hh
  simp_rw [Q.data,hh] at he
  have hz := tendsto_nhds_unique (Q.recover.const_mul (-2:ℝ)) he
  linarith

end Lab.Guard.Sweep

namespace Lab
variable (A : Lab S v)

include A in
theorem amount_zero (b : Vel) : amount S v b = 0 := by
  obtain ⟨G⟩ := A.guarded
  obtain ⟨Q⟩ := G.sweep
  obtain ⟨W,hw⟩ := Q.lim
  have hz := Q.at_zero hw
  have hi := bounded_integrable A.out A.hp A.hl A.reg A.law A.valid
    (A.supply.bounded A.reg A.out A.hp)
  have hg := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg (Band.positive_zero A.reg A.valid) hi).mp hz)
    (rayMoment_smooth A.reg A.valid.1 0).continuous continuous_const
  have hu : rayMoment S 0 v b = 0 := congrFun hg b
  rw [← read_power A.reg A.valid.1] at hu
  simpa only [amount,pow_zero,one_mul] using hu

end Lab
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

/-- Vanishing of the first three scalar moments on the original open patch,
under bounded mean mass on arbitrary sequences of long log intervals. -/
theorem critical (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hw : Budget S) (hu : v ∈ Patch S) (b : Vel) (hn : n ≤ 2) :
    M S n v b = 0 := by
  apply Both.finite_order h hs hc ho hp hl (patch_open S) (fun _ hx => hx.1) _
    (hw.bounded h ho hp).below hn hu
  intro u hv a
  obtain ⟨_,r,hr,N,he⟩ := hv.1
  let A : Lab S u := ⟨c,L,r,max 1 N,h,hs,hc,ho,hp,hl,hv,le_max_left ..,hr,
    fun z hz t ht => he z hz t ((le_max_right ..).trans ht),hw⟩
  exact A.amount_zero a

/-- A detectable moment below order three forces a divergent lower mean
over *all* long log-time windows, uniformly in the initial time. -/
theorem cost_lower (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hu : v ∈ Patch S) (hn : n ≤ 2) (he : M S n v b ≠ 0) :
    ∀ C : ℝ, 0 < C → ∃ T : ℝ, ∀ l r : ℝ, 0 ≤ l → T ≤ r-l → C*(r-l) < cost S l r := by
  intro C hC
  by_contra! hh
  exact he (critical h hs hc ho hp hl ⟨C,hC,hh⟩ hu b hn)

theorem bounded_zero_iff (n : ℕ) :
    Band.Expanding (fun T => Order T 0) n ↔ n ≤ 2 := by
  constructor
  · intro ht
    obtain ⟨S,h,_⟩ := Both.all_causal 0 (by norm_num : (1:ℝ) < 2)
    obtain ⟨L,hL,hb⟩ := h.strip
    have ho : Outer S 2 L := fun p hp => (hb p hp).2
    by_contra hn
    exact h.visible.self_of_nhds 0 (ht S 2 L ho (by norm_num) hL.le
      (C1.smooth h.smooth) h.symmetric h.conserved h.upper 0
      (Band.open_test h zero_lt_one) 0 _ (by omega))
  intro hn T c L ho hp hl h hs hc hh u hu b k hk
  exact critical h hs hc ho hp hl (of_order hh h ho hp) hu b (hk.trans hn)

theorem budget_iff (n : ℕ) : Band.Expanding Budget n ↔ n ≤ 2 := by
  constructor
  · intro ht
    apply (bounded_zero_iff _).mp
    intro T c L ho hp hl h hs hc hh
    exact ht T c L ho hp hl h hs hc (of_order hh h ho hp)
  intro hn T c L ho hp hl h hs hc hh u hu b k hk
  exact critical h hs hc ho hp hl hh hu b (hk.trans hn)

theorem bounded_iff (d n : ℕ) :
    Band.Expanding (fun T => Order T d) n ↔ n ≤ d+2 := by
  cases d with
  | zero => exact bounded_zero_iff _
  | succ d => exact Band.expanding_bounded_iff d n

end Gravity.QEI.Border
