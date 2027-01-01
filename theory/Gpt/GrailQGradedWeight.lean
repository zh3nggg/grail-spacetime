import Gpt.GrailQBorderTheorem

/-! Real weights and the long logarithmic test.
The harmless extension at small times is only used to invoke
the unweighted compact-window lemmas. Every window in a
logarithmic budget starts at |t| ≥ 1. -/

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)

def Bound (S : Tensor) (σ : ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∃ M : ℝ, 0 < M ∧ ∀ᶠ R in atTop, R^σ * window S A R ≤ M

def Tiny (S : Tensor) (σ : ℝ) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, R^σ * window S A R < ε

def weight (σ t : ℝ) := (t^2+Real.smoothTransition (1-t^2)) ^ (σ/2)
def toll (S : Tensor) (σ : ℝ) : Tensor := fun p i j => weight σ (p 0) * S p i j

def Long (S : Tensor) (σ : ℝ) := Border.Budget (toll S σ)
def Free (S : Tensor) (σ : ℝ) := ∀ C : ℝ, 0 < C → ∀ T : ℝ,
  ∃ l r : ℝ, 0 ≤ l ∧ T ≤ r-l ∧ Border.cost (toll S σ) l r ≤ C*(r-l)

lemma weight_pos (t : ℝ) : 0 < t^2+Real.smoothTransition (1-t^2) := by
  by_cases h : t=0
  · subst t
    norm_num [Real.smoothTransition.one_of_one_le]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (Real.smoothTransition.nonneg _)

@[fun_prop] lemma weight_smooth (σ : ℝ) : ContDiff ℝ ∞ (weight σ) := by
  have hh : ContDiff ℝ ∞ (fun t : ℝ => t^2+Real.smoothTransition (1-t^2)) :=
    (contDiff_id.pow _).add (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.pow _)))
  exact hh.rpow_const_of_ne fun t => (weight_pos t).ne'

lemma weight_eq (σ : ℝ) (ht : 1 ≤ |t|) : weight σ t = |t|^σ := by
  have hz : 1-t^2 ≤ 0 := by nlinarith [sq_abs t]
  rw [weight,Real.smoothTransition.zero_of_nonpos hz,add_zero,←sq_abs,
    ←Real.rpow_natCast_mul (abs_nonneg t)]
  norm_num
  ring_nf

lemma toll_c1 (h : C1 S) (σ : ℝ) : C1 (toll S σ) := by
  intro i j
  have he : ContDiff ℝ 1 (fun p : Pt => p 0) := by fun_prop
  exact (((weight_smooth σ).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))).comp he).mul (h i j)

lemma toll_outer (ho : Outer S c L) (σ : ℝ) : Outer (toll S σ) c L := by
  intro p hp
  exact ho p fun hn => hp (by ext; simp [toll,hn])

lemma toll_mass (S : Tensor) (σ : ℝ) (ht : 1 ≤ |t|) :
    totalMass (toll S σ) t = |t|^σ * totalMass S t := by
  rw [totalMass,totalMass,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold spatial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zero_add]
  change |weight σ t * S (flat (t,z)) i j| = _
  rw [abs_mul,weight_eq σ ht,abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _)]
  rfl

lemma weight_step (σ : ℝ) (hR : 1 ≤ R) (ht : t ∈ zone A R) :
    |t|^σ ≤ A^|σ| * R^σ := by
  have hr := zero_lt_one.trans_le hR
  have hs : 1 ≤ |t|/R := (one_le_div hr).mpr ht.1
  have hu : |t|/R ≤ A := (div_le_iff₀ hr).mpr ht.2
  rw [←div_le_iff₀ (Real.rpow_pos_of_pos hr σ),←Real.div_rpow (abs_nonneg t) hr.le]
  exact (Real.rpow_le_rpow_of_exponent_le hs (le_abs_self _)).trans
    (Real.rpow_le_rpow (zero_le_one.trans hs) hu (abs_nonneg _))

lemma weight_back (σ : ℝ) (hR : 1 ≤ R) (ht : t ∈ zone A R) :
    R^σ ≤ A^|σ| * |t|^σ := by
  have hr := zero_lt_one.trans_le hR
  have hv := hr.trans_le ht.1
  have hh := weight_step (-σ) hR ht
  rw [Real.rpow_neg hv.le,Real.rpow_neg hr.le,abs_neg,←div_eq_mul_inv] at hh
  rw [←one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hv σ) (Real.rpow_pos_of_pos hr σ),
    one_mul] at hh
  exact hh

end Gravity.QEI.Graded

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)

lemma compare (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (σ A : ℝ) (hR : 1 ≤ R) :
    window (toll S σ) A R ≤ A^|σ| * (R^σ * window S A R) ∧
    R^σ * window S A R ≤ A^|σ| * window (toll S σ) A R := by
  have hw := bill_int (toll_c1 h σ) (toll_outer ho σ) hp A R
  have hs := bill_int h ho hp A R
  unfold window
  simp only [←integral_const_mul]
  constructor
  · apply integral_mono hw ((hs.const_mul _).const_mul _)
    intro t
    change bill (toll S σ) A R t ≤ A^|σ| * (R^σ * bill S A R t)
    by_cases hz : t ∈ zone A R
    · rw [bill,bill,indicator_of_mem hz,indicator_of_mem hz,toll_mass _ _ (hR.trans hz.1),
        ←mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_step σ hR hz) (total_nonneg _ _)
    simp [bill,hz]
  apply integral_mono (hs.const_mul _) (hw.const_mul _)
  intro t
  change R^σ * bill S A R t ≤ A^|σ| * bill (toll S σ) A R t
  by_cases hz : t ∈ zone A R
  · rw [bill,bill,indicator_of_mem hz,indicator_of_mem hz,toll_mass _ _ (hR.trans hz.1),
      ←mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_back σ hR hz) (total_nonneg _ _)
  simp [bill,hz]

lemma Bound.long (hw : Bound S σ) (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) :
    Long S σ := by
  apply Border.of_order _ (toll_c1 h σ) (toll_outer ho σ) hp
  intro A hA
  have ha := zero_lt_one.trans hA
  obtain ⟨C,hC,hf⟩ := hw A hA
  refine ⟨A^|σ| * C,by positivity,?_⟩
  filter_upwards [hf,eventually_ge_atTop (1:ℝ)] with R hR hr
  rw [pow_zero,one_mul]
  exact (compare h ho hp σ A hr).1.trans (mul_le_mul_of_nonneg_left hR (by positivity))

lemma Free.long (hw : Free S σ) : Long S σ := ⟨1,one_pos,hw _ one_pos⟩

lemma Long.late (hw : Long S σ) (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hA : 1 < A) : ∃ C : ℝ, 0 < C ∧ ∃ᶠ R in atTop, R^σ * window S A R ≤ C := by
  have ha := zero_lt_one.trans hA
  obtain ⟨C,hC,hf⟩ := Border.Budget.bounded hw (toll_c1 h σ) (toll_outer ho σ) hp A hA
  refine ⟨A^|σ| * C,by positivity,?_⟩
  refine (hf.and_eventually (eventually_ge_atTop (1:ℝ))).mono fun R hr => ?_
  exact (compare h ho hp σ A hr.2).2.trans (mul_le_mul_of_nonneg_left hr.1 (by positivity))

lemma Tiny.free (hw : Tiny S σ) (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) :
    Free S σ := by
  intro C hC T
  let d := |T|+1
  have hd : 0 < d := by unfold d; positivity
  have he := Real.exp_pos d
  obtain ⟨R,hR,hr⟩ := ((hw (Real.exp d) (Real.one_lt_exp_iff.mpr hd)
    (C*d/(Real.exp d)^|σ|) (by positivity)).and_eventually (eventually_ge_atTop (1:ℝ))).exists
  refine ⟨log R, log R+d, Real.log_nonneg hr, by unfold d; linarith [le_abs_self T],?_⟩
  rw [Border.cost,add_sub_cancel_left,Real.exp_log (zero_lt_one.trans_le hr)]
  exact (compare h ho hp σ _ hr).1.trans
    ((lt_div_iff₀' (by positivity : 0 < Real.exp d ^ |σ|)).mp hR).le

lemma Free.tiny (hw : Free S σ) (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) :
    Tiny S σ := by
  intro A hA ε hε
  refine frequently_atTop.mpr ?_
  intro T
  let K := log A / 2
  have hk : 0 < K := half_pos (Real.log_pos hA)
  have ha := zero_lt_one.trans hA
  let D := A^|σ| * (3*2*(2*K+1))
  let C := ε/(2*D)
  have hd : 0 < D := by unfold D; positivity
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨l,r,hl,hr,hu⟩ := hw C hc (2*(2*(2*K+1)+|T|))
  let m := (l+r)/2
  have hm : l ≤ m := by unfold m; linarith [abs_nonneg T]
  have hv : 2*(2*K+1) ≤ r-m := by unfold m; linarith [abs_nonneg T]
  have hc' : Border.cost (toll S σ) m r ≤ 2*C*(r-m) := by
    refine (Border.cost_mono (toll_c1 h σ) (toll_outer ho σ) hp hm le_rfl).trans
      (hu.trans ?_)
    unfold m; exact le_of_eq (by ring)
  obtain ⟨x,hx,_,hb⟩ := Border.cheap (toll_c1 h σ) (toll_outer ho σ) hp hk
    (by positivity : 0 < 2*C) hv hc'
  have hr' : 1 ≤ Real.exp (x-K) := Real.one_le_exp_iff.mpr (hl.trans (hm.trans hx))
  refine ⟨Real.exp (x-K), ?_,?_⟩
  · have hm' : T ≤ m := by unfold m; linarith [le_abs_self T]
    linarith [Real.add_one_le_exp (x-K)]
  rw [Border.cost,show x+K-(x-K) = log A by unfold K; ring,Real.exp_log ha] at hb
  refine (compare h ho hp σ A hr').2.trans_lt
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A^|σ|)).trans_lt ?_)
  rw [show A^|σ| * (3*(2*C)*(2*K+1)) = D*C by unfold D; ring]
  unfold C
  field_simp
  linarith

end Gravity.QEI.Graded

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)

lemma Bound.mono (hw : Bound S σ) (hα : α ≤ σ) : Bound S α := by
  intro A hA
  obtain ⟨C,hC,hf⟩ := hw A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,eventually_ge_atTop (1:ℝ)] with R hR hr
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr hα)
    (window_nonneg ..)).trans hR

lemma Tiny.mono (hw : Tiny S σ) (hα : α ≤ σ) : Tiny S α := by
  intro A hA ε hε
  refine ((hw A hA ε hε).and_eventually (eventually_ge_atTop (1:ℝ))).mono fun R hr => ?_
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr.2 hα)
    (window_nonneg ..)).trans_lt hr.1

lemma Long.tiny (hw : Long S σ) (h : C1 S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hα : α < σ) : Tiny S α := by
  intro A hA ε hε
  obtain ⟨C,hC,hf⟩ := hw.late h ho hp hA
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hα)).eventually (eventually_gt_atTop (C/ε))
  refine (hf.and_eventually (ht.and (eventually_gt_atTop (0:ℝ)))).mono fun R hr => ?_
  have hR := ((div_lt_iff₀ hε).mp hr.2.1)
  have he : R^(σ-α) * (R^α * window S A R) = R^σ * window S A R := by
    rw [←mul_assoc,←Real.rpow_add hr.2.2,sub_add_cancel]
  exact lt_of_mul_lt_mul_left ((he.le.trans hr.1).trans_lt hR)
    (Real.rpow_nonneg hr.2.2.le _)

lemma tiny_nat : Tiny S (d:ℝ) ↔ Vanishing S d := by
  simp only [Tiny,Vanishing,frequently_atTop,Real.rpow_natCast]

lemma bound_nat : Bound S (d:ℝ) ↔ Order S d := by
  simp only [Bound,Order,Real.rpow_natCast]

lemma long_zero : Long S 0 ↔ Border.Budget S := by
  have he : toll S 0 = S := by ext; simp [toll,weight]
  rw [Long,he]

theorem free_iff (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) :
    Free S σ ↔ Tiny S σ := ⟨fun hw => hw.tiny h ho hp,fun hw => hw.free h ho hp⟩

open Real (exp)

theorem identity (S : Tensor) (σ : ℝ) {l r : ℝ} (hl : 0 ≤ l) :
    Border.cost (toll S σ) l r =
      ∫ t : ℝ in {t : ℝ | exp l ≤ |t| ∧ |t| ≤ exp r}, |t|^σ * totalMass S t := by
  have he : {t : ℝ | exp l ≤ |t| ∧ |t| ≤ exp r} = Border.bracket l r :=
    Set.ext fun _ => Border.mem_bracket.symm
  rw [he,Border.cost,window,bill,
    integral_indicator (zone_compact _ _).measurableSet]
  exact setIntegral_congr_fun (zone_compact _ _).measurableSet fun t ht =>
    toll_mass S σ ((Real.one_le_exp_iff.mpr hl).trans ht.1)

end Gravity.QEI.Graded
