import Gpt.GrailQNearMean

/-! All annular estimates use the physical, unweighted spatial L¹
mass. There is no decay or derivative hypothesis on its tails. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


def zone (A R : ℝ) := {t : ℝ | R ≤ |t| ∧ |t| ≤ A*R}
def bill (S : Tensor) (A R : ℝ) := (zone A R).indicator (totalMass S)
def window (S : Tensor) (A R : ℝ) := ∫ t, bill S A R t
def size (S : Tensor) (v : Vel) (p : Chart) :=
  ∑ i, ∑ j, |S (chart p.2 v p.1) i j|
def account (S : Tensor) (v : Vel) (A R : ℝ) :=
  (zone A R ×ˢ (univ : Set Vel)).indicator (size S v)
def ledger (S : Tensor) (v : Vel) (A R : ℝ) (b : Vel) := ∫ t, account S v A R (t,b)

def Small (S : Tensor) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ T : ℝ,
    ∃ R : ℝ, T ≤ R ∧ R^n * window S A R < ε

lemma zone_compact (A R : ℝ) : IsCompact (zone A R) := by
  refine (isCompact_Icc (a := -(A*R)) (b := A*R)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)) ?_
  exact fun _ ht => abs_le.mp ht.2

lemma size_cont (h : C1 S) (v : Vel) : Continuous (size S v) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((reg h i j).continuous.comp (shear_cont v)).abs

lemma ledger_nonneg (S : Tensor) (v : Vel) (A R : ℝ) (b : Vel) : 0 ≤ ledger S v A R b :=
  integral_nonneg fun _ => indicator_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) _

lemma total_nonneg (S : Tensor) (t : ℝ) : 0 ≤ totalMass S t :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma bill_nonneg (S : Tensor) (A R t : ℝ) : 0 ≤ bill S A R t :=
  indicator_nonneg (fun _ _ => total_nonneg _ _) _

lemma window_nonneg (S : Tensor) (A R : ℝ) : 0 ≤ window S A R :=
  integral_nonneg (bill_nonneg _ _ _)

lemma account_time (h : C1 S) (v b : Vel) (A R : ℝ) :
    Integrable (fun t => account S v A R (t,b)) := by
  have he (t : ℝ) : account S v A R (t,b) =
      (zone A R).indicator (fun t => size S v (t,b)) t := by
    by_cases ht : t ∈ zone A R <;> simp [account,ht]
  simp_rw [he]
  apply (integrable_indicator_iff (zone_compact A R).measurableSet).mpr
  exact ((size_cont h v).comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
    (zone_compact A R)

lemma account_int (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) (v : Vel) (A R : ℝ) :
    Integrable (account S v A R) ((volume : Measure ℝ).prod (volume : Measure Vel)) := by
  let B := closedBall (0:Vel) (c*(A*R)+L+norm3 v*(A*R))
  have hk : IsCompact (zone A R ×ˢ B) := (zone_compact A R).prod (isCompact_closedBall _ _)
  have he : account S v A R = (zone A R ×ˢ B).indicator (size S v) := by
    ext z
    by_cases ht : z.1 ∈ zone A R
    · by_cases hb : z.2 ∈ B
      · simp [account,hb,ht]
      have he : S (chart z.2 v z.1) = 0 := by
        by_contra hn
        apply hb
        unfold B
        rw [mem_closedBall,dist_zero_right]
        exact (norm3_sup _).trans (intercept ho hp le_rfl ht.2 hn)
      simp [account,hb,ht,size,he]
    simp [account,ht]
  rw [he,integrable_indicator_iff hk.measurableSet]
  exact (size_cont h v).continuousOn.integrableOn_compact hk

lemma cast_bill (S : Tensor) (v : Vel) (A R t : ℝ) :
    (∫ b, account S v A R (t,b)) = bill S A R t := by
  by_cases ht : t ∈ zone A R
  · have he (b : Vel) : account S v A R (t,b) = spatial S 0 t (b+t • v) := by
      simp [account,ht,size,spatial]
      rfl
    simp_rw [he]
    rw [integral_add_right_eq_self (spatial S 0 t) (t • v),bill,indicator_of_mem ht,totalMass]
  simp [bill,account,ht]

lemma bill_int (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) (A R : ℝ) :
    Integrable (bill S A R) := by
  have hu := (account_int h ho hp 0 A R).integral_prod_left
  simpa only [cast_bill] using hu

lemma ledger_int (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) (v : Vel) (A R : ℝ) :
    Integrable (ledger S v A R) := (account_int h ho hp v A R).integral_prod_right

lemma ledger_total (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) (v : Vel) (A R : ℝ) :
    (∫ b, ledger S v A R b) = window S A R := by
  have hi := account_int h ho hp v A R
  unfold ledger window
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall (cast_bill S v A R))

lemma force_zero (hw : Small S) (hA : 1 < A) {C T P : ℝ} (n : ℕ)
    (hu : ∀ R : ℝ, T ≤ R → P ≤ C * R^n * window S A R) : P ≤ 0 := by
  by_contra! hh
  have he : 0 < |C|+1 := by positivity
  obtain ⟨R,hR,hr⟩ := hw A hA n (P/(|C|+1)) (div_pos hh he) (max T 1)
  obtain ⟨ht,hg⟩ := max_le_iff.mp hR
  have h₀ : 0 ≤ R := by linarith
  have hm := mul_le_mul_of_nonneg_right (show C ≤ |C|+1 from by linarith [le_abs_self C])
    (mul_nonneg (pow_nonneg h₀ n) (window_nonneg S A R))
  linarith only [hu R ht,hm,(lt_div_iff₀ he).mp hr]

end Gravity.QEI.Near

/-! A velocity strictly inside the stable set makes shell encounters
occur at comparable physical times. The control is uniform in the
radius and in the center up to the radial scale. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


def Paid (S : Tensor) (v b : Vel) (A R : ℝ) :=
  ∀ t : ℝ, S (chart b v t) ≠ 0 → t ∈ zone A R

lemma shell_times (hv : v ∈ Stable S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    {K : ℝ} (hk : 1 ≤ K) :
    ∃ B A : ℝ, 1 ≤ B ∧ 1 < A ∧ ∀ (R : ℝ) (a z : Vel), 1 ≤ R → norm3 a ≤ R →
      1 ≤ norm3 z → norm3 z ≤ K → Paid S v (stretch a (B*R) z) A R := by
  obtain ⟨C,hC,hh⟩ := stable_tail hv
  let B := c+L+3
  have hb : 1 ≤ B := by unfold B; linarith
  have hb' : 0 < B := by linarith
  have hk' : 0 < K := by linarith
  refine ⟨B,1+C*(2+B*K),hb,lt_add_of_pos_right _ (by positivity),?_⟩
  intro R a z hr ha hz hz' t he
  have hr' : 0 < R := by linarith
  have hw : norm3 ((B*R) • z) = B*R*norm3 z := by
    rw [norm3_mul,abs_of_pos (by positivity)]
  constructor
  · by_contra! h
    have hu := intercept ho hp ((norm3_small v).mpr hv.1).le h.le he
    have hn := norm3_add (-a) (stretch a (B*R) z)
    rw [stretch,neg_add_cancel_left,norm3_neg,hw] at hn
    have hy := mul_le_mul_of_nonneg_left hz (mul_pos hb' hr').le
    have hb'' : B*R = c*R+L*R+3*R := by unfold B; ring
    linarith only [hu,hn,hy,ha,hb'',mul_le_mul_of_nonneg_left hr hl,hr]
  have hu : norm3 (stretch a (B*R) z) ≤ R + B*R*K := by
    apply (norm3_add a _).trans
    rw [hw]
    exact add_le_add ha (mul_le_mul_of_nonneg_left hz' (by positivity))
  by_contra! h
  apply he
  apply hh.self_of_nhds
  linarith only [h,mul_le_mul_of_nonneg_left hu hC.le,mul_le_mul_of_nonneg_left hr hC.le,hr]

lemma Paid.bound (hw : Paid S v b A R) (h : C1 S) (hA : 1 < A) (hr : 1 ≤ R)
    (n : ℕ) (i j : Fin 4) :
    |mom S n i j v b| ≤ (A*R)^n * ledger S v A R b := by
  have ha := zero_lt_one.trans hA
  have hp := zero_lt_one.trans_le hr
  rw [← Real.norm_eq_abs,mom,ledger,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((account_time h v b A R).const_mul _)
  filter_upwards with t
  rw [Real.norm_eq_abs]
  by_cases hx : S (chart b v t) = 0
  · have hn : 0 ≤ account S v A R (t,b) := indicator_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) _
    simpa [entry,hx] using (mul_nonneg (pow_nonneg (mul_pos ha hp).le n) hn)
  have ht := hw t hx
  rw [account,indicator_of_mem (show (t,b) ∈ zone A R ×ˢ univ from ⟨ht,mem_univ _⟩),
    entry,abs_mul,abs_pow]
  apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht.2 n) _ (abs_nonneg _)
    (pow_nonneg (mul_pos ha hp).le _)
  exact (Finset.single_le_sum (f := fun j => |S (chart b v t) i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |S (chart b v t) i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma speed_coord (hv : a2 v < 1) (i : Fin 4) : |driver v i| ≤ 1 := by
  cases i using Fin.cases with
  | zero => simp
  | succ k => exact coord_le hv.le k

lemma Paid.row (hw : Paid S v b A R) (h : C1 S) (hv : a2 v < 1) (hA : 1 < A)
    (hr : 1 ≤ R) (n : ℕ) (i : Fin 4) :
    |Near.row S n v i b| ≤ 4*((A*R)^n * ledger S v A R b) := by
  have hh (j : Fin 4) : |mom S n i j v b * driver v j| ≤ (A*R)^n * ledger S v A R b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (speed_coord hv j)).trans
      (hw.bound h hA hr _ _ _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j _ => hh j)).trans_eq (by simp))

lemma Paid.scalar (hw : Paid S v b A R) (h : C1 S) (hv : a2 v < 1) (hA : 1 < A)
    (hr : 1 ≤ R) (n : ℕ) :
    |rayMoment S n v b| ≤ 16*((A*R)^n * ledger S v A R b) := by
  have hh (i : Fin 4) : |driver v i * Near.row S n v i b| ≤
      4*((A*R)^n * ledger S v A R b) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (speed_coord hv i)).trans
      (hw.row h hv hA hr _ _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => hh i)).trans_eq (by simp; ring))

lemma Paid.flow (hw : Paid S v b A R) (h : C1 S) (hv : a2 v < 1) (hA : 1 < A)
    (hr : 1 ≤ R) (n : ℕ) (k : Fin 3) :
    |current S n v k b| ≤ 8*((A*R)^n * ledger S v A R b) := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have he := (mul_le_of_le_one_left (abs_nonneg _) (coord_le hv.le k)).trans
    (hw.row h hv hA hr n 0)
  linarith only [hw.row h hv hA hr n k.succ,he]

end Gravity.QEI.Near

/-! Transfer from annular estimates to a common measure in physical
space. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


lemma charged (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) (hr : 0 < r)
    {f : Vel → ℝ} {M : ℝ} (hM : ∀ z, |f z| ≤ M*ledger S v A R (stretch a r z)) :
    r^3*|∫ z, f z| ≤ M*window S A R := by
  have hi : Integrable (fun z => ledger S v A R (stretch a r z)) :=
    ((ledger_int h ho hp v A R).comp_add_left a).comp_smul hr.ne'
  have hu := norm_integral_le_of_norm_le (f := f) (hi.const_mul M)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM z)
  rw [Real.norm_eq_abs,integral_const_mul] at hu
  apply (mul_le_mul_of_nonneg_left hu (pow_nonneg hr.le 3)).trans_eq
  rw [mul_left_comm,stretch_int _ _ hr,ledger_total h ho hp]

lemma mean_bound (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hv : v ∈ Stable S) (a : Vel) (n : ℕ) {M : ℝ} (hm : 1 ≤ M)
    (hb : ∀ t, Flux.slope t ≤ M) (hA : 1 < A) (hr : 1 ≤ R)
    (hx : 1 ≤ r)
    (hw : ∀ z : Vel, 1 ≤ norm3 z → norm3 z ≤ span v → Paid S v (stretch a r z) A R) :
    |mean S n v a r| ≤ (M*16*A^n)*R^n*window S A R := by
  have ha := zero_lt_one.trans hA
  have ht := zero_lt_one.trans_le hr
  have hm' := zero_lt_one.trans_le hm
  have hh (z : Vel) : |sample S n v a r z| ≤
      M*16*A^n*R^n*ledger S v A R (stretch a r z) := by
    rw [sample,abs_mul,abs_of_nonneg (rim_nonneg _ _)]
    by_cases hz : rim v z = 0
    · rw [hz,zero_mul]
      exact mul_nonneg (by positivity) (ledger_nonneg ..)
    obtain ⟨hl,hu⟩ := rim_bounds hv.1 hz
    refine (mul_le_mul (show rim v z ≤ M from hb _)
      ((hw z hl hu).scalar h hv.1 hA hr n) (abs_nonneg _) hm'.le).trans_eq ?_
    rw [mul_pow]; ring
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hx)).trans
    (charged h ho hp (zero_lt_one.trans_le hx) hh)

lemma rise (h : C1 S) (hs : Symmetric S) (hc : Conserved S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hw : Small S) (hn : ZeroRay S n) (he : Spent S n) :
    ZeroRay S (n+1) := by
  intro v hv' a
  have hv := hv'.1
  obtain ⟨B,A,hB,hA,hh⟩ := shell_times hv ho hp hl (span_le hv.1)
  obtain ⟨M,hm,hb⟩ := slope_cap
  have hz : |(∫ z, rim v z) * rayMoment S (n+1) v a| ≤ 0 := by
    apply force_zero (T := max 1 (norm3 a)) (C := M*16*A^(n+1)) hw hA (n+1)
    intro R hr
    obtain ⟨hr',ha⟩ := max_le_iff.mp hr
    rw [← mean_value hn he h hs hc hv' a (B*R)]
    exact mean_bound h ho hp hv _ _ hm hb hA hr' (one_le_mul_of_one_le_of_one_le hB hr')
      (fun z => hh R a z hr' ha)
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp hz)).resolve_left (rim_total hv.1).ne'

lemma action_bound (h : C1 S) (hv : v ∈ Stable S) {M : ℝ} (hm : 1 ≤ M)
    (hb : ∀ t, Flux.slope t ≤ M) (hA : 1 < A) (hr : 1 ≤ R) {z : Vel}
    (hz : norm3 z ≤ span 0) (hw : Paid S v b A R) (n : ℕ) :
    |action S n v (shield 0) z b| ≤ 144*M*((A*R)^n * ledger S v A R b) := by
  have hm' := zero_lt_one.trans_le hm
  have hw' : ∀ k, |D (ek k) (shield 0) z| ≤ 6*M := by
    intro k
    have hu : |z k| ≤ 3 := by
      have hh := (le_of_sq_le_sq ((sq_abs _).trans_le ((coord_sq z k).trans_eq
        (norm3_sq _).symm)) (norm3_nonneg _)).trans hz
      norm_num [span,defect,a2] at hh
      exact hh
    rw [shield_d,abs_mul,abs_mul,abs_of_nonneg (rim_nonneg 0 z)]
    have he : |defect 0 * z k + dot 0 z * (0 : Vel) k| ≤ 3 := by
      simpa [defect,a2] using hu
    rw [show |(-2:ℝ)| = 2 by norm_num]
    have hu' := mul_le_mul (show rim 0 z ≤ M from hb _) he (abs_nonneg _) hm'.le
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi (k : Fin 3) : |D (ek k) (shield 0) z * current S n v k b| ≤
      6*M * (8*((A*R)^n * ledger S v A R b)) := by
    rw [abs_mul]
    exact mul_le_mul (hw' k) (hw.flow h hv.1 hA hr n k) (abs_nonneg _) (by positivity)
  exact (Finset.sum_le_sum (fun k _ => hi k)).trans_eq (by simp; ring)

lemma loss_bound (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hv : v ∈ Stable S) {M : ℝ} (hm : 1 ≤ M)
    (hb : ∀ t, Flux.slope t ≤ M) (hA : 1 < A) (hr : 1 ≤ R) (hx : R ≤ r)
    (hw : ∀ z : Vel, 1 ≤ norm3 z → norm3 z ≤ span 0 → Paid S v (stretch 0 r z) A R) :
    r^3*|∫ z, loss S v r z| ≤ (144*M*(A+3))*window S A R := by
  have ha := zero_lt_one.trans hA
  have ht := zero_lt_one.trans_le hr
  have hx' := ht.trans_le hx
  have hm' := zero_lt_one.trans_le hm
  refine charged h ho hp hx' (v := v) (a := 0) ?_
  intro z
  let b := stretch 0 r z
  have hn := ledger_nonneg S v A R b
  by_cases hz : rim 0 z = 0
  · have he (n : ℕ) : action S n v (shield 0) z (stretch 0 r z) = 0 := by
      simp only [action,shield_d,hz,mul_zero,zero_mul,Finset.sum_const_zero]
    rw [loss,he,he,mul_zero,mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (by positivity) hn
  obtain ⟨hl,hu⟩ := rim_bounds rest_lt hz
  have hh := action_bound h hv hm hb hA hr hu (hw _ hl hu)
  have he : |dot v z| ≤ 3 := by
    refine (dot_norm v z).trans ((mul_le_of_le_one_left (norm3_nonneg z)
      ((norm3_small v).mpr hv.1).le).trans ?_)
    norm_num [span,defect,a2] at hu
    exact hu
  have hd : |defect v/r| ≤ 1/r := by
    rw [abs_of_pos (div_pos (defect_pos hv.1) hx')]
    exact div_le_div_of_nonneg_right (sub_le_self _ (a2_pos _)) hx'.le
  unfold loss
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hi := mul_le_mul hd (hh 1) (abs_nonneg _) (by positivity)
  have hj := mul_le_mul he (hh 0) (abs_nonneg _) (by norm_num)
  apply (add_le_add hi hj).trans
  rw [pow_one,pow_zero,one_mul]
  have hf : 1/r * R ≤ 1 := by rw [one_div,inv_mul_le_iff₀ hx',mul_one]; exact hx
  have hg := mul_le_mul_of_nonneg_right hf (show 0 ≤ 144*M*A*ledger S v A R b by positivity)
  dsimp [b] at hg
  linarith only [hg]

end Gravity.QEI.Near

/-! Compactness along the tested velocities is obtained from the
geometry of the empty patch. In particular there are no unproved
integrability hypotheses hidden in the zeroth-moment identity. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


lemma read_compact (hv : v ∈ Stable S) (b : Vel) : HasCompactSupport (line S v b) := by
  obtain ⟨C,_,hh⟩ := stable_tail hv
  let T := C * (1+norm3 b)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
  intro t ht
  by_contra hn
  have he := hh.self_of_nhds b t (not_le.mp (mt abs_le.mp hn)).le
  apply ht
  change reading S (chart b v t) (driver v) = 0
  simp [reading,he]

lemma read_continuous (h : C1 S) (v b : Vel) : Continuous (line S v b) := by
  have hu : Continuous (fun t => flat (shear v (t,b))) :=
    flat_cont.comp ((shear_cont v).comp (continuous_id.prodMk continuous_const))
  unfold Gap.line reading
  exact continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
    ((continuous_const (y := driver v i)).mul ((h i j).continuous.comp hu)).mul
      (continuous_const (y := driver v j))

lemma read_power (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (b : Vel) :
    (∫ t, t^n * line S v b t) = rayMoment S n v b := by
  have he (t : ℝ) : t^n * line S v b t =
      ∑ i, ∑ j, driver v i * entry S n i j v b t * driver v j := by
    change t^n * reading S (chart b v t) (driver v) = _
    simp only [entry,reading,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi (i j : Fin 4) (_ : j ∈ Finset.univ) :
      Integrable (fun t => driver v i * entry S n i j v b t * driver v j) :=
    ((entry_int h hv n i j b).const_mul _).mul_const _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i)),rayMoment]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (hi i),row,Finset.mul_sum]
  simp only [integral_mul_const,integral_const_mul,mom,mul_assoc]

lemma base (h : C1 S) (hc : Conserved S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hw : Small S) : ZeroRay S 0 := by
  intro v hv' a
  have hv := hv'.1
  have ha : nonnegative S v := interior_subset hv'.2
  obtain ⟨B,A,hB,hA,hh⟩ := shell_times hv ho hp hl (span_le rest_lt)
  obtain ⟨M,hm,hb⟩ := slope_cap
  have hn (b : Vel) : 0 ≤ rayMoment S 0 v b := by
    rw [← read_power h hv 0 b]
    simpa [amount] using ha b
  let f (z : Vel) := shield 0 z * rayMoment S 0 v (a+z)
  have hc' : Continuous f :=
    (shield_smooth 0).continuous.mul ((rayMoment_smooth h hv 0).continuous.comp
      (continuous_const.add continuous_id))
  have hi := hc'.integrable_of_hasCompactSupport (μ := volume)
    (show HasCompactSupport f from (shield_compact rest_lt).mul_right)
  have hf : 0 ≤ f := fun z => mul_nonneg (shield_nonneg _ _) (hn _)
  have hz : (∫ z, f z) = 0 := by
    apply le_antisymm _ (integral_nonneg hf)
    apply force_zero (T := max 1 (norm3 a + span 0)) (C := 144*M*(A+3)) hw hA 0
    intro R hr
    obtain ⟨hr',ha'⟩ := max_le_iff.mp hr
    have hr₀ := zero_lt_one.trans_le hr'
    have hbr := le_mul_of_one_le_left hr₀.le hB
    refine (localize h hv hn a (ha'.trans hbr)).trans ?_
    rw [← loss_identity h hc hv (hr₀.trans_le hbr),pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (hr₀.trans_le hbr).le _)).trans
      (loss_bound h ho hp hv hm hb hA hr' hbr (fun z =>
        hh R 0 z hr' (by simpa using hr₀.le)))
  have he := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hf hi).mp hz)
    hc' continuous_const
  have hj : f 0 = 0 := congrFun he 0
  simpa only [f,shield_core (z := 0) (by simp) 0,one_mul,add_zero] using hj

theorem all_orders (h : C1 S) (hs : Symmetric S) (hc : Conserved S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hw : Small S) (n : ℕ) :
    ZeroRay S n ∧ Spent S n := by
  induction n with
  | zero => exact ⟨base h hc ho hp hl hw,by intro v _ b; simp⟩
  | succ n ih =>
    have hz := rise h hs hc ho hp hl hw ih.1 ih.2
    exact ⟨hz,ih.1.spent hz h hs⟩

end Gravity.QEI.Near
