import Gpt.GrailQFluxChart
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Compact conserved tensors and temporal gaps.
The time-coordinate convention is (-,+,+,+). Only real first
derivatives of tensor entries and real exponential moments are used. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

def flat (z : Chart) : Pt := Fin.cases z.1 z.2
def spatialPart (p : Pt) : Vel := fun i => p i.succ
def split4 (p : Pt) : Chart := (p 0,spatialPart p)
def axis (i : Fin 4) : Chart := split4 (Pi.single i 1)
def elt (S : Tensor) (i j : Fin 4) (z : Chart) := S (flat z) i j

@[simp] lemma flat_time (z : Chart) : flat z 0 = z.1 := rfl
@[simp] lemma flat_space (z : Chart) (i : Fin 3) : flat z i.succ = z.2 i := rfl
@[simp] lemma flat_split4 (p : Pt) : flat (split4 p) = p := by
  ext i
  cases i using Fin.cases <;> rfl
@[simp] lemma split4_flat (z : Chart) : split4 (flat z) = z := rfl

@[fun_prop] lemma flat_reg : ContDiff ℝ 1 flat := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases <;> simp only [flat_time,flat_space] <;> fun_prop
@[fun_prop] lemma flat_cont : Continuous flat := flat_reg.continuous
@[fun_prop] lemma spatialPart_cont : Continuous spatialPart := by unfold spatialPart; fun_prop

lemma step_flat (z : Chart) (t : ℝ) (i : Fin 4) :
    flat (z + t • axis i) = flat z + t • Pi.single i 1 := by
  have he (v w : Chart) : flat (v + t • w) = flat v + t • flat w := by
    ext k
    cases k using Fin.cases <;> rfl
  rw [he,axis,flat_split4]

def dot4 (q p : Pt) := ∑ i, q i * p i
def raise (q : Pt) : Pt := Fin.cases (-q 0) (spatialPart q)
def mark (i : Fin 4) : ℝ := if i=0 then -1 else 1
def tilt (q : Pt) (z : Chart) := exp (dot4 q (flat z))
def coord (i : Fin 4) (z : Chart) := flat z i

@[simp] lemma raise_time (q : Pt) : raise q 0 = -q 0 := rfl
@[simp] lemma raise_space (q : Pt) (i : Fin 3) : raise q i.succ = q i.succ := rfl
lemma raise_val (q : Pt) (i : Fin 4) : raise q i = mark i*q i := by
  cases i using Fin.cases <;> simp [mark]

lemma dot_add (q p Z : Pt) : dot4 q (p+Z) = dot4 q p + dot4 q Z := by
  simp [dot4,mul_add,Finset.sum_add_distrib]
lemma dot_left (q p Z : Pt) : dot4 (q+p) Z = dot4 q Z + dot4 p Z := by
  simp [dot4,add_mul,Finset.sum_add_distrib]
lemma dot_smul (q p : Pt) (a : ℝ) : dot4 q (a • p) = a * dot4 q p := by
  simp [dot4,mul_left_comm,Finset.mul_sum]
lemma dot_scale (q p : Pt) (a : ℝ) : dot4 (a • q) p = a * dot4 q p := by
  simp [dot4,mul_assoc,Finset.mul_sum]
lemma dot_single (q : Pt) (i : Fin 4) : dot4 q (Pi.single i 1) = q i := by
  simp [dot4,Pi.single_apply,mul_ite]
lemma dot_point (p : Pt) (i : Fin 4) : dot4 (Pi.single i 1) p = p i := by
  simp [dot4,Pi.single_apply,ite_mul]

@[fun_prop] lemma dot_c (q : Pt) : Continuous (dot4 q) := by unfold dot4; fun_prop
@[fun_prop] lemma dot_c' (p : Pt) : Continuous (fun q => dot4 q p) := by unfold dot4; fun_prop
@[fun_prop] lemma coord_reg (i : Fin 4) : ContDiff ℝ 1 (coord i) := contDiff_pi.mp flat_reg i
@[fun_prop] lemma tilt_reg (q : Pt) : ContDiff ℝ 1 (tilt q) := by
  unfold tilt dot4
  have hh (i : Fin 4) := contDiff_pi.mp flat_reg i
  fun_prop
@[fun_prop] lemma tilt_c (q : Pt) : Continuous (tilt q) := (tilt_reg q).continuous

def Compact (S : Tensor) : Prop := ∀ i j, HasCompactSupport (elt S i j)

lemma reg (h : C1 S) (i j : Fin 4) : ContDiff ℝ 1 (elt S i j) :=
  (h i j).comp flat_reg

lemma elt_d (h : C1 S) (z : Chart) (k i j : Fin 4) :
    D (axis k) (elt S i j) z = partialAt S (flat z) k i j := by
  have he := D.path (reg h i j) (axis k) z
  simp only [elt,step_flat] at he
  exact (he.unique (D.path (h i j) _ _)).trans (h.actual _ _ _ _)

lemma coord_d (z : Chart) (k i : Fin 4) :
    D (axis k) (coord i) z = if i=k then 1 else 0 := by
  have he := D.path (coord_reg i) (axis k) z
  simp only [coord,step_flat,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply] at he
  exact he.unique (((hasDerivAt_id' (0:ℝ)).mul_const (if i=k then (1:ℝ) else 0)).const_add
    (flat z i) |>.congr_deriv (by simp))

lemma tilt_d (q : Pt) (z : Chart) (k : Fin 4) :
    D (axis k) (tilt q) z = tilt q z * q k := by
  have he := D.path (tilt_reg q) (axis k) z
  simp only [tilt,step_flat,dot_add,dot_smul,dot_single] at he
  have hh := ((((hasDerivAt_id' (0:ℝ)).mul_const (q k)).const_add
    (dot4 q (flat z))).exp)
  refine (he.unique hh).trans ?_
  simp [tilt]

lemma column_zero (h : C1 S) (hc : Conserved S) (z : Chart) (j : Fin 4) :
    ∑ i, mark i * D (axis i) (elt S i j) z = 0 := by
  simp only [mark,elt_d h,Fin.sum_univ_succ,Fin.succ_ne_zero,ite_false,
    ite_true,neg_one_mul,one_mul]
  exact hc _ _

lemma byparts (h : C1 S) (hk : Compact S) (hc : Conserved S)
    {f : Chart → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 4) :
    (∫ z, ∑ i, mark i * D (axis i) f z * elt S i j z) = 0 := by
  let := volume_chart
  let A (i : Fin 4) := fun z => f z * elt S i j z
  have he (z : Chart) :
      ∑ i, mark i * D (axis i) f z * elt S i j z =
      ∑ i, mark i * D (axis i) (A i) z := by
    conv_rhs =>
      arg 2
      ext i
      rw [show A i = (fun z => f z * elt S i j z) from rfl,D.mul hf (reg h i j)]
      rw [mul_add,mul_left_comm (mark i) (f z),← mul_assoc (mark i) (D (axis i) f z)]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,column_zero h hc,mul_zero,zero_add]
  have hi (i : Fin 4) (_ : i ∈ Finset.univ) :
      Integrable (fun z => mark i * D (axis i) (A i) z) :=
    (D.integrable volume (hf.mul (reg h i j)) (hk i j).mul_left (axis i)).const_mul _
  have hz (i : Fin 4) : (∫ z, D (axis i) (A i) z) = 0 :=
    D.zero volume (hf.mul (reg h i j)) (hk i j).mul_left (axis i)
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  simp [integral_const_mul,hz]

abbrev Mat := Fin 4 → Fin 4 → ℝ
def pair (A : Mat) (U V : Pt) := ∑ i, ∑ j, U i * A i j * V j
def moment (S : Tensor) (q : Pt) (i j : Fin 4) :=
  ∫ z, tilt q z * elt S i j z

lemma ordinary (h : C1 S) (hk : Compact S) (hc : Conserved S) (k j : Fin 4) :
    (∫ z, elt S k j z) = 0 := by
  have he := byparts h hk hc (coord_reg k) j
  simp only [coord_d,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,integral_const_mul] at he
  rcases mul_eq_zero.mp he with hn|hn
  · unfold mark at hn; split at hn <;> norm_num at hn
  exact hn

lemma elt_int (h : C1 S) (hk : Compact S) (q : Pt) (i j : Fin 4) :
    Integrable (fun z => tilt q z * elt S i j z) :=
  ((tilt_c q).mul (reg h i j).continuous).integrable_of_hasCompactSupport (hk i j).mul_left

lemma moment_conserved (h : C1 S) (hk : Compact S) (hc : Conserved S)
    (q V : Pt) : pair (moment S q) (raise q) V = 0 := by
  have he (j : Fin 4) : ∑ i, raise q i * moment S q i j = 0 := by
    have hh := byparts h hk hc (tilt_reg q) j
    have ha (z : Chart) (i : Fin 4) :
        mark i * D (axis i) (tilt q) z * elt S i j z =
        raise q i * (tilt q z * elt S i j z) := by
      rw [tilt_d,raise_val]; ring
    simp_rw [ha] at hh
    rw [integral_finsetSum _ (fun i _ => (elt_int h hk q i j).const_mul _)] at hh
    simpa only [integral_const_mul,moment] using hh
  unfold pair
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,he,zero_mul,Finset.sum_const_zero]

lemma moment_symm (hs : Symmetric S) (q : Pt) (i j : Fin 4) :
    moment S q i j = moment S q j i := by
  simp only [moment,elt,hs _ i j]

lemma moment_zero (h : C1 S) (hk : Compact S) (hc : Conserved S) :
    moment S 0 = 0 := by
  ext i j
  simp [moment,tilt,dot4,ordinary h hk hc]

end Gravity.QEI.Gap

/-! Transforming the line ensemble. Real exponential weights are
constant on each line with a velocity annihilated by their exponent. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

def shear (v : Vel) (p : Chart) : Chart := (p.1,p.2+p.1 • v)
def line (S : Tensor) (v b : Vel) (t : ℝ) :=
  reading S (flat (shear v (t,b))) (driver v)
def read (S : Tensor) (q : Pt) (v : Vel) (p : Chart) :=
  tilt q p * reading S (flat p) (driver v)

@[fun_prop] lemma shear_cont (v : Vel) : Continuous (shear v) := by unfold shear; fun_prop

lemma shear_support {f : Chart → ℝ} (hf : HasCompactSupport f) (v : Vel) :
    HasCompactSupport (f ∘ shear v) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.image (shear_cont (-v)))
  intro z hz
  exact ⟨_,subset_tsupport _ hz,by simp [shear]⟩

lemma read_as (S : Tensor) (q : Pt) (v : Vel) (z : Chart) :
    read S q v z =
      ∑ i, ∑ j, driver v i * (tilt q z * elt S i j z) * driver v j := by
  simp only [read,reading,elt,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma read_int (h : C1 S) (hk : Compact S) (q : Pt) (v : Vel) :
    Integrable (read S q v) ∧ (∫ z, read S q v z) = pair (moment S q) (driver v) (driver v) := by
  have hi (i j : Fin 4) (_ : j ∈ Finset.univ) :
      Integrable (fun z => driver v i * (tilt q z * elt S i j z) * driver v j) :=
    ((elt_int h hk q i j).const_mul _).mul_const _
  have hh (i : Fin 4) (_ : i ∈ Finset.univ) := integrable_finsetSum _ (hi i)
  have he := funext (read_as S q v)
  rw [he]
  refine ⟨integrable_finsetSum _ hh,?_⟩
  rw [integral_finsetSum _ hh]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (hi i)]
  simp only [integral_mul_const,integral_const_mul,moment]

lemma shifted_int (h : C1 S) (hk : Compact S) (q : Pt) (v : Vel) :
    Integrable (fun z => read S q v (shear v z)) := by
  simp_rw [read_as]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hi : Integrable (fun z => tilt q (shear v z) * elt S i j (shear v z)) :=
    (((tilt_c q).comp (shear_cont v)).mul
      ((reg h i j).continuous.comp (shear_cont v))).integrable_of_hasCompactSupport
        (shear_support (hk i j) v).mul_left
  exact (hi.const_mul _).mul_const _

lemma shift_flat (v b : Vel) (t : ℝ) :
    flat (shear v (t,b)) = flat (0,b) + t • driver v := by
  ext i
  cases i using Fin.cases <;> simp [shear]

lemma shift_weight (hv : dot4 q (driver v) = 0) (b : Vel) (t : ℝ) :
    tilt q (shear v (t,b)) = tilt q (0,b) := by
  simp [tilt,shift_flat,dot_add,dot_smul,hv]

def amount (S : Tensor) (v : Vel) (b : Vel) := ∫ t : ℝ, line S v b t
def nonnegative (S : Tensor) (v : Vel) := ∀ b : Vel, 0 ≤ amount S v b

lemma exchange (h : C1 S) (hk : Compact S) (hv : dot4 q (driver v) = 0) :
    Integrable (fun b : Vel => tilt q (0,b) * amount S v b) ∧
    (∫ b : Vel, tilt q (0,b) * amount S v b) = pair (moment S q) (driver v) (driver v) := by
  let μ : Measure Chart := (volume : Measure ℝ).prod (volume : Measure Vel)
  have hi : Integrable (fun z => read S q v (shear v z)) μ := shifted_int h hk q v
  obtain ⟨hj,hj'⟩ := read_int h hk q v
  have he (b : Vel) :
      (∫ t, read S q v (shear v (t,b))) = tilt q (0,b) * amount S v b := by
    simp_rw [read,shift_weight hv]
    exact integral_const_mul _ _
  simp_rw [← he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hi,integral_prod _ hi,← hj']
  refine Eq.trans ?_ (integral_prod _ (show Integrable (read S q v) μ from hj)).symm
  exact integral_congr_ae (Eventually.of_forall fun t =>
    integral_add_right_eq_self (fun b => read S q v (t,b)) (t • v))

lemma along_zero (h : C1 S) (hk : Compact S) (hc : Conserved S)
    (hv : nonnegative S v) : amount S v =ᵐ[volume] 0 := by
  have he := exchange h hk (show dot4 0 (driver v) = 0 by simp [dot4])
  simp only [tilt,dot4,Pi.zero_apply,zero_mul,Finset.sum_const_zero,Real.exp_zero,one_mul,
    moment_zero h hk hc,pair,mul_zero] at he
  exact (integral_eq_zero_iff_of_nonneg hv he.1).mp he.2

lemma along_moment (h : C1 S) (hk : Compact S) (hc : Conserved S)
    (hv : nonnegative S v) (he : dot4 q (driver v) = 0) :
    pair (moment S q) (driver v) (driver v) = 0 := by
  rw [← (exchange h hk he).2]
  apply integral_eq_zero_of_ae
  filter_upwards [along_zero h hk hc hv] with b hb
  simp [hb]

end Gravity.QEI.Gap

/-! Quadratic polarization near a timelike vector. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

variable {A : Mat}

lemma left_sum (A : Mat) (U V Z : Pt) :
    pair A (U+V) Z = pair A U Z + pair A V Z := by
  simp [pair,add_mul,Finset.sum_add_distrib]

lemma right_sum (A : Mat) (U V Z : Pt) :
    pair A U (V+Z) = pair A U V + pair A U Z := by
  simp [pair,mul_add,Finset.sum_add_distrib]

lemma left_scale (A : Mat) (U V : Pt) (a : ℝ) :
    pair A (a • U) V = a * pair A U V := by
  simp [pair,mul_assoc,Finset.mul_sum]

lemma right_scale (A : Mat) (U V : Pt) (a : ℝ) :
    pair A U (a • V) = a * pair A U V := by
  simp [pair,mul_left_comm,Finset.mul_sum]

lemma pair_flip (hs : ∀ i j, A i j = A j i) (U V : Pt) : pair A U V = pair A V U := by
  unfold pair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hs i j]; ring

lemma pair_axis (A : Mat) (i j : Fin 4) :
    pair A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [pair,Pi.single_apply,ite_mul,mul_ite]

lemma split_component (hs : ∀ i j, A i j = A j i)
    (he : ∀ U, pair A U U = 0) (i j : Fin 4) : A i j = 0 := by
  have hh := he (Pi.single i 1 + Pi.single j 1)
  rw [left_sum,right_sum,right_sum,he,he,pair_axis,pair_axis,hs j i] at hh
  linarith

lemma two_sided (h₁ : pair A (U+a • Z) (U+a • Z) = 0)
    (h₂ : pair A (U+(-a) • Z) (U+(-a) • Z) = 0)
    (h₀ : pair A U U = 0) (ha : a ≠ 0) : pair A Z Z = 0 := by
  simp only [left_sum,right_sum,left_scale,right_scale,h₀] at h₁ h₂
  apply (mul_eq_zero.mp (show a^2 * pair A Z Z = 0 by linarith)).resolve_left
  exact pow_ne_zero _ ha

def vel (U : Pt) : Vel := fun i => U i.succ / U 0

lemma normalized (h : U 0 ≠ 0) : U 0 • driver (vel U) = U := by
  ext i
  cases i using Fin.cases <;> simp [vel,mul_div_cancel₀ _ h]

@[simp] lemma vel_driver (v : Vel) : vel (driver v) = v := by ext i; simp [vel]

lemma vel_cont (h : U 0 ≠ 0) : ContinuousAt vel U := by
  refine continuousAt_pi.mpr fun i => ?_
  exact (continuous_apply i.succ).continuousAt.div (continuous_apply 0).continuousAt h

lemma cone_pair (h : U 0 ≠ 0) (he : dot4 q U = 0)
    (hu : ∀ v ∈ ball n r, dot4 q (driver v) = 0 → pair A (driver v) (driver v) = 0)
    (hv : vel U ∈ ball n r) : pair A U U = 0 := by
  have hh : dot4 q (driver (vel U)) = 0 := by
    apply (mul_eq_zero.mp (show U 0 * dot4 q (driver (vel U)) = 0 by
      rw [← dot_smul,normalized h,he])).resolve_left h
  have hz : pair A (U 0 • driver (vel U)) (U 0 • driver (vel U)) = 0 := by
    rw [left_scale,right_scale,hu _ hv hh,mul_zero,mul_zero]
  rwa [normalized h] at hz

lemma polar (hv : v ∈ ball n r) (ho : dot4 q (driver v) = 0)
    (hu : ∀ w ∈ ball n r, dot4 q (driver w) = 0 → pair A (driver w) (driver w) = 0)
    (hz : dot4 q Z = 0) : pair A Z Z = 0 := by
  let f (s : ℝ) := driver v + s • Z
  have h₀ : f 0 = driver v := by simp [f]
  have hc : Continuous f := by unfold f; fun_prop
  have hp : f 0 0 ≠ 0 := by simp [h₀]
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), pair A (f s) (f s) = 0 := by
    have ha : ContinuousAt (fun s => vel (f s)) 0 := (vel_cont hp).comp hc.continuousAt
    have he := ((continuous_apply (0 : Fin 4)).comp hc).continuousAt.eventually_ne hp
    filter_upwards [he,ha.eventually (isOpen_ball.mem_nhds
      (show vel (f 0) ∈ ball n r by simpa [h₀] using hv))] with s hs he'
    exact cone_pair hs (by simp [f,dot_add,dot_smul,hz,ho]) hu he'
  have hn := (continuous_neg.tendsto (0:ℝ)).eventually (show ∀ᶠ s in 𝓝 (-(0:ℝ)),
    pair A (f s) (f s) = 0 by simpa using hh)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (hh.and hn)
  have he : dist (ε/2) 0 < ε := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact two_sided (h he).1 (h he).2 (hu _ hv ho) (half_pos hε).ne'

lemma covector (hs : ∀ i j, A i j = A j i)
    (hi : ∀ V, pair A (raise q) V = 0)
    (hq : 0 < dot4 q (raise q))
    (hk : ∀ Z, dot4 q Z = 0 → pair A Z Z = 0) (i j : Fin 4) : A i j = 0 := by
  apply split_component hs _ i j
  intro X
  let c := -dot4 q X / dot4 q (raise q)
  have he : dot4 q (X + c • raise q) = 0 := by
    rw [dot_add,dot_smul,show c * dot4 q (raise q) = -dot4 q X from
      div_mul_cancel₀ _ hq.ne',add_neg_cancel]
  have hh := hk _ he
  rwa [left_sum,right_sum,left_scale,right_scale,hi,pair_flip hs X (raise q),hi,
    mul_zero,add_zero,add_zero] at hh

end Gravity.QEI.Gap

/-! A cone of spacelike covectors whose annihilators meet the open
set of tested velocities. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

def wedge (v : Vel) (r : ℝ) :=
  {q : Pt | 0 < q (Fin.succ 0) ∧ |dot4 q (driver v)| < r * q (Fin.succ 0)}

def patchAWEC (S : Tensor) (v : Vel) (r : ℝ) : Prop :=
  ∀ u ∈ ball v r, a2 u < 1 ∧ nonnegative S u

lemma wedge_open (v : Vel) (r : ℝ) : IsOpen (wedge v r) :=
  (isOpen_lt (continuous_const (y := (0:ℝ)))
    (show Continuous (fun q : Pt => q (Fin.succ 0)) from continuous_apply _)).inter
    (isOpen_lt (dot_c' (driver v)).abs
      ((continuous_const (y := r)).mul (continuous_apply (Fin.succ 0))))

lemma wedge_plus {p : Pt} (hp : p ∈ wedge v r) (hq : q ∈ wedge v r) :
    p + q ∈ wedge v r := by
  refine ⟨add_pos hp.1 hq.1,?_⟩
  rw [dot_left,Pi.add_apply,mul_add]
  exact (abs_add_le ..).trans_lt (add_lt_add hp.2 hq.2)

lemma wedge_hit (hr : 0 < r) (v : Vel) : (wedge v r).Nonempty := by
  refine ⟨flat (-v 0,Pi.single 0 1),?_⟩
  have hh : dot4 (flat (-v 0,Pi.single 0 1)) (driver v) = 0 := by
    unfold dot4
    rw [Fin.sum_univ_succ]
    simp [Pi.single_apply,ite_mul]
  change 0 < (Pi.single 0 (1:ℝ) : Vel) 0 ∧
    |dot4 (flat (-v 0,Pi.single 0 1)) (driver v)| < r * (Pi.single 0 (1:ℝ) : Vel) 0
  simpa [hh] using hr

lemma wedges (hq : q ∈ wedge v r) :
    ∃ u ∈ ball v r, dot4 q (driver u) = 0 := by
  let i : Fin 3 := 0
  let a := -dot4 q (driver v) / q i.succ
  have hp : 0 < q i.succ := hq.1
  refine ⟨v + Pi.single i a,?_,?_⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Pi.norm_single,Real.norm_eq_abs]
    unfold a
    rw [abs_div,abs_neg,abs_of_pos hp,div_lt_iff₀ hp]
    exact hq.2
  have he : driver (v + Pi.single i a) = driver v + a • (Pi.single i.succ 1 : Pt) := by
    ext k
    cases k using Fin.cases <;> simp [Pi.single_apply,mul_ite]
  rw [he,dot_add,dot_smul,dot_single,show a * q i.succ = -dot4 q (driver v) from
    div_mul_cancel₀ _ hp.ne',add_neg_cancel]

lemma spacelike (hq : q ∈ wedge v r) (hu : a2 u < 1) (he : dot4 q (driver u) = 0) :
    0 < dot4 q (raise q) := by
  let w := spatialPart q
  have hp : 0 < a2 w :=
    (sq_pos_of_pos hq.1).trans_le (coord_sq w 0)
  have hc : (∑ i, w i*u i)^2 ≤ a2 w * a2 u :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w u
  have hh : q 0 + ∑ i, w i*u i = 0 := by
    simpa [dot4,Fin.sum_univ_succ,w,spatialPart] using he
  have hg := hc.trans_lt (mul_lt_of_lt_one_right hp hu)
  rw [show ∑ i, w i*u i = -q 0 by linarith only [hh],neg_sq] at hg
  have hd : dot4 q (raise q) = -(q 0)^2 + a2 w := by
    simp [dot4,Fin.sum_univ_succ,w,spatialPart,a2,pow_two]
  rw [hd]; linarith

theorem wedge_zero (h : C1 S) (hk : Compact S) (hc : Conserved S)
    (hs : Symmetric S) (ha : patchAWEC S v r) (hq : q ∈ wedge v r)
    (i j : Fin 4) : moment S q i j = 0 := by
  obtain ⟨u,hu,he⟩ := wedges hq
  refine covector (moment_symm hs q) (moment_conserved h hk hc q)
    (spacelike hq (ha u hu).1 he) ?_ i j
  exact fun _ => polar hu he (fun w hw => along_moment h hk hc (ha w hw).2)

end Gravity.QEI.Gap

/-! No complexification or global inversion formula is needed.
A real exponential cone separates points on the compact support. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

def Dark (v : Vel) (r : ℝ) (f : Chart → ℝ) :=
  ∀ q ∈ insert (0:Pt) (wedge v r), (∫ z, tilt q z * f z) = 0

def tests (v : Vel) (r : ℝ) : Subalgebra ℝ C(Chart,ℝ) where
  carrier := {g | ∀ f : Chart → ℝ, Continuous f → HasCompactSupport f →
    Dark v r f → Dark v r (fun z => g z * f z)}
  mul_mem' {p q} hp hq := by
    intro f hf hk he
    have hh := hp (fun z => q z * f z) (q.continuous.mul hf) hk.mul_left (hq _ hf hk he)
    simpa only [mul_apply,mul_assoc] using hh
  add_mem' {p q} hp hq := by
    intro f hf hk he u hu
    have hi (g : C(Chart,ℝ)) : Integrable (fun z => tilt u z * (g z * f z)) :=
      ((tilt_c u).mul (g.continuous.mul hf)).integrable_of_hasCompactSupport hk.mul_left.mul_left
    simp only [add_apply,add_mul,mul_add]
    rw [integral_add (hi p) (hi q),hp f hf hk he u hu,hq f hf hk he u hu,zero_add]
  algebraMap_mem' c := by
    intro f hf hk he u hu
    change (∫ z, tilt u z * (c*f z)) = 0
    simp_rw [mul_left_comm (tilt u _) c]
    rw [integral_const_mul,he u hu,mul_zero]

lemma exp_test (hq : q ∈ wedge v r) :
    (⟨tilt q,tilt_c q⟩ : C(Chart,ℝ)) ∈ tests v r := by
  intro f hf hk he u hu
  have hh : u + q ∈ insert (0:Pt) (wedge v r) := by
    apply mem_insert_of_mem
    rcases mem_insert_iff.mp hu with rfl|hu
    · simpa using hq
    exact wedge_plus hu hq
  change (∫ z, tilt u z * (tilt q z * f z)) = 0
  simpa only [tilt,dot_left,Real.exp_add,mul_assoc] using he _ hh

lemma separate (v : Vel) (hr : 0 < r) {x y : Chart} (hne : x ≠ y) :
    ∃ q ∈ wedge v r, tilt q x ≠ tilt q y := by
  by_contra! h
  have hh (q : Pt) (hq : q ∈ wedge v r) : dot4 q (flat x) = dot4 q (flat y) :=
    Real.exp_injective (h q hq)
  obtain ⟨q,hq⟩ := wedge_hit hr v
  apply hne
  suffices hh' : flat x = flat y by simpa using congrArg split4 hh'
  ext i
  have he : Continuous (fun t : ℝ => q + t • (Pi.single i 1 : Pt)) := by fun_prop
  have hu : ∀ᶠ t : ℝ in 𝓝 0, q + t • (Pi.single i 1 : Pt) ∈ wedge v r :=
    he.continuousAt.eventually ((wedge_open v r).mem_nhds (by simpa using hq))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hu
  have hx : dist (δ/2) 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hz := hh _ (hd hx)
  rw [dot_left,dot_left,dot_scale,dot_scale,dot_point,dot_point,hh q hq] at hz
  exact mul_left_cancel₀ (half_pos hδ).ne' (add_left_cancel hz)

lemma separating (v : Vel) (hr : 0 < r) : (tests v r).SeparatesPoints := by
  intro x y h
  obtain ⟨q,hq,hn⟩ := separate v hr h
  exact ⟨_,⟨_,exp_test hq,rfl⟩,hn⟩

lemma Dark.base {f : Chart → ℝ} (h : Dark v r f) : (∫ z, f z) = 0 := by
  simpa [tilt,dot4] using h 0 (mem_insert _ _)

lemma Dark.test {f : Chart → ℝ} (h : Dark v r f) (hf : Continuous f) (hk : HasCompactSupport f)
    {g : C(Chart,ℝ)} (hg : g ∈ tests v r) : (∫ z, g z * f z) = 0 :=
  Dark.base (v := v) (r := r) (hg _ hf hk h)

theorem Dark.zero {f : Chart → ℝ} (h : Dark v r f) (hr : 0 < r)
    (hf : Continuous f) (hk : HasCompactSupport f) (z : Chart) : f z = 0 := by
  let := volume_chart
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) hk
  have hh : Integrable (fun z => f z * f z) :=
    (hf.mul hf).integrable_of_hasCompactSupport hk.mul_left
  let I := ∫ z, f z * f z
  have hp : 0 ≤ (fun z => f z * f z) := fun _ => mul_self_nonneg _
  have hn : 0 ≤ I := integral_nonneg hp
  have hI : I = 0 := by
    apply le_antisymm _ hn
    apply le_of_not_gt
    intro ht
    let B := ∫ z, ‖f z‖
    have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
    let ε := I/(1+B)
    have hε : 0 < ε := div_pos ht (by linarith)
    obtain ⟨g,hg,hg'⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        (separating v hr) ⟨f,hf⟩ hk hε
    have he : ‖∫ z, (g z * f z - f z * f z)‖ ≤ ∫ z, ε * ‖f z‖ := by
      refine norm_integral_le_of_norm_le (hi.norm.const_mul ε) ?_
      filter_upwards with x
      by_cases hx : f x = 0
      · simp [hx]
      rw [← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (hg' _ (subset_tsupport _ hx)).le (norm_nonneg _)
    have hj : Integrable (fun z => g z * f z) :=
      (g.continuous.mul hf).integrable_of_hasCompactSupport hk.mul_left
    rw [integral_sub hj hh,h.test hf hk hg,zero_sub,norm_neg,Real.norm_eq_abs,
      abs_of_nonneg hn,integral_const_mul] at he
    have hq : ε * (1+B) = I := div_mul_cancel₀ _ (by linarith)
    change I ≤ ε * B at he
    linarith
  have ha := (integral_eq_zero_iff_of_nonneg hp hh).mp hI
  have hu := Measure.eq_of_ae_eq ha (hf.mul hf) continuous_const
  exact mul_self_eq_zero.mp (congrFun hu z)

theorem compact_rigidity (h : C1 S) (hk : Compact S) (hc : Conserved S)
    (hs : Symmetric S) (ha : patchAWEC S v r) (hr : 0 < r) : S = 0 := by
  ext p i j
  have hd : Dark v r (elt S i j) := by
    intro q hq
    change moment S q i j = 0
    rcases mem_insert_iff.mp hq with rfl|hq
    · simp [moment_zero h hk hc]
    exact wedge_zero h hk hc hs ha hq i j
  simpa [elt] using hd.zero hr (reg h i j).continuous (hk i j) (split4 p)

#print axioms compact_rigidity

end Gravity.QEI.Gap
