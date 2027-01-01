import Gpt.GrailQBandLamp

/-! Compact weighted flux identities in a timelike frame, and the normalization
which turns the Taylor coefficient into a radial moment. -/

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

/-- A fixed-width neighborhood of the double null cone. -/
structure Width (S : Tensor) (L : ℝ) : Prop where
  positive : 0 ≤ L
  band : ∀ p : Pt, S p ≠ 0 → abs (norm3 (spatialPart p)- |p 0|) ≤ L

lemma Width.outer (hw : Width S L) : Outer S 1 L := by
  intro p hp
  linarith [(abs_le.mp (hw.band p hp)).2]

lemma Width.stable (hw : Width S L) (hv : a2 v < 1) : v ∈ Stable S := by
  have hh := (norm3_small v).mpr hv
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  have ht := sub_pos.mpr hr'
  refine ⟨hv,r-norm3 v,sub_pos.mpr hr,(L+1)/(1-r),?_⟩
  intro u hu t h
  by_contra hn
  have hz := (abs_le.mp (hw.band _ hn)).1
  change -L ≤ norm3 (t • u) - |t| at hz
  rw [norm3_mul] at hz
  have hb := norm3_add (u-v) v
  rw [sub_add_cancel] at hb
  have ha : norm3 u ≤ r := by linarith
  linarith only [hz,mul_le_mul_of_nonneg_left ha (abs_nonneg t),(div_le_iff₀ ht).mp h]

def time (v a : Vel) (p : Chart) := dot4 (driver (-v)) (flat p) + dot v a
def clock (v a b : Vel) (t : ℝ) := defect v*t-dot v (b-a)
def width (a : Vel) (L : ℝ) := L+norm3 a

lemma time_coord (v a : Vel) (p : Chart) : time v a p = p.1-dot v (p.2-a) := by
  simp only [time,dot4,Fin.sum_univ_succ (n := 3),driver_time,driver_space,
    flat_time,flat_space,Pi.neg_apply,one_mul,neg_mul,Finset.sum_neg_distrib,
    dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

lemma time_shear (v a b : Vel) (t : ℝ) : time v a (shear v (t,b)) = clock v a b t := by
  have hh : dot v (b+t • v-a) = dot v (b-a)+t*a2 v := by
    rw [←Near.dot_self v]
    simp only [dot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [time_coord,shear,clock]
  simp only [hh,defect]
  ring

lemma width_nonneg (hw : Width S L) (a : Vel) : 0 ≤ width a L :=
  add_nonneg hw.positive (norm3_nonneg _)

lemma Width.radii (hw : Width S L) (a : Vel) (z : Chart) (hn : S (flat z) ≠ 0) :
    abs (norm3 (z.2-a)- |z.1|) ≤ width a L := by
  have hh := hw.band (flat z) hn
  change abs (norm3 z.2 - |z.1|) ≤ L at hh
  have hx := norm3_add z.2 (-a)
  rw [norm3_neg,←sub_eq_add_neg] at hx
  have hy := norm3_add (z.2-a) a
  rw [sub_add_cancel] at hy
  unfold width
  rw [abs_le] at hh ⊢
  constructor <;> linarith

lemma Width.time_span (hw : Width S L) (hv : a2 v < 1) (a : Vel) (z : Chart)
    (hn : S (flat z) ≠ 0) :
    (1-norm3 v)*|z.1| ≤ |time v a z|+width a L ∧ |time v a z| ≤ 2*|z.1|+width a L := by
  have hh := (abs_le.mp (hw.radii a z hn)).2
  have hu := (norm3_small _).mpr hv
  have hb := dot_norm v (z.2-a)
  have he : |dot v (z.2-a)| ≤ norm3 v*|z.1| + width a L := by
    linarith only [hb,mul_le_mul_of_nonneg_left hh (norm3_nonneg v),
      mul_le_mul_of_nonneg_right hu.le (width_nonneg hw a)]
  rw [time_coord]
  constructor
  · have hf := abs_add_le (z.1-dot v (z.2-a)) (dot v (z.2-a))
    rw [sub_add_cancel] at hf
    linarith
  linarith only [abs_sub z.1 (dot v (z.2-a)),he,mul_le_mul_of_nonneg_right hu.le
    (abs_nonneg z.1)]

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

lemma time_reg (v a : Vel) : ContDiff ℝ 1 (time v a) := by
  unfold time dot4
  exact (ContDiff.sum fun _ _ => contDiff_const.mul (coord_reg _)).add contDiff_const

lemma time_D (v a : Vel) (p : Chart) (i : Fin 4) (hf : ContDiff ℝ 1 F) :
    mark i * D (axis i) (fun z => F (time v a z)) p =
      -(driver v i * deriv F (time v a p)) := by
  have he := D.path (hf.comp (time_reg v a)) (axis i) p
  simp only [Function.comp_apply,time,step_flat,dot_add,Gap.dot_smul,dot_single] at he
  have hh := ((((hasDerivAt_id' (0:ℝ)).mul_const (driver (-v) i)).const_add
    (dot4 (driver (-v)) (flat p))).add_const (dot v a))
  have hd := ((hf.differentiable one_ne_zero _).hasDerivAt.comp 0 hh)
  have he' := he.unique hd
  change D (axis i) (F ∘ time v a) p = _ at he'
  have hu : mark i * driver (-v) i = -driver v i := by
    cases i using Fin.cases <;> simp [driver,mark]
  change mark i * D (axis i) (F ∘ time v a) p = _
  rw [he']
  simp only [zero_mul,add_zero,one_mul]
  rw [mul_left_comm,hu]
  unfold time
  ring

lemma Width.support (hw : Width S L) (hv : a2 v < 1) (a : Vel)
    (hk : HasCompactSupport F) {g : Chart → ℝ}
    (hg : ∀ z, g z ≠ 0 → F (time v a z) ≠ 0 ∧ S (flat z) ≠ 0) : HasCompactSupport g := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport F) from hk).exists_bound_of_continuousOn
    (continuousOn_id (s := tsupport F))
  let C := (B+width a L)/(1-norm3 v)
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -C) (b := C)).prod (isCompact_closedBall (0:Vel) (C+L)))
  intro z hz
  obtain ⟨hf,hs⟩ := hg z hz
  have he : |time v a z| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hB _ (subset_tsupport _ hf)
  have ht : |z.1| ≤ C := by
    apply (le_div_iff₀ (sub_pos.mpr ((norm3_small v).mpr hv))).mpr
    linarith [(hw.time_span hv a z hs).1]
  refine ⟨abs_le.mp ht,?_⟩
  rw [mem_closedBall,dist_zero_right]
  have hu : norm3 z.2 ≤ 1*|z.1|+L := hw.outer _ hs
  exact (norm3_sup _).trans (by linarith)

lemma Width.column (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hv : a2 v < 1) (a : Vel) (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) (j : Fin 4) :
    Integrable (fun z => ∑ i, driver v i * deriv F (time v a z) * elt S i j z) ∧
    (∫ z, ∑ i, driver v i * deriv F (time v a z) * elt S i j z) = 0 := by
  let := volume_chart
  let g := fun z => F (time v a z)
  let A (i : Fin 4) (z : Chart) := g z * elt S i j z
  have hg : ContDiff ℝ 1 g := hf.comp (time_reg v a)
  have hp (i : Fin 4) : HasCompactSupport (A i) := by
    apply hw.support hv a hk
    intro z hz
    exact ⟨fun hn => hz (by simp [A,g,hn]),fun hn => hz (by simp [A,elt,hn])⟩
  have he (z : Chart) : (∑ i, driver v i*deriv F (time v a z) * elt S i j z) =
      -(∑ i, mark i * D (axis i) (A i) z) := by
    conv_rhs =>
      arg 1
      arg 2
      ext i
      rw [show A i = (fun z => g z * elt S i j z) from rfl,D.mul hg (reg h i j)]
      rw [mul_add,mul_left_comm (mark i) (g z),← mul_assoc (mark i) (D (axis i) g z)]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,column_zero h hc,mul_zero,zero_add,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    rw [time_D v a z i hf,neg_mul,neg_neg]
  have hi (i : Fin 4) (_ : i ∈ Finset.univ) :
      Integrable (fun z => mark i * D (axis i) (A i) z) :=
    (D.integrable volume (hg.mul (reg h i j)) (hp i) (axis i)).const_mul _
  have hz (i : Fin 4) : (∫ z, D (axis i) (A i) z) = 0 :=
    D.zero volume (hg.mul (reg h i j)) (hp i) (axis i)
  simp_rw [he]
  refine ⟨(integrable_finsetSum _ hi).neg,?_⟩
  rw [integral_neg,integral_finsetSum _ hi]
  simp [integral_const_mul,hz]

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

def freight (S : Tensor) (v a : Vel) (G : ℝ → ℝ) (b : Vel) :=
  ∫ t : ℝ, G (clock v a b t) * line S v b t

theorem Width.cancellation (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hv : a2 v < 1) (a : Vel) (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    Integrable (freight S v a (deriv F)) ∧ (∫ b, freight S v a (deriv F) b) = 0 := by
  let f := fun z => deriv F (time v a z) * reading S (flat z) (driver v)
  have he (z : Chart) : f z = ∑ j : Fin 4,
      (∑ i, driver v i * deriv F (time v a z) * elt S i j z) * driver v j := by
    unfold f reading
    simp only [Finset.mul_sum,Finset.sum_mul,elt]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi j (_ : j ∈ Finset.univ) := (hw.column h hc hv a hf hk j).1.mul_const (driver v j)
  have hh : Integrable f := by
    rw [show f = _ from funext he]
    exact integrable_finsetSum _ hi
  have hz : (∫ z, f z) = 0 := by
    simp_rw [he]
    rw [integral_finsetSum _ hi]
    apply Finset.sum_eq_zero
    intro j _
    rw [integral_mul_const,(hw.column h hc hv a hf hk j).2,zero_mul]
  have hg : Continuous f := by
    apply ((hf.continuous_deriv le_rfl).comp (time_reg v a).continuous).mul
    unfold reading
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (reg h i j).continuous).mul continuous_const
  have hd : HasCompactSupport f := by
    apply hw.support hv a hk.deriv
    intro z hz
    exact ⟨fun hn => hz (by simp [f,hn]),fun hn => hz (by simp [f,reading,hn])⟩
  let μ : Measure Chart := (volume : Measure ℝ).prod (volume : Measure Vel)
  have hj : Integrable (fun z => f (shear v z)) μ :=
    (hg.comp (shear_cont v)).integrable_of_hasCompactSupport (shear_support hd v)
  have hq : freight S v a (deriv F) = fun b => ∫ t, f (shear v (t,b)) := by
    funext b
    simp only [freight,f,time_shear,line]
  rw [hq]
  refine ⟨hj.integral_prod_right,?_⟩
  rw [←integral_prod_symm _ hj,integral_prod _ hj,←hz]
  refine Eq.trans ?_ (integral_prod _ (show Integrable f μ from hh)).symm
  exact integral_congr_ae (Eventually.of_forall fun t =>
    integral_add_right_eq_self (fun b => f (t,b)) (t • v))

def screen (j k : ℕ) := weigh j (sensor (2*j+k))
def key (j k : ℕ) (R u : ℝ) := u^k * screen j k (u^2/R^2)
def trunk (j k : ℕ) (R u : ℝ) := u^(2*j+k+1) * bulb (u^2/R^2) / R^(2*j)

lemma screen_lamp (j k : ℕ) : Lamp (screen j k) :=
  (sensor_lamp _).weighted _

lemma trunk_cont (j k : ℕ) (R : ℝ) : ContDiff ℝ 1 (trunk j k R) :=
  ((contDiff_id.pow _).mul ((lamp.smooth.of_le (by simp)).comp
    ((contDiff_id.pow 2).div_const _))).div_const _

lemma trunk_compact (j k : ℕ) (hr : 0 < R) : HasCompactSupport (trunk j k R) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2*R)) (b := 2*R))
  intro u hu
  have hh : bulb (u^2/R^2) ≠ 0 := fun h => hu (by simp [trunk,h])
  have he := (div_le_iff₀ (sq_pos_of_pos hr)).mp (lamp.site _ hh).2
  exact abs_le.mp (by nlinarith [sq_abs u,abs_nonneg u,sq_nonneg (|u|-2*R)])

lemma trunk_deriv (j k : ℕ) (R : ℝ) : deriv (trunk j k R) = key j k R := by
  funext u
  have hh := ((hasDerivAt_id' u).pow (2*j+k+1)).mul
    ((lamp.diff _).comp u (((hasDerivAt_id' u).pow 2).div_const (R^2)))
  refine (hh.div_const (R^(2*j))).deriv.trans ?_
  simp only [key,screen,sensor,weigh,tilt,Function.comp_apply,Pi.pow_apply,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.reduceSub,pow_one,div_pow,←pow_mul]
  ring

lemma Width.residue (hw : Width S L) (h : C1 S) (hc : Conserved S)
    (hv : a2 v < 1) (a : Vel) (j k : ℕ) (hr : 0 < R) :
    Integrable (freight S v a (key j k R)) ∧ (∫ b, freight S v a (key j k R) b) = 0 := by
  rw [←trunk_deriv]
  exact hw.cancellation h hc hv a (trunk_cont j k R) (trunk_compact j k hr)

end Gravity.QEI.Band
