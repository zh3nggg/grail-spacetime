import Gpt.GrailQBandBead

/-! A conserved two-coordinate stress before compact time averaging.
Its only nonzero block is made of the three second derivatives of one potential. -/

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

def tau (p : Pt) := (p 0)^2-a2 (spatialPart p)
def strand (m : ℕ) (p : Pt) := polarity (p 0)*jet m (tau p)
def dir (p : Pt) : Pt := fun i =>
  if i=0 then p 1 else if i=1 then -p 0 else 0
def coeff2 (i j : Fin 4) : ℝ :=
  if i=0 ∧ j=0 then -2 else if i=1 ∧ j=1 then 2 else 0

def core (m : ℕ) : Tensor := fun p i j =>
  4 * (dir p i * dir p j) * strand (m+2) p + coeff2 i j * strand (m+1) p

@[fun_prop] lemma tau_smooth : ContDiff ℝ ∞ tau := by
  unfold tau
  exact ((show ContDiff ℝ ∞ (fun p : Pt => p 0) by fun_prop).pow 2).sub
    (a2_smooth.comp space_smooth)

@[fun_prop] lemma strand_smooth (m : ℕ) : ContDiff ℝ ∞ (strand m) :=
  (polarity_reg.comp (show ContDiff ℝ ∞ (fun p : Pt => p 0) by fun_prop)).mul
    ((jet_lamp _).smooth.comp tau_smooth)

@[fun_prop] lemma dir_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun p => dir p i) := by
  by_cases hx : i = 0
  · simp only [dir,hx,ite_true]
    fun_prop
  by_cases hy : i = 1 <;> simp only [dir,hx,hy,ite_true,ite_false,one_ne_zero] <;> fun_prop

theorem core_smooth (m : ℕ) : Cone.Smooth (core m) := fun i j =>
  ((contDiff_const.mul ((dir_smooth i).mul (dir_smooth j))).mul (strand_smooth _)).add
    (contDiff_const.mul (strand_smooth _))

theorem core_symm (m : ℕ) : Symmetric (core m) := by
  intro p i j
  rw [core,core,mul_comm (dir p i),show coeff2 i j = coeff2 j i by simp [coeff2,and_comm]]

theorem core_site (h : core m p ≠ 0) : tau p ∈ Icc (1:ℝ) 2 := by
  by_contra hn
  apply h
  funext i j
  simp [core,strand,(jet_lamp (m+1)).zero hn,(jet_lamp (m+2)).zero hn]

lemma core_range (h : core m p ≠ 0) : norm3 (spatialPart p) ≤ |p 0| ∧
    |p 0| ≤ norm3 (spatialPart p)+2 := by
  obtain ⟨hl,hh⟩ := core_site h
  unfold tau at hl hh
  rw [← norm3_sq] at hl hh
  refine ⟨le_of_sq_le_sq (by rw [sq_abs]; linarith) (abs_nonneg _),?_⟩
  apply le_of_sq_le_sq _ (add_nonneg (norm3_nonneg _) (by norm_num))
  rw [sq_abs]
  linarith [norm3_nonneg (spatialPart p)]

lemma updated0 (p : Pt) (u : ℝ) :
    spatialPart (Function.update p 0 u) = spatialPart p := by
  ext i
  simp [spatialPart]

lemma strand_time (m : ℕ) (p : Pt) :
    HasDerivAt (fun u => strand m (Function.update p 0 u)) (2*p 0*strand (m+1) p) (p 0) := by
  have hh := bead_deriv (jet_lamp m) (A := 1) le_rfl (neg_nonpos.mpr
    (a2_pos (spatialPart p))) (p 0)
  rw [← jet_step] at hh
  unfold bead at hh
  simpa only [strand,tau,updated0,Function.update_self,mul_one,one_mul,
    ← sub_eq_add_neg,show ∀ x y : ℝ, -x+y=y-x by intros;ring] using hh

lemma updated1 (p : Pt) (u : ℝ) :
    a2 (spatialPart (Function.update p 1 u)) = u^2 + ((p 2)^2+(p 3)^2) := by
  simp [a2,spatialPart,Fin.sum_univ_succ]

lemma strand_space (m : ℕ) (p : Pt) :
    HasDerivAt (fun u => strand m (Function.update p 1 u)) (-2*p 1*strand (m+1) p) (p 1) := by
  have he : HasDerivAt (fun u => tau (Function.update p 1 u)) (-2*p 1) (p 1) := by
    have hu := (((hasDerivAt_pow 2 (p 1)).add_const ((p 2)^2+(p 3)^2)).const_sub ((p 0)^2))
    simpa [tau,updated1] using hu
  have hh := (((jet_lamp m).diff _).comp (p 1) he).const_mul (polarity (p 0))
  simp only [Function.update_eq_self,←jet_step] at hh
  have hx : ∀ u, (Function.update p 1 u) 0 = p 0 := by simp
  simp only [strand,hx]
  convert hh using 1
  · rfl
  ring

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

def pulse0 (i : Fin 4) : ℝ := if i=1 then -1 else 0
def pulse1 (i : Fin 4) : ℝ := if i=0 then 1 else 0

def trail (m : ℕ) (p : Pt) (i j : Fin 4) (g : Pt) (r : ℝ) :=
  4*(g i * dir p j + dir p i * g j) * strand (m+2) p +
  4*(dir p i * dir p j) * (r*strand (m+3) p) +
    coeff2 i j * (r*strand (m+2) p)

lemma step_dir (p : Pt) (i : Fin 4) :
    HasDerivAt (fun u => dir (Function.update p 0 u) i) (pulse0 i) (p 0) := by
  by_cases hx : i = 0
  · subst i
    simpa [dir,pulse0] using hasDerivAt_const (p 0) (p 1)
  by_cases hy : i = 1
  · subst i
    simp [dir,pulse0]
    exact (hasDerivAt_id' (p 0)).neg
  simp only [dir,hx,hy,ite_false,pulse0]
  exact hasDerivAt_const _ _

lemma step_dir' (p : Pt) (i : Fin 4) :
    HasDerivAt (fun u => dir (Function.update p 1 u) i) (pulse1 i) (p 1) := by
  by_cases hx : i = 0
  · subst i
    simpa [dir,pulse1] using hasDerivAt_id' (p 1)
  by_cases hy : i = 1
  · subst i
    simpa [dir,pulse1] using hasDerivAt_const (p 1) (-p 0)
  simp only [dir,hx,hy,ite_false,pulse1]
  exact hasDerivAt_const _ _

lemma partial_core (m : ℕ) (p : Pt) (i j k : Fin 4) {g : Pt} {r : ℝ}
    (hd : ∀ i, HasDerivAt (fun u => dir (Function.update p k u) i) (g i) (p k))
    (hf : ∀ n, HasDerivAt (fun u => strand n (Function.update p k u))
      (r*strand (n+1) p) (p k)) :
    partialAt (core m) p k i j = trail m p i j g r := by
  have hh := ((((hd i).mul (hd j)).const_mul 4).mul (hf (m+2))).add
    ((hf (m+1)).const_mul (coeff2 i j))
  refine hh.deriv.trans ?_
  simp only [Function.update_eq_self,Pi.mul_apply,trail]

theorem core_conserved (m : ℕ) : Conserved (core m) := by
  intro p j
  have h₂ : partialAt (core m) p 2 2 j = 0 := by
    simp [partialAt,core,dir,coeff2]
  have h₃ : partialAt (core m) p 3 3 j = 0 := by
    simp [partialAt,core,dir,coeff2]
  have ht := partial_core m p 0 j 0 (step_dir p) (fun n => strand_time n p)
  have hx := partial_core m p 1 j 1 (step_dir' p) (fun n => strand_space n p)
  rw [Fin.sum_univ_three]
  change -partialAt (core m) p 0 0 j +
    (partialAt (core m) p 1 1 j+partialAt (core m) p 2 2 j+partialAt (core m) p 3 3 j) = 0
  rw [ht,hx,h₂,h₃]
  fin_cases j <;> norm_num [trail,dir,pulse0,pulse1,coeff2] <;> ring

lemma core_read (m : ℕ) (p : Pt) (v : Vel) :
    reading (core m) p (driver v) =
      4*(p 1 - p 0*v 0)^2*strand (m+2) p +
        (-2*(1-(v 0)^2))*strand (m+1) p := by
  have hx : driver v 1 = v 0 := rfl
  norm_num [reading,Fin.sum_univ_four,hx,core,dir,coeff2]
  ring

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

def center (b v : Vel) := dot v b / defect v
def base (b v : Vel) := -a2 b - defect v * center b v ^2

lemma center_nonpos (b : Vel) (hv : a2 v < 1) : base b v ≤ 0 :=
  sub_nonpos.mpr ((neg_nonpos.mpr (a2_pos _)).trans
    (mul_nonneg (defect_pos hv).le (sq_nonneg _)))

lemma align (b : Vel) (hv : a2 v < 1) (r : ℝ) :
    tau (chart b v (r+center b v)) = base b v + defect v * r^2 := by
  have he : a2 (b+(r+center b v) • v) =
      a2 b + (r+center b v)^2*a2 v + 2*(r+center b v)*dot v b := by
    let s := r+center b v
    rw [show b+(r+center b v) • v = s • v - (-b) by dsimp [s];abel,
      a2_sub,a2_smul,Flux.dot_smul]
    have h₁ : a2 (-b) = a2 b := by rw [←norm3_sq,norm3_neg,norm3_sq]
    have h₂ : velDot v (-b) = -dot v b := by
      simp only [velDot,dot,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    rw [h₁,h₂]
    dsimp [s]
    ring
  have hz : defect v * center b v = dot v b := mul_div_cancel₀ _ (defect_pos hv).ne'
  change (r+center b v)^2 - a2 (b+(r+center b v) • v) = _
  rw [he,base]
  rw [←hz]
  unfold defect
  ring

lemma polarity_same (hv : a2 v < 1) (b : Vel) (r : ℝ)
    (hu : 1 ≤ tau (chart b v (r+center b v))) :
    polarity (r+center b v) = polarity r := by
  have hp := defect_pos hv
  have ht : 1 ≤ |r+center b v| := by
    change 1 ≤ (r+center b v)^2-a2 (b+(r+center b v) • v) at hu
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith [a2_pos (b+(r+center b v) • v)])
      (abs_nonneg _)
  rw [align b hv,base] at hu
  have ha : defect v ≤ 1 := sub_le_self _ (a2_pos _)
  have hr : 1 ≤ |r| := le_of_sq_le_sq (by
    rw [sq_abs]
    linarith [a2_pos b,mul_le_mul_of_nonneg_right ha (sq_nonneg r),
      mul_nonneg hp.le (sq_nonneg (center b v))]) (abs_nonneg _)
  have hb : (center b v)^2 < r^2 :=
    lt_of_mul_lt_mul_left (by linarith [a2_pos b]) hp.le
  rcases le_abs.mp ht with ht|ht <;> rcases le_abs.mp hr with hr|hr
  · rw [polarity_pos ht,polarity_pos hr]
  · nlinarith
  · nlinarith
  rw [polarity_neg (by linarith : r+center b v ≤ -1),polarity_neg (by linarith : r ≤ -1)]

lemma strand_bead (m : ℕ) (hv : a2 v < 1) (b : Vel) (r : ℝ) :
    strand m (chart b v (r+center b v)) = bead (jet m) (defect v) (base b v) r := by
  rw [strand,bead,←align b hv]
  change polarity (r+center b v)*_ = _
  by_cases hn : jet m (tau (chart b v (r+center b v))) = 0
  · simp [hn]
  rw [polarity_same hv b r ((jet_lamp _).site _ hn).1]

lemma dir_term (v b : Vel) (i : Fin 4) :
    ∃ α, Term (fun r => dir (chart b v (r+center b v)) i) 1 α := by
  by_cases hi : i = 0
  · refine ⟨v 0,?_⟩
    convert Term.aff (v 0) (b 0+center b v*v 0) using 1
    funext r
    rw [hi]
    change b 0 + (r+center b v)*v 0 = _
    ring
  by_cases hj : i = 1
  · refine ⟨-1,?_⟩
    convert Term.aff (-1) (-center b v) using 1
    funext r
    rw [hj]
    change -(r+center b v) = _
    ring
  exact ⟨0,by simp only [dir,hi,hj,ite_false]; exact (Term.const 0).higher (by decide)⟩

lemma time_term (s : ℝ) (n : ℕ) : Term (fun r => (r+s)^n) n 1 := by
  simpa only [one_mul,one_pow] using (Term.aff 1 s).power n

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

lemma bead_int (ha : 0 < A) (e : ℝ) (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun r => f r * bead (jet m) A e r) :=
  (hf.mul (bead_smooth (jet_lamp _) A e).continuous).integrable_of_hasCompactSupport
    (bead_compact (jet_lamp _) ha _).mul_left

theorem core_low (m : ℕ) (hv : a2 v < 1) (b : Vel) (s : ℝ) (i j : Fin 4)
    (hn : n ≤ 2*m+2) :
    (∫ r : ℝ, (r+s)^n * core m (chart b v (r+center b v)) i j) = 0 := by
  let p := fun r => chart b v (r+center b v)
  let f := fun r => 4*((r+s)^n*(dir (p r) i * dir (p r) j))
  let g := fun r => coeff2 i j * (r+s)^n
  obtain ⟨α,hα⟩ := dir_term v b i
  obtain ⟨β,hβ⟩ := dir_term v b j
  have hf : Term f (n+2) (4*(1*(α*β))) := ((time_term s n).mul (hα.mul hβ)).scale 4
  have hg : Term g n (coeff2 i j*1) := (time_term s n).scale _
  have he (r : ℝ) : (r+s)^n * core m (chart b v (r+center b v)) i j =
      f r * bead (jet (m+2)) (defect v) (base b v) r +
      g r * bead (jet (m+1)) (defect v) (base b v) r := by
    simp only [core,strand_bead _ hv,f,g,p]
    ring
  have ha := defect_pos hv
  have ha' : defect v ≤ 1 := sub_le_self _ (a2_pos _)
  have he' := center_nonpos b hv
  simp_rw [he]
  rw [integral_add (bead_int ha _ _ hf.cont) (bead_int ha _ _ hg.cont),
    bead_lower ha ha' he' hf (by omega),bead_lower ha ha' he' hg (by omega),zero_add]

def charge (v : Vel) (m : ℕ) := (-2*(1-(v 0)^2))*tip (defect v) (m+1)

lemma charge_ne (hv : a2 v < 1) (m : ℕ) : charge v m ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num)
    (sub_pos.mpr ((coord_sq _ _).trans_lt hv)).ne') (tip_nonzero (defect_pos hv) _)

theorem core_top (m : ℕ) (hv : a2 v < 1) (b : Vel) (s : ℝ) :
    (∫ r : ℝ, (r+s)^(2*m+3) * reading (core m) (chart b v (r+center b v)) (driver v)) =
      charge v m := by
  let f := fun r => (r+s)^(2*m+3)
  let g := fun r => 4*(b 0)^2 * f r
  let w := fun r => (-2*(1-(v 0)^2))*f r
  have hg : Term g (2*m+3) (4*(b 0)^2*1) := (time_term _ _).scale _
  have hw : Term w (2*(m+1)+1) (-2*(1-(v 0)^2)) := by
    rw [show 2*(m+1)+1 = 2*m+3 by omega]
    simpa only [mul_one] using (time_term s (2*m+3)).scale (-2*(1-(v 0)^2))
  have he (r : ℝ) : (r+s)^(2*m+3) * reading (core m) (chart b v (r+center b v)) (driver v) =
      g r * bead (jet (m+2)) (defect v) (base b v) r +
      w r * bead (jet (m+1)) (defect v) (base b v) r := by
    have hu : ∀ t, chart b v t 1 - chart b v t 0 * v 0 = b 0 :=
      fun t => add_sub_cancel_right _ _
    simp only [core_read,hu,strand_bead _ hv,f,g,w]
    ring
  have ha := defect_pos hv
  have ha' : defect v ≤ 1 := sub_le_self _ (a2_pos _)
  have he' := center_nonpos b hv
  simp_rw [he]
  rw [integral_add (bead_int ha _ _ hg.cont) (bead_int ha _ _ hw.cont),
    bead_lower ha ha' he' hg (by omega),bead_term ha ha' he' hw,zero_add,charge]

end Gravity.QEI.Band
