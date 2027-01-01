import Gpt.GrailQBorderProjection

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Powers of |y|², with at most a single logarithm. -/
def power (m : ℤ) (A B : ℝ) (z : Vel) :=
  (a2 z)^m * (A+B*ell z)

variable {m : ℤ}

lemma qreg : ContDiff ℝ ∞ a2 := by unfold a2; fun_prop

lemma smooth_power (m : ℤ) (A B : ℝ) : Reg (power m A B) := by
  intro z hz
  have ha := (a2_strict hz).ne'
  have he : ContDiffAt ℝ ∞ ell z := qreg.contDiffAt.log ha
  have hb : ContDiffAt ℝ ∞ (fun w => (a2 w)^m) z := by
    cases m with
    | ofNat n => simpa using qreg.contDiffAt (x := z) |>.pow n
    | negSucc n =>
      simpa only [zpow_negSucc] using! (qreg.contDiffAt.pow (n+1)).inv (pow_ne_zero _ ha)
  exact hb.mul (contDiffAt_const.add (contDiffAt_const.mul he))

lemma Reg.path (hf : Reg F) (hz : z ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => F (z+t • ek i)) (pd i F z) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z+t • ek i) (ek i) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (ek i)).const_add z)
  have he := (hf.diff (z := z+(0:ℝ) • ek i) (by simpa using hz)).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [zero_smul,add_zero] using! he

lemma power_jet (m : ℤ) (A B : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => y^m * (A+B*log y))
      (x^(m-1) * (m*A+B+m*B*log x)) x := by
  have he := (hasDerivAt_zpow m x (Or.inl hx)).mul
    (((Real.hasDerivAt_log hx).const_mul B).const_add A)
  refine he.congr_deriv ?_
  rw [show x^m = x^(m-1)*x by rw [← zpow_add_one₀ hx,sub_add_cancel]]
  field_simp
  ring

lemma a2_axis (z : Vel) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => a2 (z+t • ek i)) (2*z i) 0 := by
  have he : velDot z (ek i) = z i := by
    simp [velDot,ek,Pi.single_apply,mul_ite]
  rw [← he]
  exact a2_path z (ek i)

lemma power_chain (m : ℤ) (A B : ℝ) (f : ℝ → ℝ) (h : HasDerivAt f x 0)
    (hf : f 0 ≠ 0) : HasDerivAt
      (fun t => (f t)^m * (A+B*log (f t)))
      (x * ((f 0)^(m-1) * (m*A+B+m*B*log (f 0)))) 0 := by
  have he := (power_jet m A B hf).comp 0 h
  rw [mul_comm x]
  exact he

lemma power_axis (m : ℤ) (A B : ℝ) (hz : z ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => power m A B (z+t • ek i))
      (2*z i * power (m-1) (m*A+B) (m*B) z) 0 := by
  have ha := (a2_strict hz).ne'
  let f := fun t : ℝ => a2 (z+t • ek i)
  have he : f 0 = a2 z := by simp [f]
  have hx := power_chain m A B f (a2_axis z i) (he ▸ ha)
  rw [he] at hx
  exact hx

lemma pd_power (m : ℤ) (A B : ℝ) (hz : z ≠ 0) (i : Fin 3) :
    pd i (power m A B) z =
      2*z i * power (m-1) (m*A+B) (m*B) z :=
  ((smooth_power m A B).path hz i).unique (power_axis m A B hz i)

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

lemma second_power (m : ℤ) (A B : ℝ) (hz : z ≠ 0) (i : Fin 3) :
    pd i (pd i (power m A B)) z =
      2 * power (m-1) (m*A+B) (m*B) z +
      4*(z i)^2 * power (m-1-1) (((m:ℝ)-1)*(m*A+B)+m*B) (((m:ℝ)-1)*(m*B)) z := by
  let G := power (m-1) (m*A+B) (m*B)
  have he : Same (pd i (power m A B)) (fun y => 2*y i * G y) :=
    fun _ hy => pd_power m A B hy i
  have hf : Reg G := smooth_power _ _ _
  have hh : Reg (fun y => 2*y i * G y) := fun y hy =>
    (contDiffAt_const.mul (contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) i y)).mul (hf y hy)
  have hc : HasDerivAt (fun t : ℝ => (z + t • ek i) i) 1 0 := by
    simpa [ek] using ((hasDerivAt_id' (0:ℝ)).const_add (z i))
  rw [(he.dx i) z hz]
  refine ((hh.path hz i).unique ((hc.const_mul 2).mul (hf.path hz i))).trans ?_
  simp only [G,zero_smul,add_zero,pd_power _ _ _ hz,Int.cast_sub,Int.cast_one]
  ring

lemma lap_power (m : ℤ) (A B : ℝ) :
    Same (lap (power m A B))
      (power (m-1) (2*m*(2*m+1)*A + (8*m+2)*B) (2*m*(2*m+1)*B)) := by
  intro z hz
  have ha := (a2_strict hz).ne'
  simp only [lap,second_power _ _ _ hz,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
  rw [show (∑ i, z i ^ 2) = a2 z by rfl]
  norm_num
  unfold power
  rw [show (a2 z)^(m-1) = (a2 z)^(m-1-1)*a2 z from
    (by rw [← zpow_add_one₀ ha,sub_add_cancel])]
  ring

lemma preimage (m : ℤ) (A B : ℝ) (hB : m < 0 → B = 0) :
    ∃ C D : ℝ, (m+1 < 0 → D = 0) ∧ Same (lap (power (m+1) C D)) (power m A B) := by
  let x : ℝ := ((m+1 : ℤ):ℝ)
  let d := 2*x*(2*x+1)
  by_cases hm : m+1 = 0
  · have hb := hB (by omega)
    refine ⟨0,A/2,by omega, (lap_power _ _ _).trans ?_⟩
    rw [add_sub_cancel_right,hb]
    simp only [hm,Int.cast_zero]
    norm_num
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Same.refl _
  have hd : d ≠ 0 := by
    have hh : ((2*(m+1)+1:ℤ):ℝ) ≠ 0 := by exact_mod_cast (show 2*(m+1)+1 ≠ 0 by omega)
    have hx : x ≠ 0 := by unfold x; exact_mod_cast hm
    exact mul_ne_zero (mul_ne_zero (by norm_num) hx) (by unfold x; push_cast at hh ⊢; exact hh)
  refine ⟨(A-(8*x+2)*(B/d))/d,B/d,fun h => by rw [hB (by omega),zero_div],
    (lap_power _ _ _).trans ?_⟩
  rw [add_sub_cancel_right]
  change Same (power m (d*((A-(8*x+2)*(B/d))/d)+(8*x+2)*(B/d)) (d*(B/d))) _
  rw [mul_div_cancel₀ _ hd,sub_add_cancel,mul_div_cancel₀ _ hd]
  exact Same.refl _

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def multi : List (Fin 3) → (Vel → ℝ) → (Vel → ℝ)
  | [], F => F
  | i::I, F => pd i (multi I F)

variable {I : List (Fin 3)}

lemma Same.multi (h : Same F G) (I : List (Fin 3)) :
    Same (Border.multi I F) (Border.multi I G) := by
  induction I with
  | nil => exact h
  | cons i I ih => exact ih.dx i

lemma Reg.multi (h : Reg F) (I : List (Fin 3)) : Reg (Border.multi I F) := by
  induction I with
  | nil => exact h
  | cons i I ih => exact ih.dx i

lemma Reg.move (h : Reg F) (I : List (Fin 3)) :
    Same (lap (Border.multi I F)) (Border.multi I (lap F)) := by
  induction I with
  | nil => exact Same.refl _
  | cons i I ih => exact ((h.multi I).flow i).symm.trans (ih.dx i)

lemma Reg.move₂ (h : Reg F) (I : List (Fin 3)) :
    Same (lap (lap (Border.multi I F))) (Border.multi I (lap (lap F))) :=
  (h.move I).lift.trans (h.lift.move I)

lemma smooth_multi (h : ContDiff ℝ ∞ F) (I : List (Fin 3)) :
    ContDiff ℝ ∞ (multi I F) := by
  induction I with
  | nil => exact h
  | cons i I ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma Reg.dilate (h : Reg F) (hz : z ≠ 0) (ht : t ≠ 0) (i : Fin 3) :
    pd i (fun y => F (t • y)) z = t * pd i F (t • z) := by
  have hc : DifferentiableAt ℝ (fun y : Vel => t • y) z := by fun_prop
  unfold pd D
  rw [show (fun y => F (t • y)) = F ∘ (fun y => t • y) by rfl,
    fderiv_comp _ (h.diff (smul_ne_zero ht hz)) hc]
  have hh : fderiv ℝ (fun y : Vel => t • y) z = t • ContinuousLinearMap.id ℝ Vel :=
    ((hasFDerivAt_id z).const_smul t).fderiv
  simp [hh]

lemma Reg.affine (h : Reg F) (g : Reg G) (hz : z ≠ 0) (A B : ℝ) (i : Fin 3) :
    pd i (fun y => A*(F y + B * G y)) z = A*(pd i F z + B * pd i G z) := by
  unfold pd D
  have he := ((h.diff hz).hasFDerivAt.add ((g.diff hz).hasFDerivAt.const_mul B)).const_mul A
  exact congrArg (fun d : Vel →L[ℝ] ℝ => d (ek i)) he.fderiv

def Scaling (q : ℤ) (F G : Vel → ℝ) (B : ℝ) : Prop :=
  ∀ t : ℝ, t ≠ 0 → Same (fun z => F (t • z))
    (fun z => t^q*(F z+B*log (t^2)*G z))

lemma Scaling.multi {q : ℤ} (h : Scaling q F G B) (hf : Reg F) (hg : Reg G)
    (I : List (Fin 3)) : Scaling (q-I.length) (Border.multi I F) (Border.multi I G) B := by
  induction I with
  | nil => simpa [Border.multi] using h
  | cons i I ih =>
    intro t ht z hz
    have H := ((ih t ht).dx i) z hz
    rw [(hf.multi I).dilate hz ht, (hf.multi I).affine (hg.multi I) hz] at H
    simp only [Border.multi,List.length_cons,Nat.cast_add,Nat.cast_one,← sub_sub]
    apply mul_left_cancel₀ ht
    rw [H,←mul_assoc,mul_comm t,←zpow_add_one₀ ht,sub_add_cancel]

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def poly (n : ℕ) (z : Vel) := a2 z ^ n

lemma scaling (n : ℕ) (A B : ℝ) :
    Scaling (2*(n:ℤ)) (power n A B) (poly n) B := by
  intro t ht z hz
  rw [show 2*(n:ℤ) = ((2*n:ℕ):ℤ) by push_cast; rfl]
  simp only [power,poly,ell,a2_smul,zpow_natCast,
    Real.log_mul (pow_ne_zero 2 ht) (a2_strict hz).ne',pow_mul,mul_pow]
  ring

lemma fixed (n : ℕ) (I : List (Fin 3)) (hi : I.length = 2*n) (hz : z ≠ 0) :
    multi I (poly n) z = multi I (poly n) 0 := by
  have hc : ContDiff ℝ ∞ (poly n) := qreg.pow n
  have hf : Reg (poly n) := fun _ _ => hc.contDiffAt
  have he : Scaling (2*(n:ℤ)) (poly n) (poly n) 0 := by
    have ht : power n 1 0 = poly n := by ext; simp [power,poly]
    simpa only [ht] using scaling n 1 0
  have hm := he.multi hf hf I
  have hh : Continuous (fun t : ℝ => multi I (poly n) (t • z)) :=
    (smooth_multi hc I).continuous.comp (continuous_id'.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => multi I (poly n) (t • z)) (𝓝[>] 0)
      (𝓝 (multi I (poly n) z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa [hi] using (hm t ht.ne' z hz).symm
  simpa using tendsto_nhds_unique ht ((hh.tendsto 0).mono_left nhdsWithin_le_nhds)

lemma extract {m : ℤ} {I : List (Fin 3)} (hi : (I.length:ℤ) = 2*m) (A B : ℝ) :
    ∃ c : ℝ, Hom (fun z => multi I (power m A B) z - c*ell z) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat,by omega⟩
  have hf : Reg (poly n) := fun _ _ => (qreg.pow n).contDiffAt
  have he := (scaling n A B).multi (smooth_power _ _ _) hf I
  refine ⟨B*multi I (poly n) 0,fun z hz t ht => ?_⟩
  simp only [he t ht z hz,hi,sub_self,zpow_zero,one_mul,
    fixed n I (by omega) hz,ell,a2_smul,
    Real.log_mul (pow_ne_zero 2 ht) (a2_strict hz).ne']
  ring

end Gravity.QEI.Border
