import Gpt.GrailQBorderObstruction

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

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

def sigma (v : Vel) := sqrt (1-a2 v)
lemma sigma_pos (hv : a2 v < 1) : 0 < sigma v := Real.sqrt_pos.mpr (by linarith)
lemma sigma_sq (hv : a2 v < 1) : sigma v^2 = 1-a2 v := Real.sq_sqrt (by linarith)

def proj (v : Vel) : Vel →L[ℝ] ℝ :=
  (show Vel →ₗ[ℝ] ℝ from
    { toFun := dot v
      map_add' := by
        intro a b
        simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        simp only [dot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }).toContinuousLinearMap

lemma proj_dot (v z : Vel) : proj v z = dot v z := rfl
lemma proj_self (v : Vel) : proj v v = a2 v := Near.dot_self v
lemma proj_ek (v : Vel) (i : Fin 3) : proj v (ek i) = v i := by
  simp [proj_dot,dot,ek,Pi.single_apply,mul_ite]

def boost (v : Vel) : Vel →L[ℝ] Vel :=
  sigma v • ContinuousLinearMap.id ℝ Vel + (proj v).smulRight ((1+sigma v)⁻¹ • v)

lemma boost_apply (v z : Vel) : boost v z = sigma v • z + (proj v z/(1+sigma v)) • v := by
  simp [boost,div_eq_mul_inv,smul_smul]

lemma boost_v (hv : a2 v < 1) : boost v v = v := by
  have ha := sigma_pos hv
  have hb : sigma v + a2 v/(1+sigma v) = 1 := by
    field_simp
    linarith [sigma_sq hv]
  rw [boost_apply,proj_self,←add_smul,hb,one_smul]

lemma proj_boost (hv : a2 v < 1) (z : Vel) : proj v (boost v z) = proj v z := by
  have ha := sigma_pos hv
  rw [boost_apply,map_add,map_smul,map_smul,proj_self,smul_eq_mul,smul_eq_mul]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x*proj v z) (sigma_sq hv)]

lemma boost_boost (hv : a2 v < 1) (z : Vel) :
    boost v (boost v z) = (1-a2 v) • z + proj v z • v := by
  have ha := sigma_pos hv
  rw [boost_apply,proj_boost hv,boost_apply,smul_add,smul_smul,smul_smul,
    ←pow_two,sigma_sq hv,add_assoc,←add_smul,
    show sigma v*(proj v z/(1+sigma v)) + proj v z/(1+sigma v) = proj v z by
      field_simp; ring]

lemma boost_ne (hv : a2 v < 1) (hz : z ≠ 0) : boost v z ≠ 0 := by
  intro h
  have he := (proj_boost hv z).symm.trans (congrArg (proj v) h)
  rw [map_zero] at he
  have hh := boost_boost hv z
  rw [h,map_zero,he,zero_smul,add_zero] at hh
  exact smul_ne_zero (sub_pos.mpr hv).ne' hz hh.symm

def tau (v : Vel) : Chart →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ Vel - (proj v).comp (ContinuousLinearMap.snd ℝ ℝ Vel)

def place (v : Vel) : Chart →L[ℝ] Vel :=
  (boost v).comp (ContinuousLinearMap.snd ℝ ℝ Vel) -
    (ContinuousLinearMap.fst ℝ ℝ Vel).smulRight v

def off (v u : Vel) : Chart →L[ℝ] Vel := place v - (tau v).smulRight u

lemma tau_def (v : Vel) (p : Chart) : tau v p = p.1-proj v p.2 := rfl
lemma place_def (v : Vel) (p : Chart) :
    place v p = boost v p.2-p.1 • v := rfl
lemma off_def (v u : Vel) (p : Chart) :
    off v u p = place v p - tau v p • u := rfl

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

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

def lead (v u : Vel) := 1+proj v u
def speed (v u : Vel) := (lead v u)⁻¹ • (v+boost v u)

lemma lead_zero (v : Vel) : lead v 0 = 1 := by simp [lead]
lemma speed_zero (v : Vel) : speed v 0 = v := by simp [speed,lead_zero]
lemma lead_cont (v : Vel) : Continuous (lead v) := by unfold lead; fun_prop
lemma speed_cont (v : Vel) : ContinuousAt (speed v) 0 :=
  ((lead_cont v).continuousAt.inv₀ (by rw [lead_zero];exact one_ne_zero)).smul
    (continuousAt_const.add (boost v).continuous.continuousAt)

lemma center (hv : a2 v < 1) (hl : lead v u ≠ 0) :
    off v u (1,speed v u) = 0 := by
  let L := lead v u
  have he : L • (1,speed v u) = ((L,v+boost v u) : Chart) := by
    ext
    · simp
    · rw [Prod.smul_snd,speed,smul_inv_smul₀ hl]
  by_contra hn
  apply smul_ne_zero hl hn
  rw [←map_smul,he,off_def,tau_def,place_def,map_add,map_add,
    boost_v hv,proj_self,proj_boost hv,boost_boost hv]
  change v + ((1-a2 v) • u + proj v u • v) - L • v - (L-(a2 v+proj v u)) • u = 0
  unfold L lead
  module

lemma off_shift (hv : a2 v < 1) (hl : lead v u ≠ 0) (p : Chart) :
    off v u (shear (speed v u) p) = off v u (0,p.2) := by
  rw [show shear (speed v u) p = (0,p.2)+p.1 • (1,speed v u) by
    ext <;> simp [shear], map_add,map_smul,center hv hl,smul_zero,add_zero]

def basis (v : Vel) : Fin 4 → Pt :=
  Fin.cases (driver v) (fun i => flat (v i, boost v (ek i)))

lemma basis₀ (v : Vel) : basis v 0 = driver v := rfl
lemma basisᵢ (v : Vel) (i : Fin 3) : basis v i.succ = flat (v i,boost v (ek i)) := rfl

lemma axes₀ : axis 0 = ((1,0) : Chart) := by
  ext <;> simp [axis,split4,spatialPart]
lemma axesᵢ (i : Fin 3) : axis i.succ = ((0,ek i) : Chart) := by
  ext <;> simp [axis,split4,spatialPart,ek,Pi.single_apply]

lemma tau_axis (v : Vel) (i : Fin 4) : mark i * tau v (axis i) = -basis v 0 i := by
  cases i using Fin.cases
  · simp [mark,tau_def,basis₀,axes₀]
  · simp [mark,tau_def,basis₀,axesᵢ,proj_ek]

lemma place_axis (v : Vel) (i : Fin 4) (j : Fin 3) :
    mark i * place v (axis i) j = basis v j.succ i := by
  cases i using Fin.cases with
  | zero => simp [mark,place_def,basisᵢ,axes₀]
  | succ k =>
    simp [mark,place_def,basisᵢ,axesᵢ,boost_apply,proj_ek]
    by_cases hj : j = k
    · subst j; rfl
    simp [ek,hj,Ne.symm hj]
    ring

lemma basis_sum (v u : Vel) (hl : lead v u ≠ 0) :
    basis v 0 + ∑ i : Fin 3, u i • basis v i.succ =
      lead v u • driver (speed v u) := by
  have he : (∑ i, u i • ek i) = u := by
    ext j
    simp [ek,Finset.sum_apply,Pi.single_apply,mul_ite]
  ext i
  cases i using Fin.cases with
  | zero => simp [basis₀,basisᵢ,lead,proj_dot,dot,Finset.sum_apply,mul_comm]
  | succ i =>
    have hu : (∑ j, u j • boost v (ek j)) = boost v u := by
      conv_rhs => rw [← he,map_sum]
      exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).symm
    simp only [basis₀,basisᵢ,Pi.add_apply,driver_space,Finset.sum_apply,flat_space,
      Pi.smul_apply,smul_eq_mul,speed,←mul_assoc,mul_inv_cancel₀ hl,one_mul]
    simpa [Finset.sum_apply] using congrArg (fun z : Vel => v i + z i) hu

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

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

abbrev Form := Fin 4 → Fin 4 → ℝ
def cross (H : Form) (p q : Pt) := ∑ i, ∑ j, p i * H i j * q j
def heat (v : Vel) (H : Form) (i j : Fin 4) := cross H (basis v i) (basis v j)
def obs (H : Form) (u : Vel) :=
  H 0 0 + ∑ i : Fin 3, u i * (H i.succ 0 + (H i.succ 0 +
      ∑ j : Fin 3, u j * H i.succ j.succ))

def sym (H : Form) : Prop := ∀ i j, H i j = H j i

lemma cross_flip {H : Form} (hs : sym H) (p q : Pt) : cross H p q = cross H q p := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j]
  ring

lemma heat_flip {H : Form} (hs : sym H) (v : Vel) : sym (heat v H) :=
  fun _ _ => cross_flip hs _ _

lemma cross_right (H : Form) (p : Pt) (v u : Vel) (hl : lead v u ≠ 0) :
    lead v u * cross H p (driver (speed v u)) = cross H p (basis v 0) +
      ∑ i : Fin 3, u i * cross H p (basis v i.succ) := by
  have he (a : ℝ) (q : Pt) : a*cross H p q = cross H p (a • q) := by
    simp only [cross,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm a]
  rw [he,←basis_sum v u hl]
  simp only [cross,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext i
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma observation {H : Form} (hs : sym H) (v u : Vel) (hl : lead v u ≠ 0) :
    obs (heat v H) u = lead v u^2 * cross H (driver (speed v u)) (driver (speed v u)) := by
  rw [pow_two,mul_assoc,cross_right _ _ _ _ hl,mul_add,Finset.mul_sum]
  have he (i : Fin 4) : lead v u * cross H (driver (speed v u)) (basis v i) =
      heat v H i 0 + ∑ j : Fin 3, u j * heat v H i j.succ := by
    rw [cross_flip hs,cross_right _ _ _ _ hl]
    rfl
  rw [he,obs,add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm (lead v u),he,(heat_flip hs v) 0 i.succ,mul_add]

end Gravity.QEI.Border
