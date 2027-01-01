import Gpt.GrailQBorderDirections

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

variable {g : Chart → ℝ} {a b : Fin 4}

def Quiet (S : Tensor) (p : Chart) := ∀ᶠ q in 𝓝 p, S (flat q) = 0

def ProductOK (S : Tensor) (g : Chart → ℝ) :=
  ∀ p : Chart, Quiet S p ∨ ContDiffAt ℝ 1 g p

lemma ProductOK.regular (hg : ProductOK S g) (hs : C1 S) (a b : Fin 4) :
    ContDiff ℝ 1 (fun p => g p * elt S a b p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  rcases hg p with hh|hh
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hh] with q hq
    simp [elt,hq]
  exact hh.mul (reg hs a b).contDiffAt

lemma ProductOK.rule (hg : ProductOK S g) (hs : C1 S) (a b : Fin 4) (p : Chart) :
    D (axis a) (fun q => g q * elt S a b q) p =
      g p * D (axis a) (elt S a b) p + D (axis a) g p * elt S a b p := by
  unfold D
  rcases hg p with hh|hh
  · have h₁ : elt S a b =ᶠ[𝓝 p] fun _ => 0 :=
      hh.mono fun q hq => by simp [elt,hq]
    have h₂ : (fun q => g q * elt S a b q) =ᶠ[𝓝 p] fun _ => 0 :=
      h₁.mono fun q hq => by simp [hq]
    rw [h₂.fderiv_eq,h₁.fderiv_eq,h₁.eq_of_nhds]
    simp
  rw [fderiv_fun_mul (hh.differentiableAt one_ne_zero) ((reg hs a b).differentiable one_ne_zero _)]
  simp [mul_comm]

def currentVec (g : Chart → ℝ) (p : Chart) : Pt :=
  fun i => mark i * D (axis i) g p

def contracted (S : Tensor) (g : Chart → ℝ) (b : Fin 4) (p : Chart) :=
  ∑ i, currentVec g p i * elt S i b p

theorem cancel_column (h : C1 S) (hc : Conserved S) (hg : ProductOK S g)
    (hk : ∀ a b, HasCompactSupport (fun p => g p * elt S a b p)) (b : Fin 4) :
    Integrable (contracted S g b) ∧ (∫ p, contracted S g b p) = 0 := by
  let := volume_chart
  let f (i : Fin 4) (p : Chart) := g p * elt S i b p
  have he (p : Chart) : contracted S g b p =
      ∑ i, mark i * D (axis i) (f i) p := by
    conv_rhs =>
      arg 2
      ext i
      rw [show f i = (fun q => g q * elt S i b q) from rfl,hg.rule h]
      rw [mul_add,mul_left_comm (mark i) (g p),←mul_assoc (mark i) (D (axis i) g p)]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,column_zero h hc,mul_zero,zero_add]
    rfl
  have hi (i : Fin 4) (_ : i ∈ Finset.univ) :
      Integrable (fun p => mark i * D (axis i) (f i) p) :=
    (D.integrable volume (hg.regular h _ _) (hk i b) (axis i)).const_mul _
  have hz (i : Fin 4) : (∫ p, D (axis i) (f i) p) = 0 :=
    D.zero volume (hg.regular h _ _) (hk i b) (axis i)
  rw [show contracted S g b = _ from funext he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp [integral_const_mul,hz]

def costate (S : Tensor) (v : Vel) (j : Fin 4) (g : Chart → ℝ) (p : Chart) :=
  cross (S (flat p)) (currentVec g p) (basis v j)

theorem cancellation (h : C1 S) (hc : Conserved S) (hg : ProductOK S g)
    (hk : ∀ a b, HasCompactSupport (fun p => g p * elt S a b p)) (v : Vel) (j : Fin 4) :
    Integrable (costate S v j g) ∧ (∫ p, costate S v j g p) = 0 := by
  have he : costate S v j g = fun p => ∑ b, contracted S g b p * basis v j b := by
    funext p
    simp only [costate,contracted,cross,elt,Finset.sum_mul]
    rw [Finset.sum_comm]
  have hi b (_ : b ∈ Finset.univ) := (cancel_column h hc hg hk b).1.mul_const (basis v j b)
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  apply Finset.sum_eq_zero
  intro b _
  rw [integral_mul_const,(cancel_column h hc hg hk b).2,zero_mul]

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

def linear (H : Form) (q : Pt) : Pt →ₗ[ℝ] ℝ where
  toFun p := cross H p q
  map_add' a b := by simp [cross,add_mul,Finset.sum_add_distrib]
  map_smul' t p := by simp [cross,mul_assoc,Finset.mul_sum]

def testing (v : Vel) (J P : ℝ → ℝ) (F : Vel → ℝ) (p : Chart) :=
  J p.1 * P (tau v p) * F (place v p)

variable {J P : ℝ → ℝ}

lemma testing_smooth (hJ : ContDiff ℝ 1 J) (hP : ContDiff ℝ 1 P)
    (hF : ContDiffAt ℝ 1 F (place v p)) : ContDiffAt ℝ 1 (testing v J P F) p :=
  ((hJ.comp contDiff_fst).contDiffAt.mul (hP.comp (tau v).contDiff).contDiffAt).mul
    (hF.comp p (place v).contDiff.contDiffAt)

lemma on_space (hF : DifferentiableAt ℝ F (place v p)) (i : Fin 4) :
    mark i * D (axis i) (fun q => F (place v q)) p =
      ∑ k : Fin 3, pd k F (place v p)*basis v k.succ i := by
  let L := fderiv ℝ F (place v p)
  have he : mark i • place v (axis i) = ∑ k : Fin 3, basis v k.succ i • ek k := by
    ext j
    rw [Pi.smul_apply,smul_eq_mul,place_axis]
    simp [Finset.sum_apply,ek,Pi.single_apply,mul_ite]
  have hh := congrArg L he
  rw [map_smul,map_sum] at hh
  unfold D
  rw [show (fun q : Chart => F (place v q)) = F ∘ (place v) by rfl,
    fderiv_comp _ hF (place v).differentiableAt,ContinuousLinearMap.fderiv]
  refine hh.trans ?_
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl

lemma scalar_jet_at (J : ℝ → ℝ) (hJ : Differentiable ℝ J) (A : Chart →L[ℝ] ℝ)
    (p z : Chart) : D z (fun q => J (A q)) p = deriv J (A p)*A z := by
  unfold D
  have he := (hJ (A p)).hasDerivAt.comp_hasFDerivAt p A.hasFDerivAt
  exact congrArg (fun d : Chart →L[ℝ] ℝ => d z) he.fderiv

lemma on_axis (hJ : ContDiff ℝ 1 J) (hP : ContDiff ℝ 1 P)
    (hF : DifferentiableAt ℝ F (place v p)) (i : Fin 4) :
    currentVec (testing v J P F) p i =
      (-(deriv J p.1 * P (tau v p) * F (place v p))) * driver 0 i +
      (-(J p.1 * deriv P (tau v p) * F (place v p))) * basis v 0 i +
      J p.1 * P (tau v p) * ∑ k, pd k F (place v p)*basis v k.succ i := by
  have h₁ : DifferentiableAt ℝ (fun q : Chart => J q.1) p :=
    (hJ.comp contDiff_fst).differentiable one_ne_zero _
  have h₂ : DifferentiableAt ℝ (fun q : Chart => P (tau v q)) p :=
    (hP.comp (tau v).contDiff).differentiable one_ne_zero _
  have h₃ : DifferentiableAt ℝ (fun q : Chart => F (place v q)) p :=
    hF.comp p (place v).differentiableAt
  have he : mark i * (axis i).1 = -driver 0 i := by
    cases i using Fin.cases <;> simp [axes₀,axesᵢ,mark]
  have hj : D (axis i) (fun q => J q.1) p = deriv J p.1*(axis i).1 :=
    scalar_jet_at J (hJ.differentiable one_ne_zero) (ContinuousLinearMap.fst ℝ ℝ Vel) p _
  unfold currentVec testing
  rw [←on_space hF,←neg_eq_iff_eq_neg.mpr he,
    ←neg_eq_iff_eq_neg.mpr (tau_axis v i)]
  unfold D at hj ⊢
  have h₄ : DifferentiableAt ℝ (fun q : Chart => J q.1 * P (tau v q)) p := h₁.mul h₂
  rw [fderiv_fun_mul h₄ h₃,fderiv_fun_mul h₁ h₂]
  simp only [add_apply,smul_apply,smul_eq_mul]
  have hp := scalar_jet_at P (hP.differentiable one_ne_zero) (tau v) p (axis i)
  unfold D at hp
  rw [hp,hj]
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
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

variable {J P : ℝ → ℝ}

def scan (v : Vel) (j : Fin 4) (F : Vel → ℝ) (H : Form) (z : Vel) :=
  ∑ i : Fin 3, heat v H i.succ j * pd i F z

lemma evaluate (hJ : ContDiff ℝ 1 J) (hP : ContDiff ℝ 1 P)
    (hF : DifferentiableAt ℝ F (place v p)) (S : Tensor) (j : Fin 4) :
    costate S v j (testing v J P F) p =
      -(deriv J p.1 * P (tau v p) * F (place v p)) * cross (S (flat p)) (driver 0) (basis v j) +
      (-(J p.1 * deriv P (tau v p) * F (place v p))) * heat v (S (flat p)) 0 j +
      J p.1 * P (tau v p) * scan v j F (S (flat p)) (place v p) := by
  let L := linear (S (flat p)) (basis v j)
  have he : currentVec (testing v J P F) p =
      -(deriv J p.1 * P (tau v p) * F (place v p)) • driver 0 +
      (-(J p.1 * deriv P (tau v p) * F (place v p))) • basis v 0 +
      (J p.1 * P (tau v p)) • ∑ i : Fin 3, pd i F (place v p) • basis v i.succ := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    exact on_axis hJ hP hF i
  have hh : scan v j F (S (flat p)) (place v p) =
      L (∑ i : Fin 3, pd i F (place v p) • basis v i.succ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl
  change L (currentVec _ p) = _
  rw [he,map_add,map_add,map_smul,map_smul,map_smul,hh]
  rfl

end Gravity.QEI.Border
