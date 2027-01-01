import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Gpt.GravityAuditPulseVelocity

/-!
Fewer than six scalar probes leave a local ambiguity. The only geometry
used here is the Cartesian form of the conservation equations. Multiplying
a polynomial by the flat bump exp(-1/g) on g>0 converts these equations
into polynomial identities of controlled degree. The rank count works
for arbitrary linear scalar probes, not just timelike squares.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Mask
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open MvPolynomial

abbrev Idx := Fin 4
abbrev Vec := Idx → ℝ
abbrev Poly := MvPolynomial Idx ℝ
abbrev Box (n : ℕ) := ↥(restrictDegree Idx ℝ n)
abbrev Coeffs (n : ℕ) := Sym2 Idx → Box n
abbrev Test := Idx → Idx → ℝ

variable {n k : ℕ} {P Q : Poly}

private def boxEquiv (n : ℕ) :
    {a : Idx →₀ ℕ // ∀ i, a i ≤ n} ≃ (Idx → Fin (n+1)) where
  toFun a i := ⟨a.val i,Nat.lt_succ_of_le (a.property i)⟩
  invFun v := ⟨Finsupp.equivFunOnFinite.symm (fun i => (v i).val),
    fun i => Nat.le_of_lt_succ (v i).isLt⟩
  left_inv a := by
    apply Subtype.ext
    apply Finsupp.equivFunOnFinite.injective
    simp
  right_inv v := by
    funext i
    apply Fin.ext
    rfl

theorem dimension (n : ℕ) : Module.finrank ℝ (Box n) = (n+1)^4 := by
  let I := {a : Idx →₀ ℕ // ∀ i, a i ≤ n}
  let _ : Fintype I := Fintype.ofEquiv _ (boxEquiv n).symm
  let b : Module.Basis I ℝ (Box n) :=
    basisRestrictSupport ℝ {a : Idx →₀ ℕ | ∀ i, a i ≤ n}
  rw [Module.finrank_eq_card_basis b,Fintype.card_congr (boxEquiv n)]
  simp [Idx]

private lemma partial_bound (hp : P ∈ restrictDegree Idx ℝ n) (i : Idx) :
    pderiv i P ∈ restrictDegree Idx ℝ n := by
  rw [mem_restrictDegree] at hp ⊢
  intro a ha j
  rw [mem_support_iff,coeff_pderiv] at ha
  have hh := hp (a + Finsupp.single i 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul ha)) j
  rw [add_apply] at hh
  exact (Nat.le_add_right _ _).trans hh

def shape (r : ℝ) : Poly := C r - ∑ i : Idx, (X i)^2

lemma shape_bound (r : ℝ) : shape r ∈ restrictDegree Idx ℝ 2 := by
  rw [mem_restrictDegree_iff_sup]
  intro i
  rw [← degreeOf_def]
  unfold shape
  refine (degreeOf_sub_le i _ _).trans (max_le ?_ ?_)
  · simp
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (degreeOf_pow_le i _ _).trans ?_
  simp only [degreeOf_X]
  split <;> decide

def radial (r : ℝ) (i : Idx) (P : Poly) :=
  shape r ^ 2 * pderiv i P + pderiv i (shape r) * P

lemma radial_bound (r : ℝ) (i : Idx) (hp : P ∈ restrictDegree Idx ℝ n) :
    radial r i P ∈ restrictDegree Idx ℝ (n+4) := by
  rw [mem_restrictDegree_iff_sup]
  intro j
  rw [← degreeOf_def]
  have bound {m : ℕ} {Q : Poly} (h : Q ∈ restrictDegree Idx ℝ m) : degreeOf j Q ≤ m := by
    rw [degreeOf_def]
    exact (mem_restrictDegree_iff_sup _ _ _).mp h j
  unfold radial
  apply (degreeOf_add_le _ _ _).trans
  refine max_le ((degreeOf_mul_le _ _ _).trans ?_) ((degreeOf_mul_le _ _ _).trans ?_)
  · have hh := (degreeOf_pow_le j (shape r) 2).trans
      (Nat.mul_le_mul_left 2 (bound (shape_bound r)))
    have hd := bound (partial_bound hp i)
    omega
  have hh := bound (partial_bound (shape_bound r) i)
  have hd := bound hp
  omega

def jet (r : ℝ) (i : Idx) : Box n →ₗ[ℝ] Box (n+4) where
  toFun p := ⟨radial r i p.val,radial_bound r i p.property⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [Submodule.coe_add,radial,map_add]
    ring
  map_smul' c p := by
    apply Subtype.ext
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,radial,Derivation.map_smul,mul_smul_comm,
      smul_add]

def sample (L : Test) : Coeffs n →ₗ[ℝ] Box n :=
  ∑ i, ∑ j, L i j • LinearMap.proj s(i,j)

def balance (r : ℝ) (j : Idx) : Coeffs n →ₗ[ℝ] Box (n+4) :=
  (jet r 0).comp (LinearMap.proj s(0,j)) -
    ∑ i : Fin 3, (jet r i.succ).comp (LinearMap.proj s(i.succ,j))

def constrain (L : Fin k → Test) (r : ℝ) :
    Coeffs n →ₗ[ℝ] (Fin k → Box n) × (Idx → Box (n+4)) :=
  (LinearMap.pi fun i => sample (L i)).prod (LinearMap.pi fun j => balance r j)

/-- Each of the ten independent entries has 101⁴ coefficients.
Each scalar probe costs at most 101⁴ rows and each conservation equation
at most 105⁴ rows. -/
theorem excess (hk : k ≤ 5) :
    Module.finrank ℝ ((Fin k → Box 100) × (Idx → Box (100+4))) <
      Module.finrank ℝ (Coeffs 100) := by
  rw [Module.finrank_prod]
  unfold Coeffs
  simp only [Module.finrank_pi_fintype,dimension,Finset.sum_const,Finset.card_univ,
    Sym2.card,Idx,Fintype.card_fin,smul_eq_mul]
  change k * 101^4 + 4 * 105^4 < 10 * 101^4
  omega

theorem kernel (L : Fin k → Test) (hk : k ≤ 5) (r : ℝ) :
    ∃ B : Coeffs 100, B ≠ 0 ∧ (∀ i, sample (L i) B = 0) ∧ (∀ j, balance r j B = 0) := by
  have he := LinearMap.ker_ne_bot_of_finrank_lt (f:=constrain (n:=100) L r) (excess hk)
  obtain ⟨B,hB,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have hz := LinearMap.mem_ker.mp hB
  exact ⟨B,hne,fun i => congrFun (congrArg Prod.fst hz) i,
    fun j => congrFun (congrArg Prod.snd hz) j⟩

def entry (B : Coeffs n) (i j : Idx) : Poly := (B s(i,j)).val

lemma entry_symm (B : Coeffs n) (i j : Idx) : entry B i j = entry B j i := by
  unfold entry
  rw [Sym2.eq_swap]

lemma sample_zero {B : Coeffs n} {L : Test} (h : sample L B = 0) :
    (∑ i, ∑ j, L i j • entry B i j) = 0 := by
  have hh := congrArg Subtype.val h
  simpa only [sample,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,entry] using hh

lemma balance_zero {B : Coeffs n} {r : ℝ} {j : Idx} (h : balance r j B = 0) :
    radial r 0 (entry B 0 j) = ∑ i : Fin 3, radial r i.succ (entry B i.succ j) := by
  have hh := congrArg Subtype.val h
  simpa only [balance,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_zero,jet,
    LinearMap.coe_mk,AddHom.coe_mk,sub_eq_zero,entry] using hh

/-- Polynomial jets evaluated along Cartesian coordinate lines. -/
theorem smooth_eval (P : Poly) : ContDiff ℝ ∞ (fun x : Vec => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (contDiff_apply ℝ _ i)

theorem partial_eval (P : Poly) (x : Vec) (i : Idx) :
    HasDerivAt (fun t : ℝ => eval (x + t • Pi.single i 1) P)
      (eval x (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C,map_zero,eval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have he : HasDerivAt (fun t : ℝ => x j + t*((Pi.single i 1 : Vec) j))
        ((Pi.single i 1 : Vec) j) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ((Pi.single i 1 : Vec) j)).const_add (x j))
    have hx : eval x (pderiv i (X j)) = (Pi.single i 1 : Vec) j := by
      by_cases h : j = i
      · simp [h]
      simp [h]
    simp only [map_mul,eval_X,pderiv_mul,map_add,hx,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [zero_smul,add_zero,zero_mul] using! hp.mul he

def bump (r : ℝ) (P : Poly) (x : Vec) := expNegInvGlue (eval x (shape r)) * eval x P

lemma bump_smooth (r : ℝ) (P : Poly) : ContDiff ℝ ∞ (bump r P) :=
  (expNegInvGlue.contDiff.comp (smooth_eval _)).mul (smooth_eval P)

def scale (r : ℝ) (x : Vec) :=
  expNegInvGlue (eval x (shape r)) * ((eval x (shape r))⁻¹)^2

private lemma radial_eq (g a b c : ℝ) :
    expNegInvGlue g * (g⁻¹)^2 * (g^2*a + b*c) =
      (g⁻¹)^2 * expNegInvGlue g * b * c + expNegInvGlue g * a := by
  by_cases hg : g = 0
  · simp [hg]
  field_simp
  ring

private lemma chain {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => expNegInvGlue (g t) * f t)
      (expNegInvGlue (g 0) * ((g 0)⁻¹)^2 * ((g 0)^2*a + b*f 0)) 0 := by
  have he : HasDerivAt expNegInvGlue (((g 0)⁻¹)^2 * expNegInvGlue (g 0)) (g 0) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) (g 0)
  rw [radial_eq]
  exact (he.comp 0 hg).mul hf

lemma bump_deriv (r : ℝ) (P : Poly) (x : Vec) (i : Idx) :
    HasDerivAt (fun t : ℝ => bump r P (x + t • Pi.single i 1))
      (scale r x * eval x (radial r i P)) 0 := by
  have h := chain (partial_eval P x i) (partial_eval (shape r) x i)
  simp only [zero_smul,add_zero] at h
  simp only [scale,radial,map_add,map_mul,map_pow,bump]
  exact h

lemma bump_sample {B : Coeffs n} {L : Test} (h : sample L B = 0) (r : ℝ) (x : Vec) :
    (∑ i, ∑ j, L i j * bump r (entry B i j) x) = 0 := by
  have ht := congrArg (eval x) (sample_zero h)
  simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero] at ht
  simpa only [Finset.mul_sum,bump,mul_left_comm (expNegInvGlue _) (L _ _),mul_zero]
    using congrArg (expNegInvGlue (eval x (shape r)) * ·) ht

lemma shape_value (r : ℝ) (x : Vec) : eval x (shape r) = r - ∑ i, (x i)^2 := by
  simp only [shape,map_sub,eval_C,map_sum,map_pow,eval_X]

lemma bump_nonzero {B : Coeffs n} (hb : B ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ x : Vec, ∃ i j, bump r (entry B i j) x ≠ 0 := by
  by_contra! hz
  let a := Real.sqrt (r/8)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hh : a^2 = r/8 := Real.sq_sqrt (by positivity)
  apply hb
  funext ij
  induction ij using Sym2.inductionOn with
  | mk i j =>
    apply Subtype.ext
    change entry B i j = 0
    refine MvPolynomial.funext_set (fun _ => Ioo (-a) a)
      (fun _ => Set.Ioo_infinite (show -a < a by linarith)) ?_
    intro x hx
    have hu : ∑ l, (x l)^2 ≤ ∑ _l : Idx, a^2 := by
      apply Finset.sum_le_sum
      intro l _
      have h := hx l (mem_univ _)
      exact sq_le_sq.mpr ((abs_lt.mpr h).le.trans (le_abs_self a))
    simp only [Finset.sum_const,Finset.card_univ,Idx,Fintype.card_fin,nsmul_eq_mul] at hu
    have hp : 0 < eval x (shape r) := by
      rw [shape_value]
      norm_num at hu
      linarith
    rw [map_zero]
    exact (mul_eq_zero.mp (hz x i j)).resolve_left (expNegInvGlue.pos_of_pos hp).ne'

#print axioms dimension
#print axioms radial_bound
#print axioms excess
#print axioms kernel
#print axioms bump_smooth
#print axioms bump_deriv
#print axioms bump_sample
#print axioms bump_nonzero

end Gravity.Flash.Pulse.Mask
