import Gpt.GrailQInertial
import Mathlib.Tactic.FinCases

/-! Recover the scalar bound with its exact coefficient by sampling
in the fixed null direction along unit timelike trajectories. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Flat

variable {T : Profile}
variable {S : Tensor} {p U : Space} {s : ℝ}

def e : Space := ![1,0,0,0]
def axis (u v : ℝ) : Space := ![u,v,0,0]
def component (S : Tensor) : Profile := fun u v => S (axis u v) 0 0

def FixedTests (S : Tensor) : Prop :=
  ∀ p U : Space, FutureUnit U → ∀ g, Test g →
    -((flat e U)^2/(12*π^2))*penalty g ≤ observe S p U e g

lemma e_null : flat e e = 0 := by norm_num [flat,e]

lemma NullTests.fixed (h : NullTests S) : FixedTests S :=
  fun p U hu => h p U e hu e_null

lemma contract_e (S : Tensor) (p : Space) : contract S p e = S p 0 0 := by
  simp [contract,Axis,e,Fin.sum_univ_succ]

lemma Smooth.continuous_component (h : Smooth S) : ProfileContinuous (component S) := by
  have hn : Continuous (fun z : ℝ × ℝ => axis z.1 z.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [axis] <;> fun_prop
  exact (h 0 0).continuous.comp hn

theorem fixed_of_component
    (he : ∀ p : Space, S p 0 0 = T (p 0) (p 1)) (h : Timelike constant T) :
    FixedTests S := by
  intro p U hu g hg
  have hn := hu.null_cost e_null
  rw [show e 0 = 1 from rfl,one_pow,one_mul] at hn
  have hi := h.proper hg (p 0) (p 1) hu.1 hu.second
  refine (le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hn)
    (penalty_pos g)) hi).trans_eq ?_
  unfold reading observe
  apply integral_congr_ae
  filter_upwards with τ
  rw [contract_e,he]
  rfl

lemma axis_shift (b δ s τ : ℝ) :
    line (axis 0 b) (axis s (δ*s)) τ = axis (s*τ) (b+δ*(s*τ)) := by
  funext i
  fin_cases i <;> simp [axis,line,mul_assoc]

lemma proper_axis (S : Tensor) (b δ : ℝ) (hs : 0 < s) (g : ℝ → ℝ) :
    observe S (axis 0 b) (axis s (δ*s)) e (dilate s⁻¹ g) =
      s⁻¹ * sample (component S) b δ g := by
  let f := fun u => component S u (b+δ*u)*(g u)^2
  have he := Measure.integral_comp_mul_left f s
  rw [abs_of_pos (by positivity : 0 < s⁻¹),smul_eq_mul] at he
  refine Eq.trans ?_ he
  unfold observe
  apply integral_congr_ae
  filter_upwards with τ
  rw [contract_e,axis_shift,dilate,inv_inv]
  rfl

lemma choose_boost (hd : 0 < δ) :
    ∃ s > 0, FutureUnit (axis s (δ*s)) ∧ s^2=1/(2*δ) := by
  let s := √(1/(2*δ))
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = 1/(2*δ) := Real.sq_sqrt (by positivity)
  refine ⟨s,hs,⟨hs,?_⟩,he⟩
  simp [axis,flat]
  have hh := (eq_div_iff (by positivity : 2*δ ≠ 0)).mp he
  linarith

theorem FixedTests.timelike (h : FixedTests S) : Timelike constant (component S) := by
  intro b δ hd g hg
  obtain ⟨s,hs,hu,he⟩ := choose_boost hd
  have hi := h (axis 0 b) _ hu _ (hg.dilate_test (by positivity : 0 < s⁻¹))
  rw [proper_axis _ _ _ hs,hg.dilate_penalty (by positivity : 0 < s⁻¹)] at hi
  have hh := mul_le_mul_of_nonneg_left hi hs.le
  rw [mul_inv_cancel_left₀ hs.ne'] at hh
  refine le_trans (le_of_eq ?_) hh
  have hf : flat e (axis s (δ*s)) = -(δ*s) := by simp [flat,e,axis]
  rw [hf]
  have he' : s^6 = (1/(2*δ))^3 := by rw [← he,← pow_mul]
  unfold constant
  field_simp
  have hi' := (eq_div_iff (by positivity : (2*δ)^3 ≠ 0)).mp
    (by simpa only [div_pow,one_pow] using he' : s^6=1/(2*δ)^3)
  linarith only [congrArg (fun z => z*penalty g) hi']

#print axioms fixed_of_component
#print axioms FixedTests.timelike

end Flat
end Gravity.QEI
