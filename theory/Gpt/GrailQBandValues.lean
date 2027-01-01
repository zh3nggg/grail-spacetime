import Gpt.GrailQBandBead

/-! Compact time averaging gains one inverse power per derivative of the
profile. The apparent inverse powers at zero are multiplied by a function
identically zero in the entire middle interval. -/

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
variable {e : ℝ}

def tail (m q : ℕ) (e x : ℝ) := x⁻¹^q * bead (jet m) 1 e x

lemma tail_off (m q : ℕ) (he : e ≤ 0) (hx : |x| < 1) : tail m q e x = 0 := by
  have hh : jet m (e+1*x^2) = 0 :=
    Classical.byContradiction fun hn => hx.not_ge (beacon (jet_lamp _) le_rfl he hn)
  simp [tail,bead,show jet m (e+x^2) = 0 from by simpa using hh]

lemma tail_zero (m q : ℕ) (he : e ≤ 0) :
    tail m q e =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [continuous_abs.continuousAt.eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with x hx
  exact tail_off m q he hx

lemma tail_smooth (m q : ℕ) (he : e ≤ 0) :
    ContDiff ℝ ∞ (tail m q e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (tail_zero m q he)
  exact ((contDiffAt_id.inv hx).pow q).mul
    (bead_smooth (jet_lamp _) 1 e).contDiffAt

lemma tail_deriv (m q : ℕ) (he : e ≤ 0) (x : ℝ) :
    HasDerivAt (tail m (q+1) e)
      (2*tail (m+1) q e x - (q+1:ℝ)*tail m (q+2) e x) x := by
  by_cases hx : x = 0
  · subst x
    rw [tail_off (m+1) q he (by norm_num : |(0:ℝ)| < 1),
      tail_off m (q+2) he (by norm_num : |(0:ℝ)| < 1),mul_zero,mul_zero,sub_zero]
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (tail_zero _ _ he)
  have hd := ((hasDerivAt_inv hx).pow (q+1)).mul
    (bead_deriv (jet_lamp m) (A := 1) le_rfl he x)
  rw [←jet_step] at hd
  refine hd.congr_deriv ?_
  simp only [tail,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,←inv_pow]
  rw [pow_succ x⁻¹ q]
  have ha := inv_mul_cancel₀ hx
  linear_combination 2*(x⁻¹)^q*(bead (jet (m+1)) 1 e x)*ha

def val (G : ℝ → ℝ) (m q : ℕ) (e t : ℝ) :=
  ∫ s, G s * tail m q e (t-s)

lemma val_int (hg : Lamp G) (m q : ℕ) (he : e ≤ 0) (t : ℝ) :
    Integrable (fun s => G s * tail m q e (t-s)) :=
  (hg.cont.mul ((tail_smooth m q he).continuous.comp
    (continuous_const.sub continuous_id'))).integrable_of_hasCompactSupport hg.compact.mul_right

lemma plus_int (hf : Integrable F) (hg : Integrable G) :
    Integrable (fun x => F x + G x) := hf.add hg

lemma val_step (hg : Lamp G) (m q : ℕ) (he : e ≤ 0) (t : ℝ) :
    2*val G (m+1) q e t =
      val (deriv G) m (q+1) e t + (q+1:ℝ)*val G m (q+2) e t := by
  let f := fun s => G s * tail m (q+1) e (t-s)
  have hf : ContDiff ℝ 1 f := (hg.smooth.of_le (by simp)).mul
    (((tail_smooth _ _ he).of_le (by simp)).comp (contDiff_const.sub contDiff_id))
  have hk : HasCompactSupport f := hg.compact.mul_right
  have hz := D.zero volume hf hk 1
  have hd (s : ℝ) : D 1 f s =
      (deriv G s * tail m (q+1) e (t-s) + (q+1:ℝ)*(G s * tail m (q+2) e (t-s))) -
        2*(G s * tail (m+1) q e (t-s)) := by
    change deriv f s = _
    have hh := (hg.diff s).mul ((tail_deriv m q he _).comp s ((hasDerivAt_id' s).const_sub t))
    refine hh.deriv.trans ?_
    simp only [Function.comp_apply]
    ring
  simp_rw [hd] at hz
  have h₁ := val_int hg.next m (q+1) he t
  have h₂ := (val_int hg m (q+2) he t).const_mul ((q:ℝ)+1)
  have h₃ := (val_int hg (m+1) q he t).const_mul 2
  rw [integral_sub (plus_int h₁ h₂) h₃,integral_add h₁ h₂,integral_const_mul,
    integral_const_mul] at hz
  exact (sub_eq_zero.mp hz).symm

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
variable {e : ℝ}

lemma Lamp.bound (hh : Lamp H) : ∃ C : ℝ, 0 < C ∧ ∀ x, |H x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hh.cont.continuousOn
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,fun s => ?_⟩
  by_cases hu : s ∈ Icc (1:ℝ) 2
  · rw [←Real.norm_eq_abs]
    exact (hC s hu).trans (le_max_left ..)
  rw [hh.zero hu,abs_zero]
  exact zero_le_one.trans (le_max_right ..)

lemma polarity_bound (s : ℝ) : |polarity s| ≤ 1 := by
  rw [polarity,abs_le]
  have h₁ : 0 ≤ θ s := Real.smoothTransition.nonneg _
  have h₂ : θ s ≤ 1 := Real.smoothTransition.le_one _
  have h₃ : 0 ≤ θ (-s) := Real.smoothTransition.nonneg _
  have h₄ : θ (-s) ≤ 1 := Real.smoothTransition.le_one _
  constructor <;> linarith

def Active (e t s : ℝ) : Prop := s ∈ Icc (1:ℝ) 2 ∧ e+1*(t-s)^2 ∈ Icc (1:ℝ) 2

lemma active_site (hg : Lamp G) {m q : ℕ} (hn : G s * tail m q e (t-s) ≠ 0) :
    Active e t s := by
  refine ⟨hg.site _ (fun hx => hn (by rw [hx,zero_mul])),(jet_lamp m).site _ ?_⟩
  intro hx
  exact hn (by rw [tail,bead,hx,mul_zero,mul_zero,mul_zero])

lemma Active.close (ht : 4 ≤ |t|) (hs : Active e t s) (hx : Active e t x) :
    |s-x| ≤ |t|⁻¹ := by
  obtain ⟨⟨hs₁,hs₂⟩,hs₃,hs₄⟩ := hs
  obtain ⟨⟨hx₁,hx₂⟩,hx₃,hx₄⟩ := hx
  have he : |(s-x)*(2*t-s-x)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hh : |t| ≤ |2*t-s-x| := by
    rcases le_total 0 t with hh|hh
    · rw [abs_of_nonneg hh] at ht ⊢
      linarith [le_abs_self (2*t-s-x)]
    rw [abs_of_nonpos hh] at ht ⊢
    linarith [neg_le_abs (2*t-s-x)]
  rw [abs_mul] at he
  rw [←one_div,le_div_iff₀ (by linarith : 0 < |t|)]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans he

lemma Active.ratio (ht : 4 ≤ |t|) (hs : Active e t s) : |t| * |(t-s)⁻¹| ≤ 2 := by
  have hh := abs_add_le (t-s) s
  rw [sub_add_cancel,abs_of_nonneg (zero_le_one.trans hs.1.1)] at hh
  rw [abs_inv,←div_eq_mul_inv,div_le_iff₀ (by linarith [hs.1.2] : 0 < |t-s|)]
  linarith [hs.1.2]

lemma val_base (hg : Lamp G) (q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (e t : ℝ), e ≤ 0 → 4 ≤ |t| →
      |t|^(q+1) * |val G 0 q e t| ≤ B := by
  obtain ⟨A,hA,hg'⟩ := hg.bound
  obtain ⟨C,hC,hc⟩ := (jet_lamp 0).bound
  let P := A*(2^q*(1*C))
  have hp : 0 < P := by unfold P; positivity
  refine ⟨2*P,by positivity,fun e t _ ht => ?_⟩
  let f := fun s => |t|^q * (G s * tail 0 q e (t-s))
  have he : |t|^q * |val G 0 q e t| = ‖∫ s, f s‖ := by
    unfold f val
    rw [integral_const_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ |t|^q)]
  rw [pow_succ,mul_right_comm,he]
  by_cases hh : ∃ x, Active e t x
  · obtain ⟨x,hx⟩ := hh
    let I := Icc (x-|t|⁻¹) (x+|t|⁻¹)
    have hz (s : ℝ) (hs : s ∉ I) : f s = 0 := by
      by_cases hn : G s * tail 0 q e (t-s) = 0
      · exact mul_eq_zero_of_right _ hn
      obtain ⟨h₁,h₂⟩ := abs_le.mp (Active.close ht (active_site hg hn) hx)
      exact (hs ⟨by linarith,by linarith⟩).elim
    have hu (s : ℝ) (_ : s ∈ I) : ‖f s‖ ≤ P := by
      by_cases hn : G s * tail 0 q e (t-s) = 0
      · simp only [f,hn,mul_zero,norm_zero]
        exact hp.le
      have hy := Active.ratio ht (active_site hg hn)
      rw [Real.norm_eq_abs]
      unfold f tail bead
      simp only [abs_mul,abs_pow,abs_abs]
      rw [mul_left_comm (|t|^q),← mul_assoc (|t|^q),←mul_pow]
      exact mul_le_mul (hg' s)
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hy _)
          (mul_le_mul (polarity_bound _) (hc _) (abs_nonneg _) zero_le_one)
          (by positivity) (by positivity)) (by positivity) hA.le
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (mul_le_mul_of_nonneg_right
      (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hu)
      (abs_nonneg t)).trans ?_
    have ht' : 0 < |t| := by linarith
    have hq : 0 < |t|⁻¹ := inv_pos.mpr ht'
    rw [Real.volume_real_Icc_of_le (by linarith : x-|t|⁻¹ ≤ x+|t|⁻¹)]
    apply le_of_eq
    field_simp
    ring
  have hz (s : ℝ) : f s = 0 := by
    apply mul_eq_zero_of_right
    exact Classical.byContradiction fun hn => hh ⟨s,active_site hg hn⟩
  simp only [hz,integral_zero,norm_zero,zero_mul]
  positivity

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

theorem val_bound (hg : Lamp G) (m q : ℕ) :
    ∃ B, 0 < B ∧ ∀ (e t : ℝ), e ≤ 0 → 4 ≤ |t| →
      |t|^(m+q+1) * |val G m q e t| ≤ B := by
  induction m generalizing q G with
  | zero => rw [zero_add]; exact val_base hg q
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih hg.next (q+1)
    obtain ⟨B,hB,hb⟩ := ih hg (q+2)
    refine ⟨(A+(q+1:ℝ)*B)/2,by positivity,fun e t he ht => ?_⟩
    have hu := ha e t he ht
    have hv := hb e t he ht
    let d := k+1+q+1
    rw [show k+(q+1)+1 = d by unfold d;omega] at hu
    have hh : |t|^d * |val G k (q+2) e t| ≤ B :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ |t|)
        (show d ≤ k+(q+2)+1 by unfold d;omega)) (abs_nonneg _)).trans hv
    have hx := val_step hg k q he t
    have hi : |val G (k+1) q e t| * 2 ≤ |val (deriv G) k (q+1) e t| +
        (q+1:ℝ)*|val G k (q+2) e t| := by
      have hy := abs_add_le (val (deriv G) k (q+1) e t) ((q+1:ℝ)*val G k (q+2) e t)
      rw [←hx,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (by positivity : 0 < (q+1:ℝ)),mul_comm (2:ℝ)] at hy
      exact hy
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_assoc]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    rw [mul_add,mul_left_comm _ (q+1:ℝ)]
    exact add_le_add hu (mul_le_mul_of_nonneg_left hh (by positivity))

lemma plain_bound (hg : Lamp G) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Pt, 4 ≤ |p 0| →
      |p 0|^(m+1)*|∫ s, G s*tail m 0 (-a2 (spatialPart p)) (p 0-s)| ≤ C := by
  obtain ⟨B,hB,hb⟩ := val_bound hg m 0
  exact ⟨B,hB,fun p ht => hb _ _ (neg_nonpos.mpr (a2_pos _)) ht⟩

end Gravity.QEI.Band
