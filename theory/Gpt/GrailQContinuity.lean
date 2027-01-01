import Gpt.GrailQCounter

/-! Uniform continuity is genuinely global. The transverse derivative can
grow along the ray even though the Hölder constant of order 1/2 is finite. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

lemma floor_lip (x y : ℝ) : |ρ x - ρ y| ≤ |x-y| := by
  have he : ρ x - ρ y =
      (x-y)*(-(x+y))/(16*(1+x^2)*(1+y^2)) := by
    rw [ρ,ρ]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 16*(1+x^2)*(1+y^2)),
    abs_mul,abs_neg,div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x*y),sq_nonneg (x+1),sq_nonneg (x-1),
    sq_nonneg (y+1),sq_nonneg (y-1)]

lemma level_four (x u : ℝ) : (level x u)^4 = u^2 + ρ x^4 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,level_sq,Real.sq_sqrt (by positivity)]

lemma level_horizontal (x y u : ℝ) : |level x u - level y u| ≤ |x-y| := by
  let L := level x u
  let M := level y u
  have hp : 0 < L := level_pos _ _
  have hq : 0 < M := level_pos _ _
  have hl : ρ x ≤ L := level_lower _ _
  have hm : ρ y ≤ M := level_lower _ _
  have he : (L-M)*((L+M)*(L^2+M^2)) =
      (ρ x - ρ y)*((ρ x + ρ y)*(ρ x^2+ρ y^2)) := by
    dsimp [L,M]
    linarith only [level_four x u,level_four y u]
  have hv := congrArg (fun t : ℝ => |t|) he
  have hx := floor_pos x
  have hy := floor_pos y
  rw [abs_mul,abs_of_pos (by positivity : 0 < (L+M)*(L^2+M^2)),abs_mul,
    abs_of_pos (by positivity : 0 < (ρ x + ρ y)*(ρ x^2+ρ y^2))] at hv
  apply le_of_mul_le_mul_right _ (show 0 < (L+M)*(L^2+M^2) by positivity)
  change |L-M| * _ ≤ _
  rw [hv]
  exact mul_le_mul (floor_lip x y) (by gcongr) (by positivity) (abs_nonneg _)

lemma level_vertical (x u v : ℝ) : |level x u - level x v| ≤ √|u-v| := by
  let L := level x u
  let M := level x v
  have hp : 0 < L := level_pos _ _
  have hq : 0 < M := level_pos _ _
  have hl : |u| ≤ L^2 := (Real.sqrt_le_iff.mp (squeeze x u).1).2
  have hm : |v| ≤ M^2 := (Real.sqrt_le_iff.mp (squeeze x v).1).2
  have he : (L^2-M^2)*(L^2+M^2) = (u-v)*(u+v) := by
    dsimp [L,M]
    linarith only [level_four x u,level_four x v]
  have hv := congrArg (fun t : ℝ => |t|) he
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < L^2+M^2)] at hv
  have hh : |L^2-M^2| ≤ |u-v| := by
    apply le_of_mul_le_mul_right _ (show 0 < L^2+M^2 by positivity)
    rw [hv]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hl hm)) (abs_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  change (L-M)^2 ≤ _
  apply le_trans _ hh
  rcases le_total L M with h|h
  · exact (show (L-M)^2 ≤ -(L^2-M^2) by nlinarith).trans (neg_le_abs _)
  · exact (show (L-M)^2 ≤ L^2-M^2 by nlinarith).trans (le_abs_self _)

def denom (x t : ℝ) := 1+(1+x^2)*t^2

lemma denom_low (x t : ℝ) : 1 ≤ denom x t := le_add_of_nonneg_right (by positivity)
lemma denom_pos (x t : ℝ) : 0 < denom x t := zero_lt_one.trans_le (denom_low _ _)
lemma denom_sq (x t : ℝ) : t^2 ≤ denom x t := by
  unfold denom
  nlinarith [sq_nonneg (x*t)]

def total (x t : ℝ) := (t-ρ x)/denom x t

lemma total_lip (hu : ρ x ≤ u) (hv : ρ x ≤ v) :
    |total x u-total x v| ≤ |u-v| := by
  let d := 1+x^2
  have hd : 0 < d := by unfold d; positivity
  have hp := floor_pos x
  have h₁ := denom_pos x u
  have h₂ := denom_pos x v
  have he : total x u - total x v =
      (u-v)*(1 + d*(ρ x*(u+v)-u*v))/(denom x u*denom x v) := by
    rw [total,total,div_sub_div _ _ h₁.ne' h₂.ne']
    unfold d denom
    ring
  rw [he,abs_div,abs_of_pos (mul_pos h₁ h₂),abs_mul,div_le_iff₀ (mul_pos h₁ h₂)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hc : |ρ x*(u+v)-u*v| ≤ u*v := by
    rw [abs_le]
    constructor <;> nlinarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul,abs_of_pos hd]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hc hd.le) 1).trans ?_
  change 1 + d*(u*v) ≤ (1+d*u^2)*(1+d*v^2)
  have hm : u*v ≤ u^2+v^2 := by nlinarith [sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]
  linarith only [mul_le_mul_of_nonneg_left hm hd.le,sq_nonneg (d*u*v)]

#print axioms level_vertical
#print axioms total_lip

end Gravity.QEI

/-! A bound on the joint modulus, uniform even for points escaping to infinity. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

lemma norm_denom (x t : ℝ) : |x| * t ≤ denom x t := by
  have hc := sq_nonneg (|x| * t-1)
  rw [sub_sq,mul_pow,sq_abs] at hc
  unfold denom
  nlinarith [sq_nonneg (x*t),sq_nonneg t]

lemma total_horizontal (h : ρ x ≤ t) (y : ℝ) :
    |total x t - total y t| ≤ 3*|x-y| := by
  have ht := (floor_pos _).trans_le h
  have h₁ := denom_pos x t
  have h₂ := denom_pos y t
  have he : total x t - total y t =
      ((t-ρ x)*((y-x)*(x+y)*t^2)+(ρ y-ρ x)*denom x t)/(denom x t*denom y t) := by
    rw [total,total,div_sub_div _ _ h₁.ne' h₂.ne']
    unfold denom
    ring
  have hw : |x+y| * t * t^2 ≤ 2*(denom x t*denom y t) := by
    have hu := mul_le_mul (norm_denom x t) (denom_sq y t) (sq_nonneg t) h₁.le
    have hv := mul_le_mul (norm_denom y t) (denom_sq x t) (sq_nonneg t) h₂.le
    linarith only [hu,hv,mul_le_mul_of_nonneg_right (abs_add_le x y)
      (show 0 ≤ t*t^2 by positivity)]
  have hs : |ρ y-ρ x| ≤ |x-y| := (floor_lip y x).trans_eq (abs_sub_comm _ _)
  rw [he,abs_div,abs_of_pos (mul_pos h₁ h₂),div_le_iff₀ (mul_pos h₁ h₂)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm y x,
    abs_of_nonneg (sq_nonneg t),abs_of_pos h₁]
  have hw' : (t-ρ x) * (|x-y| * |x+y| * t^2) ≤ |x-y| * (2*(denom x t*denom y t)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self t (floor_pos _).le) (by positivity)) ?_
    linarith only [mul_le_mul_of_nonneg_left hw (abs_nonneg (x-y))]
  have hh : |ρ y-ρ x| * denom x t ≤ |x-y| * (denom x t * denom y t) :=
    mul_le_mul hs (le_mul_of_one_le_right h₁.le (denom_low _ _)) h₁.le (abs_nonneg _)
  linarith only [hw',hh]

lemma rise_modulus (x y u v : ℝ) :
    |rise x u-rise y v| ≤ 4*|x-y| + √|u-v| := by
  let L := level x u
  let M := level y v
  let t := max L M
  have ha : ρ x ≤ L := level_lower _ _
  have hb : ρ y ≤ M := level_lower _ _
  have ht : L ≤ t := le_max_left _ _
  have ht' : M ≤ t := le_max_right _ _
  have hw : |L-t|+|t-M| = |L-M| := by
    unfold t
    rcases le_total L M with h|h
    · simp [max_eq_right h]
    · simp [max_eq_left h]
  have hs : |L-M| ≤ |x-y| + √|u-v| := by
    unfold L M
    exact (abs_sub_le _ (level y u) _).trans
      (add_le_add (level_horizontal x y u) (level_vertical y u v))
  change |total x L-total y M| ≤ _
  refine (abs_sub_le _ (total x t) _).trans ?_
  refine (add_le_add (total_lip ha (ha.trans ht)) (abs_sub_le _ (total y t) _)).trans ?_
  linarith only [total_horizontal (ha.trans ht) y,total_lip (hb.trans ht') hb,hw,hs]

lemma pulse_lip :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |pulse y - pulse x| ≤ B * |y-x| := by
  have hs : Test pulse := ⟨pulse_smooth,pulse_compact⟩
  obtain ⟨b,hb⟩ := hs.next.compact.exists_bound_of_continuousOn hs.next.continuous.continuousOn
  refine ⟨max b 0,le_max_right _ _,?_⟩
  intro x y
  obtain ⟨z,_,he⟩ := hs.mean_abs x y
  rw [he,abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases hz : z ∈ tsupport (deriv pulse)
  · exact (hb z hz).trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
  exact le_max_right _ _

lemma pulse_product {B : ℝ} (hl : ∀ x y, |pulse y-pulse x| ≤ B * |y-x|)
    (x y u v : ℝ) : |pulse x*pulse u - pulse y*pulse v| ≤
      B * |x-y| + B * |u-v| := by
  rw [show pulse x*pulse u - pulse y*pulse v =
    (pulse x - pulse y)*pulse u + (pulse u - pulse v)*pulse y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (pulse_pos u),abs_of_nonneg (pulse_pos y)]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (pulse_top _)).trans (hl _ _))
    ((mul_le_of_le_one_right (abs_nonneg _) (pulse_top _)).trans (hl _ _))

theorem witness_uniform (ha : 0 < a) :
    UniformContinuous (fun p : ℝ × ℝ => witness a p.1 p.2) := by
  obtain ⟨B,hB,h⟩ := pulse_lip
  let F (t : ℝ) := a*((4*t+√t)+(1/1000000)*(B*t+B*t))
  have hc : Continuous F := by unfold F; fun_prop
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨δ,hδ,?_⟩
  rintro ⟨x,u⟩ ⟨y,v⟩ hd
  let t := dist (x,u) (y,v)
  have ht : 0 ≤ t := dist_nonneg
  have hf : F t < ε := by
    have he' := he (show dist t 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht]; exact hd)
    rw [Real.dist_eq,show F 0 = 0 by simp [F],sub_zero] at he'
    exact (le_abs_self _).trans_lt he'
  have hu : |u-v| ≤ t := le_max_right _ _
  have hx : |x-y| ≤ t := le_max_left _ _
  change dist (witness a x u) (witness a y v) < _
  rw [Real.dist_eq,witness,witness,← mul_sub,abs_mul,abs_of_pos ha]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ ha.le) hf
  rw [show rise x u-1/1000000*(pulse x*pulse u) -
    (rise y v-1/1000000*(pulse y*pulse v)) =
    (rise x u-rise y v) - 1/1000000*(pulse x*pulse u-pulse y*pulse v) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/1000000)]
  exact add_le_add ((rise_modulus _ _ _ _).trans (by gcongr))
    (mul_le_mul_of_nonneg_left ((pulse_product h _ _ _ _).trans (by gcongr)) (by norm_num))

#print axioms rise_modulus
#print axioms witness_uniform

end Gravity.QEI

/-! The critical half power is attained by rays escaping every compact set.
There is uniform longitudinal decay, but not uniform integrability of tails. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

theorem witness_decay (ha : 0 < a) (u v : ℝ) :
    (1+|u|) * |witness a u v| ≤ 2*a := by
  let L := level u v
  have hp := level_pos u v
  have he : (1+|u|) * rise u v ≤ 1 := by
    rw [rise,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (floor_pos u).le)
      (by positivity)) ?_
    have hs := sq_nonneg (|u| * L-1)
    rw [sub_sq,mul_pow,sq_abs] at hs
    change (1+|u|) * L ≤ 1+(1+u^2)*L^2
    linarith only [hs,sq_nonneg (L-1),sq_nonneg L,sq_nonneg (u*L)]
  have hs : (1+|u|) * pulse u ≤ 2 := by
    rcases le_total |u| 1 with h|h
    · exact (mul_le_of_le_one_right (by positivity) (pulse_top u)).trans (by linarith)
    rw [pulse_off h,mul_zero]
    norm_num
  have hi : (1+|u|) * (pulse u * pulse v) ≤ 2 := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (pulse_pos _))
      (pulse_top v)).trans hs
  rw [witness,abs_mul,abs_of_pos ha,mul_left_comm,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ ha.le
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ 1+|u|)).trans ?_
  rw [abs_of_nonneg (rise_pos _ _),abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/1000000)
    (mul_nonneg (pulse_pos _) (pulse_pos _)))]
  linarith only [he,hi]

theorem witness_attains (ha : 0 < a) (hv : v ≠ 0) (hs : |v| ≤ 1/2) :
    (a/2000)*√|v| ≤ |witness a (1/√|v|) v - witness a (1/√|v|) 0| := by
  let h := √|v|
  have hh : 0 < h := by unfold h; positivity
  have he : h^2 = |v| := Real.sq_sqrt (abs_nonneg _)
  have hc : h * |1/h-0| = 1 := by
    rw [sub_zero,abs_of_pos (by positivity),mul_div_cancel₀ _ hh.ne']
  have hl := rise_lower hh (x := 0) (u := 1/h) (v := v)
    (by norm_num) hc.ge (by linarith) he.le (by linarith [abs_nonneg v])
  have hd : h/2000 ≤ rise (1/h) v := by
    refine le_trans ?_ hl
    apply div_le_div_of_nonneg_left hh.le (by positivity)
    linarith
  change _ ≤ |witness a (1/h) v-witness a (1/h) 0|
  refine le_trans ?_ (le_abs_self _)
  rw [witness,witness,pulse_core hs,pulse_zero,rise_center]
  change a/2000*h ≤ _
  linarith only [mul_le_mul_of_nonneg_left hd ha.le]

#print axioms witness_decay
#print axioms witness_attains

end Gravity.QEI
