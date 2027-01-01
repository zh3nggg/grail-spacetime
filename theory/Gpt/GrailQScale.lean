import Gpt.GrailQRise

/-! At a putative negative point choose the side on which |v| increases.
There are two disjoint sample intervals at the one relevant scale. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}

def rate (b r x : ℝ) := max r (√|b+r^3*x|)

lemma rate_pos (hr : 0 < r) (b x : ℝ) : 0 < rate b r x :=
  hr.trans_le (le_max_left _ _)

lemma rate_bound (hv : |b+r^3*x| ≤ 1) :
    (rate b r x)^2 ≤ r^2+1 := by
  rcases le_total r (√|b+r^3*x|) with h|h
  · rw [rate,max_eq_right h,Real.sq_sqrt (abs_nonneg _)]
    exact hv.trans (le_add_of_nonneg_left (sq_nonneg _))
  · rw [rate,max_eq_left h]
    linarith

lemma slope_window (hr : 0 < r) (hdef : h = rate b r x)
    (hu : 1/h ≤ |u-x|) (hu' : |u-x| ≤ 4/h)
    (he : |b+r^3*u| = |b+r^3*x| + r^3*|u-x|) :
    h^2 ≤ |b+r^3*u| ∧ |b+r^3*u| ≤ 5*h^2 := by
  have hh : 0 < h := (rate_pos hr b x).trans_eq hdef.symm
  have hrh : r ≤ h := (le_max_left _ _).trans_eq hdef.symm
  have hv : |b+r^3*x| ≤ h^2 := (Real.sqrt_le_iff.mp
    (show √|b+r^3*x| ≤ h from (le_max_right _ _).trans_eq hdef.symm)).2
  rw [he]
  constructor
  · rcases le_total r (√|b+r^3*x|) with ha|ha
    · have hq : h^2 = |b+r^3*x| := by rw [hdef,rate,max_eq_right ha,Real.sq_sqrt (abs_nonneg _)]
      rw [hq]
      exact le_add_of_nonneg_right (by positivity)
    · have hq : h = r := by rw [hdef,rate,max_eq_left ha]
      have ht := (div_le_iff₀ hh).mp hu
      rw [hq] at ht ⊢
      linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg r),abs_nonneg (b+r^3*x)]
  · have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrh 3) (abs_nonneg (u-x))
    have ht := (le_div_iff₀ hh).mp hu'
    linarith only [hv,hs,mul_le_mul_of_nonneg_left ht (sq_nonneg h)]

def pool (b r : ℝ) (g : ℝ → ℝ) := sample rise b (r^3) g

lemma pool_nonneg (b r : ℝ) (g : ℝ → ℝ) : 0 ≤ pool b r g :=
  integral_nonneg (fun _ => mul_nonneg (rise_pos _ _) (sq_nonneg _))

lemma point_in_window (hg : Test g) (hr : 0 < r) (hx : |x| ≤ 1)
    (hdef : h = rate b r x)
    (ha : z-y = 1/h)
    (hu : ∀ t ∈ Icc y z, 1/h ≤ |t-x| ∧ |t-x| ≤ 4/h ∧
      |b+r^3*t| = |b+r^3*x| + r^3 * |t-x|) :
    ∃ t ∈ Icc y z, (g t)^2 ≤ 1000*(1+h^2)*pool b r g := by
  have hh : 0 < h := (rate_pos hr b x).trans_eq hdef.symm
  have hc : y ≤ z := sub_nonneg.mp (le_of_lt (by positivity : 0 < 1/h) |>.trans_eq ha.symm)
  have hl (t) (ht : t ∈ Icc y z) :
      h/(1000*(1+h^2)) ≤ rise t (b+r^3*t) := by
    obtain ⟨hl,hu',he⟩ := hu t ht
    obtain ⟨hp,hq⟩ := slope_window hr hdef hl hu' he
    exact rise_lower hh hx (by rw [mul_comm]; exact (div_le_iff₀ hh).mp hl)
      (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hu') hp hq
  obtain ⟨t,ht,he⟩ := small_point hg (rise_cont b (r^3)) (fun _ => rise_pos _ _) hc hl
  refine ⟨t,ht,?_⟩
  rw [ha] at he
  apply (div_le_iff₀' (by positivity : (0:ℝ) < 1000*(1+h^2))).mp
  exact le_trans (le_of_eq (by field_simp)) he

lemma points (hg : Test g) (hr : 0 < r) (hx : |x| ≤ 1)
    (hdef : h = rate b r x) :
    ∃ y z, |y-x| ≤ 4/h ∧ |z-x| ≤ 4/h ∧ 1/h ≤ |z-y| ∧
      (g y)^2 ≤ 1000*(1+h^2)*pool b r g ∧
      (g z)^2 ≤ 1000*(1+h^2)*pool b r g := by
  have hh : 0 < h := (rate_pos hr b x).trans_eq hdef.symm
  have h1 : (0:ℝ) < 1/h := by positivity
  have h2 : 2/h = 2*(1/h) := by ring
  have h3 : 3/h = 3*(1/h) := by ring
  have h4 : 4/h = 4*(1/h) := by ring
  rcases le_total 0 (b+r^3*x) with hs|hs
  · have he (t : ℝ) (ht : x + 1/h ≤ t) (ht' : t ≤ x + 4/h) :
        1/h ≤ |t-x| ∧ |t-x| ≤ 4/h ∧ |b+r^3*t| = |b+r^3*x|+r^3 * |t-x| := by
      have ht0 : x ≤ t := by linarith
      have hj : 0 ≤ b+r^3*t := hs.trans (by gcongr)
      rw [abs_of_nonneg hj,abs_of_nonneg hs,abs_of_nonneg (sub_nonneg.mpr ht0)]
      exact ⟨by linarith,by linarith,by ring⟩
    obtain ⟨y,hy,hy'⟩ := point_in_window (y := x+1/h) (z := x+2/h) hg hr hx hdef
      (by ring) (fun t ht => he t ht.1 (by linarith [ht.2]))
    obtain ⟨z,hz,hz'⟩ := point_in_window (y := x+3/h) (z := x+4/h) hg hr hx hdef
      (by ring) (fun t ht => he t (by linarith [ht.1]) ht.2)
    exact ⟨y,z,(he y hy.1 (by linarith [hy.2])).2.1,(he z (by linarith [hz.1]) hz.2).2.1,
      le_trans (by linarith [hy.2,hz.1]) (le_abs_self _),hy',hz'⟩
  · have he (t : ℝ) (ht : x - 4/h ≤ t) (ht' : t ≤ x - 1/h) :
        1/h ≤ |t-x| ∧ |t-x| ≤ 4/h ∧ |b+r^3*t| = |b+r^3*x|+r^3 * |t-x| := by
      have ht0 : t ≤ x := by linarith
      have hj : b+r^3*t ≤ 0 := le_trans (by gcongr) hs
      rw [abs_of_nonpos hj,abs_of_nonpos hs,abs_of_nonpos (sub_nonpos.mpr ht0)]
      exact ⟨by linarith,by linarith,by ring⟩
    obtain ⟨y,hy,hy'⟩ := point_in_window (y := x-2/h) (z := x-1/h) hg hr hx hdef
      (by ring) (fun t ht => he t (by linarith [ht.1]) ht.2)
    obtain ⟨z,hz,hz'⟩ := point_in_window (y := x-4/h) (z := x-3/h) hg hr hx hdef
      (by ring) (fun t ht => he t ht.1 (by linarith [ht.2]))
    exact ⟨y,z,(he y (by linarith [hy.1]) hy.2).2.1,(he z hz.1 (by linarith [hz.2])).2.1,
      le_trans (by linarith [hy.1,hz.2]) (neg_le_abs _),hy',hz'⟩

#print axioms points

end Gravity.QEI
