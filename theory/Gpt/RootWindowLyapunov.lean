import Gpt.RootWindowBeam
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The scalar Lyapunov constant 4 is classical. Here we use two mean-value
points on the inside of a slab. The resulting maximum principle works
also at equality for a strictly positive continuous coefficient.
-/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set intervalIntegral Filter

variable {a b c u v M : ℝ} {y z q : ℝ → ℝ}

theorem secant_jump (hu : 0 < u) (hv : 0 < v) (hd : 0 < M) :
    4*M ≤ (u+v)*(M/v - (-M)/u) := by
  field_simp
  nlinarith only [mul_nonneg hd.le (sq_nonneg (u-v))]

def Lyapunov (q : ℝ → ℝ) (a b : ℝ) :=
  ∀ p r, a < p → p < r → r < b → (b-a)*(∫ t in p..r,q t) < 4

theorem Lyapunov.minimum (h : Lyapunov q a b) (hab : a < b) (hq : Continuous q)
    (hp : ∀ t, 0 ≤ q t) (hc : 0 ≤ c) (ha : y a = c) (hb : y b = c)
    (hy : ∀ t, HasDerivAt y (z t) t) (hz : ∀ t, HasDerivAt z (-(q t * y t)) t) :
    ∀ x ∈ Icc a b, c ≤ y x := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) cy.continuousOn
  suffices hh : c ≤ y x from fun s hs => hh.trans (hmin hs)
  by_contra! hlt
  have hl : a < x := hx.1.lt_of_ne (fun he => hlt.ne (he ▸ ha))
  have hr : x < b := hx.2.lt_of_ne (fun he => hlt.ne (he.symm ▸ hb))
  obtain ⟨p,hp',ep⟩ := exists_hasDerivAt_eq_slope y z hl cy.continuousOn (fun s _ => hy s)
  obtain ⟨r,hr',er⟩ := exists_hasDerivAt_eq_slope y z hr cy.continuousOn (fun s _ => hy s)
  rw [ha] at ep
  rw [hb] at er
  have huv := hp'.2.trans hr'.1
  let M := c - y x
  have hM : 0 < M := sub_pos.mpr hlt
  have hj : 4*M ≤ (b-a)*(z r-z p) := by
    rw [er,ep,show y x - c = -M by unfold M; ring]
    have he := secant_jump (sub_pos.mpr hl) (sub_pos.mpr hr) hM
    rw [show x-a+(b-x) = b-a by ring] at he
    exact he
  have hc' : Continuous (fun t => -(q t*y t)) := (hq.mul cy).neg
  have bd : z r-z p ≤ (∫ t in p..r, q t)*M := by
    rw [← integral_eq_sub_of_hasDerivAt (fun t _ => hz t) (hc'.intervalIntegrable p r),
      ← intervalIntegral.integral_mul_const]
    apply integral_mono_on huv.le (hc'.intervalIntegrable _ _)
      ((hq.mul continuous_const).intervalIntegrable _ _)
    intro s hs
    have hu : -y s ≤ M := by
      have hh : y x ≤ y s := hmin (Icc_subset_Icc hp'.1.le hr'.2.le hs)
      unfold M
      linarith
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left hu (hp s)
  have he := hj.trans (mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr hab.le))
  rw [← mul_assoc] at he
  exact (mul_lt_mul_of_pos_right (h p r hp'.1 huv hr'.2) hM).not_ge he

theorem of_mass (hab : a < b) (hq : Continuous q) (hp : ∀ t, 0 < q t)
    (hm : (b-a)*(∫ t in a..b,q t) ≤ 4) : Lyapunov q a b := by
  intro p r ha hpr hb
  have hi : 0 < (∫ t in a..p,q t) :=
    integral_pos ha hq.continuousOn (fun t _ => (hp t).le) ⟨a,⟨le_rfl,ha.le⟩,hp a⟩
  have hu : (∫ t in a..r, q t) ≤ (∫ t in a..b, q t) :=
    integral_mono_interval le_rfl (ha.trans hpr).le hb.le (Eventually.of_forall (fun t => (hp t).le))
      (hq.intervalIntegrable a b)
  rw [← integral_add_adjacent_intervals (hq.intervalIntegrable a p)
    (hq.intervalIntegrable p r)] at hu
  exact (mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hab)).trans_le hm

#print axioms Lyapunov.minimum
#print axioms of_mass
end Gravity.Windows
