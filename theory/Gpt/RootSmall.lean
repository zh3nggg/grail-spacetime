import Gpt.RootProfile
import Gpt.RootThin

/-! Scale down a signal. Both the expansion contrast and local variation
are linear in its amplitude, while the accumulated action is quadratic. -/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ContDiff

variable {Γ : ℝ → ℝ → Prop} {B D d m ε : ℝ} {f : ℝ → ℝ}

def attenuate (d : ℝ) (f : ℝ → ℝ) (t : ℝ) := d * f t

theorem Contrast.damp (h : Contrast Γ f B D) (d : ℝ) :
    ContDiff ℝ ∞ (attenuate d f) := contDiff_const.mul h.smooth

theorem Contrast.cost (h : Contrast Γ f B D) (hm : 0 < m)
    {a b : ℝ} (hab : a ≤ b) (d : ℝ) :
    (∫ t in a..b, isoQ m (attenuate d f) t) ≤ d^2/m*B := by
  have he (t : ℝ) : isoQ m (attenuate d f) t = d^2/m * f t ^ 2 := by
    unfold isoQ attenuate
    ring
  simp_rw [he,intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.mass a b hab) (by positivity)

theorem Contrast.local_cost (h : Contrast Γ f B D) (hm : 0 < m) (hd : 0 < d) :
    UnitBudget (fun t => |isoR m (attenuate d f) t|) (d*D+d^2/m*B) := by
  intro a b hab hl
  have ho := shear_free hm (h.damp d)
  have hc := (h.smooth.continuous_deriv (by simp)).abs
  have he : (∫ t in a..b, |isoR m (attenuate d f) t|) ≤
      ∫ t in a..b, d * |deriv f t| + isoQ m (attenuate d f) t := by
    apply intervalIntegral.integral_mono_on hab
      (ho.ric.abs.intervalIntegrable a b)
      (((hc.const_mul d).add ho.bulk).intervalIntegrable a b)
    intro x _
    have ht : deriv (attenuate d f) x = d * deriv f x :=
      (((h.smooth.differentiable (by simp)) x).hasDerivAt.const_mul d).deriv
    rw [isoR,abs_neg,ht]
    exact (abs_add_le _ _).trans_eq (by
      rw [Pi.add_apply,abs_mul,abs_of_pos hd,abs_of_nonneg (ho.nonneg x)])
  rw [intervalIntegral.integral_add ((hc.const_mul d).intervalIntegrable a b)
    (ho.bulk.intervalIntegrable a b),intervalIntegral.integral_const_mul] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (h.motion a b hab hl) hd.le)
    (h.cost hm hab d))

theorem Contrast.mask (h : Contrast Γ f B D) (hm : 0 < m) (hd : 0 < d)
    (hB : d*B < m) : Mask Γ (isoR m (attenuate d f)) := by
  have hk : d^2/m*B < d := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hm]
    nlinarith [mul_lt_mul_of_pos_left hB hd]
  refine ⟨4,d-d^2/m*B,sub_pos.mpr hk,?_⟩
  intro u v huv
  rw [(shear_free hm (h.damp d)).cut_formula]
  have hi : -u ≤ v := by linarith [huv.2.1,huv.2.2]
  refine sub_le_sub ?_ (h.cost hm hi d)
  unfold attenuate
  rw [← mul_sub]
  exact le_mul_of_one_le_right hd.le (h.gap u v huv)

theorem ThinStrip.tiny_mask (hm : 0 < m) (he : 0 < ε) (hs : ThinStrip Γ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      UnitBudget (fun t => |isoR m θ t|) ε ∧ Mask Γ (isoR m θ) := by
  obtain ⟨f,B,D,h⟩ := hs.contrast
  have hB := h.Bnn
  have hD := h.Dnn
  let d := min (m/(B+1)) (ε/(D+1))
  have hd : 0 < d := by unfold d; positivity
  have hb : d*B < m := by
    have hh := (le_div_iff₀ (by linarith : 0 < B+1)).mp
      (show d ≤ m/(B+1) from min_le_left _ _)
    linarith
  have hq : d^2/m*B < d := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hm]
    nlinarith [mul_lt_mul_of_pos_left hb hd]
  have hh := (le_div_iff₀ (by linarith : 0 < D+1)).mp
    (show d ≤ ε/(D+1) from min_le_right _ _)
  refine ⟨attenuate d f,h.damp d,?_,h.mask hm hd hb⟩
  exact fun a b ha hw => (h.local_cost hm hd a b ha hw).trans (by linarith)

#print axioms ThinStrip.tiny_mask
end Gravity
