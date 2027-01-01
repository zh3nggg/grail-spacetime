import Gpt.RootMarkJet

/-!
For a short gap, either there is slack at a linear constraint or the
two slopes reproduce exactly the linear displacement of that face.
The strict saturation constraints absorb a small positive slope floor.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Filter Topology

variable {W : Widths} {v u t z : ℝ}

theorem float_short (ht : 0 < t) (hl : t < W.L) (p : W.Allowed t z)
    (low : z = (1-W.e)*t-2*W.e*W.L → u = 1-W.e ∧ v = 1-W.e)
    (high : z = (1+W.e)*t+2*W.e*W.L → u = 1+W.e ∧ v = 1+W.e) :
    W.FloatData t z u v := by
  obtain ⟨hz,hb,h₁,h₂⟩ := p
  have lower : ∀ᶠ q in 𝓝 (0:Shift),
      W.baseRate q.1*move t q-(1+W.e-W.baseRate q.1)*W.L ≤ vary z u v q := by
    rcases h₁.eq_or_lt with he|hs
    · obtain ⟨rfl,rfl⟩ := low he.symm
      have hm : 0 < 1-W.e := by
        by_contra! h
        linarith [mul_nonpos_of_nonpos_of_nonneg h ht.le,
          mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) W.lo) W.pos.le]
      filter_upwards [positive_rate hm] with q hq
      rw [hq,slope_move q _ t z]
      linarith
    exact (around (f:=fun q => W.baseRate q.1*move t q-(1+W.e-W.baseRate q.1)*W.L)
      (g:=vary z u v) (by fun_prop) (by fun_prop) (by simp;linarith)).mono fun _ h => h.le
  have upper : ∀ᶠ q in 𝓝 (0:Shift),
      vary z u v q ≤ (1+W.e)*move t q+(1+W.e-W.baseRate q.1)*W.L := by
    rcases h₂.eq_or_lt with he|hs
    · obtain ⟨rfl,rfl⟩ := high he
      have hm : 0 < 1-W.e := by
        by_contra! h
        linarith [mul_pos (show 0 < 1+W.e by linarith [W.lo]) ht,
          mul_nonpos_of_nonpos_of_nonneg h W.pos.le]
      filter_upwards [positive_rate hm] with q hq
      rw [hq,slope_move q _ t z]
      linarith
    exact (around (f:=vary z u v)
      (g:=fun q => (1+W.e)*move t q+(1+W.e-W.baseRate q.1)*W.L)
      (by fun_prop) (by fun_prop) (by simp;linarith)).mono fun _ h => h.le
  have hf := around (f:=fun q => q.1*move t q) (g:=vary z u v)
    (by fun_prop) (by fun_prop) (by simpa using hz)
  have hc := around (f:=vary z u v) (g:=fun q => (1+W.e)*W.L-q.1*(W.L-move t q))
    (by fun_prop) (by fun_prop) (by simpa using hb)
  have hp := around (f:=fun _ => 0) (g:=move t) continuous_const (by fun_prop) (by simpa using ht)
  have hs := around (f:=move t) (g:=fun _ => W.L) (by fun_prop) continuous_const (by simpa using hl)
  filter_upwards [hp,hs,hf,hc,lower,upper] with q a b f c l h
  exact safe_short a b f.le c.le l h

#print axioms float_short
end Gravity.Windows.Widths
