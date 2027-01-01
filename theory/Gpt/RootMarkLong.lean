import Gpt.RootMarkLength

/-!
The two equality contacts on the direct long test. At length L the
separate one-sided argument covers the corner of the feasible set.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Filter Topology
variable {W : Widths} {v u t z : ℝ}

theorem float_long (ht : W.L ≤ t) (hz : 0 < z) (hu : W.Slopes u)
    (lo : (1-W.e)*t ≤ z) (hi : z ≤ (1+W.e)*t)
    (low : z = (1-W.e)*t → u = v ∧ (W.L < t → u = 1-W.e))
    (high : z = (1+W.e)*t → u = v ∧ (W.L < t → u = 1+W.e)) :
    W.FloatData t z u v := by
  have corner (h : W.L = t) (he : u = v) : W.FloatData t z u v := by
    subst t v
    exact float_at_length hu hz lo hi
  by_cases a : W.L = t ∧ z = (1-W.e)*t
  · exact corner a.1 (low a.2).1
  by_cases b : W.L = t ∧ z = (1+W.e)*t
  · exact corner b.1 (high b.2).1
  have lower : ∀ᶠ q in 𝓝 (0:Shift), W.baseRate q.1*move t q ≤ vary z u v q := by
    rcases lo.eq_or_lt with he|hs
    · have hlt : W.L < t := ht.lt_of_ne (fun h => a ⟨h,he.symm⟩)
      obtain ⟨huv,heq⟩ := low he.symm
      have hm := heq hlt
      filter_upwards [positive_rate (by linarith [hu.1] : 0 < 1-W.e)] with q hq
      rw [hq,← huv,slope_move q _ t z,hm]
      linarith
    exact (around (f:=fun q => W.baseRate q.1*move t q) (g:=vary z u v)
      (by fun_prop) (by fun_prop) (by simpa using hs)).mono fun _ h => h.le
  have upper : ∀ᶠ q in 𝓝 (0:Shift), vary z u v q ≤ (1+W.e)*move t q := by
    rcases hi.eq_or_lt with he|hs
    · have hlt : W.L < t := ht.lt_of_ne (fun h => b ⟨h,he⟩)
      obtain ⟨huv,heq⟩ := high he
      apply Eventually.of_forall
      intro q
      rw [← huv,slope_move q _ t z,heq hlt]
      linarith
    exact (around (f:=vary z u v) (g:=fun q => (1+W.e)*move t q)
      (by fun_prop) (by fun_prop) (by simpa using hs)).mono fun _ h => h.le
  have p := around (f:=fun _ => 0) (g:=move t) continuous_const
    (by fun_prop) (by simpa using W.pos.trans_le ht)
  filter_upwards [p,lower,upper] with q h l k
  exact safe_band h l k

#print axioms float_long
end Gravity.Windows.Widths
