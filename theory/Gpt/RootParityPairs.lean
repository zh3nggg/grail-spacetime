import Gpt.RootParityPairsBase

/-!
Contacts between each interior pin and the integer chain. Only the two
outer contacts prescribe a slope. The test for the pins against one
another works in both orders, including the reversed order for k = 2.
-/
noncomputable section
namespace Gravity.Windows.Widths.ParityLower

variable {W : Widths} {t d u v : ℝ}

private abbrev Fits (W : Widths) (t d u v : ℝ) :=
  W.Contacts (W.L*t) (W.L*(t + W.e*d)) u v

private theorem short (lo : 0 < W.e) (ht : t < 1)
    (l : -t-2 < d) (r : d < t+2) (p : 0 < t+W.e*d)
    (q : t+W.e*d < 1+W.e) : Fits W t d u v := by
  have hn := not_le.mpr (show W.L*t < W.L by
    simpa using mul_lt_mul_of_pos_left ht W.pos)
  have hz := mul_pos W.pos p
  have hm : W.L*(t+W.e*d) < (1+W.e)*W.L := by
    rw [mul_comm (1+W.e)]
    exact mul_lt_mul_of_pos_left q W.pos
  have hl : (1-W.e)*(W.L*t)-2*W.e*W.L < W.L*(t+W.e*d) := by
    linarith only [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left l lo) W.pos]
  have hr : W.L*(t+W.e*d) < (1+W.e)*(W.L*t)+2*W.e*W.L := by
    linarith only [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left r lo) W.pos]
  exact ⟨hz,fun _ => ⟨hz,hm,hl.le,hr.le⟩,fun _ e => (hl.ne e.symm).elim,
    fun _ e => (hr.ne e).elim,fun h => (hn h).elim,fun h => (hn h).elim,
    fun h => (hn h).elim⟩

private theorem long (lo : 0 < W.e) (hi : W.e < 1)
    (ht : 1 ≤ t) (l : -t ≤ d) (r : d ≤ t)
    (neg : d = -t → u = 1-W.e ∧ v = 1-W.e)
    (pos : d = t → u = 1+W.e ∧ v = 1+W.e) : Fits W t d u v := by
  let f (z : ℝ) := W.L * (t + W.e*z)
  have hm : StrictMono f := fun _ _ h => mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_left h lo) _) W.pos
  have lm : f (-t) = (1-W.e)*(W.L*t) := by unfold f; ring
  have lp : f t = (1+W.e)*(W.L*t) := by unfold f; ring
  have hL : W.L ≤ W.L*t := le_mul_of_one_le_right W.pos.le ht
  have hl := hm.monotone l
  rw [lm] at hl
  have hp := lt_of_lt_of_le (mul_pos (sub_pos.mpr hi) (W.pos.trans_le hL)) hl
  have hn := not_lt.mpr hL
  refine ⟨hp, fun h => (hn h).elim, fun h => (hn h).elim, fun h => (hn h).elim,
    fun _ => ⟨hl, (hm.monotone r).trans_eq lp⟩, fun _ e => ?_, fun _ e => ?_⟩
  · obtain ⟨hu,hv⟩ := neg (hm.injective (e.trans lm.symm))
    exact ⟨hu.trans hv.symm,fun _ => hu⟩
  obtain ⟨hu,hv⟩ := pos (hm.injective (e.trans lp.symm))
  exact ⟨hu.trans hv.symm,fun _ => hu⟩

private theorem inner (lo : 0 < W.e) (hi : W.e < 1)
    (ht : 0 < t) (hs : t < 1) (l : -t ≤ d) (r : d ≤ t) :
    Fits W t d u v := by
  refine short lo hs (by linarith) (by linarith) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left l lo.le, mul_pos ht (sub_pos.mpr hi)]
  linarith only [mul_le_mul_of_nonneg_left r lo.le, hs,
    mul_lt_mul_of_pos_left hs lo]

private theorem strict (lo : 0 < W.e) (hi : W.e < 1)
    (ht : 0 < t) (l : -t < d) (r : d < t) : Fits W t d u v := by
  rcases lt_or_ge t 1 with h|h
  · exact inner lo hi ht h l.le r.le
  exact long lo hi h l.le r.le (fun e => (l.ne e.symm).elim) (fun e => (r.ne e).elim)

private theorem side (lo : 0 < W.e) (hi : W.e < 1)
    (ht : t = 1-eps W) (l : -1-eps W ≤ d) (r : d ≤ 1+eps W) :
    Fits W t d u v := by
  have ep : 0 < eps W := by unfold eps; linarith
  have es : eps W < 1/4 := by unfold eps; linarith
  refine short lo (by linarith) (by linarith) (by linarith) ?_ ?_
  · have eq : 8 * eps W = 1-W.e := by unfold eps; ring
    linarith only [ht,eq,ep,mul_lt_mul_of_pos_left hi ep,mul_le_mul_of_nonneg_left l lo.le]
  linarith only [ht,mul_lt_mul_of_pos_left hi ep,mul_le_mul_of_nonneg_left r lo.le]

theorem with_z (lo : 0 < W.e) (hi : W.e < 1) (i : ℕ) (u v : ℝ)
    (pin : i = 0 → u = 1+W.e ∧ v = 1+W.e) :
    Edge W i ((i%2:ℕ):ℝ) (1+eps W) (1+eps W) u v := by
  have ep : 0 < eps W := by unfold eps; linarith
  have es : eps W < 1/4 := by unfold eps; linarith
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega with h|h|h|h
  · have xi : (i:ℝ) = 0 := by exact_mod_cast h
    have yi : ((i%2:ℕ):ℝ) = 0 := by exact_mod_cast (show i%2 = 0 by omega)
    refine ⟨fun _ => ?_,fun h' => by exfalso; linarith⟩
    exact long lo hi (by linarith) (by linarith) (by linarith)
      (fun e => by exfalso; linarith) (fun _ => (pin h).symm)
  · have xi : (i:ℝ) = 1 := by exact_mod_cast h
    have yi : ((i%2:ℕ):ℝ) = 1 := by exact_mod_cast (show i%2 = 1 by omega)
    refine ⟨fun _ => ?_,fun h' => by exfalso; linarith⟩
    exact inner lo hi (by linarith) (by linarith) (by linarith) (by linarith)
  · have xi : (i:ℝ) = 2 := by exact_mod_cast h
    have yi : ((i%2:ℕ):ℝ) = 0 := by exact_mod_cast (show i%2 = 0 by omega)
    refine ⟨fun h' => by exfalso; linarith,fun _ => ?_⟩
    exact side lo hi (by linarith) (by linarith) (by linarith)
  have xi : 3 ≤ (i:ℝ) := by exact_mod_cast h
  have yi : ((i%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show i%2 ≤ 1 by omega)
  have yl : 0 ≤ ((i%2:ℕ):ℝ) := Nat.cast_nonneg _
  refine ⟨fun h' => by exfalso; linarith,fun _ => ?_⟩
  exact strict lo hi (by linarith) (by linarith) (by linarith)

theorem with_w (lo : 0 < W.e) (hi : W.e < 1) {k : ℕ} (he : k%2=0)
    {i : ℕ} (h : i ≤ k) (u v : ℝ)
    (pin : i = k → u = 1-W.e ∧ v = 1-W.e) :
    Edge W i ((i%2:ℕ):ℝ) ((k:ℝ)-1-eps W) (1+eps W) u v := by
  have ep : 0 < eps W := by unfold eps; linarith
  have es : eps W < 1/4 := by unfold eps; linarith
  rcases show i = k ∨ i+1 = k ∨ i+2 = k ∨ i+3 ≤ k by omega with h'|h'|h'|h'
  · have xi : (i:ℝ) = k := by exact_mod_cast h'
    have yi : ((i%2:ℕ):ℝ) = 0 := by exact_mod_cast (show i%2 = 0 by omega)
    refine ⟨fun h'' => by exfalso; linarith,fun _ => ?_⟩
    exact long lo hi (by linarith) (by linarith) (by linarith)
      (fun _ => pin h') (fun e => by exfalso; linarith)
  · have xi : (i:ℝ)+1 = k := by exact_mod_cast h'
    have yi : ((i%2:ℕ):ℝ) = 1 := by exact_mod_cast (show i%2 = 1 by omega)
    refine ⟨fun h'' => by exfalso; linarith,fun _ => ?_⟩
    exact inner lo hi (by linarith) (by linarith) (by linarith) (by linarith)
  · have xi : (i:ℝ)+2 = k := by exact_mod_cast h'
    have yi : ((i%2:ℕ):ℝ) = 0 := by exact_mod_cast (show i%2 = 0 by omega)
    refine ⟨fun _ => ?_,fun h'' => by exfalso; linarith⟩
    exact side lo hi (by linarith) (by linarith) (by linarith)
  have xi : (i:ℝ)+3 ≤ k := by exact_mod_cast h'
  have yi : ((i%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show i%2 ≤ 1 by omega)
  have yl : 0 ≤ ((i%2:ℕ):ℝ) := Nat.cast_nonneg _
  refine ⟨fun _ => ?_,fun h'' => by exfalso; linarith⟩
  exact strict lo hi (by linarith) (by linarith) (by linarith)

theorem z_w (lo : 0 < W.e) (hi : W.e < 1) (k : ℕ) (u v : ℝ) :
    Edge W (1+eps W) (1+eps W) ((k:ℝ)-1-eps W) (1+eps W) u v := by
  constructor <;> intro h <;> exact strict lo hi (sub_pos.mpr h) (by linarith) (by linarith)

#print axioms with_z
#print axioms with_w
#print axioms z_w

end Gravity.Windows.Widths.ParityLower
