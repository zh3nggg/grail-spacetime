import Gpt.GravityAuditOriginBlendFinite

/-!
A single smooth function for three nested sets of origins. Simultaneous
eventual hits give exact plateaux. Separate eventual hits give a limiting
threshold, and a recurrent miss of a single gate gives a strict deficit.
-/
noncomputable section
namespace Gravity.Origin
open Set Filter Blend
open scoped ContDiff Topology

theorem blend {A B Z : Set ℝ} {E : ℕ → Set ℝ} {fA fZ : ℝ → ℝ}
    {f : ℕ → ℝ → ℝ} {a c : ℝ}
    (hB : B = ⋂ j, E j) (hab : A ⊆ B) (hbz : B ⊆ Z)
    (ga : Gate A fA) (gz : Gate Z fZ) (g : ∀ j, Gate (E j) (f j))
    (sync : ∀ x ∈ A, ∀ᶠ m : ℕ in atTop, ∀ j, f j (center m - x) = 1)
    (ha : 0 < a) (hc : 0 < c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ f t ∧ f t ≤ fZ t) ∧ f 1 = 1 ∧ ∀ x : ℝ,
      (x ∈ A → ∀ᶠ m : ℕ in atTop, (a+c) * f (center m - x) = a+c) ∧
      (x ∈ B → x ∉ A → liminf (fun m => (a+c) * f (center m - x)) atTop = c) ∧
      (x ∉ B → liminf (fun m => (a+c) * f (center m - x)) atTop < c) ∧
      (x ∉ Z → liminf (fun m => (a+c) * f (center m - x)) atTop = 0) := by
  let H := fun t => fZ t * (c * F f t + a * fA t * Q f t)
  have hpos : 0 < a + c := add_pos ha hc
  have smooth : ContDiff ℝ ∞ H :=
    gz.smooth.mul ((contDiff_const.mul (F_smooth g)).add
      ((contDiff_const.mul ga.smooth).mul (Q_smooth g)))
  have hn (t : ℝ) : 0 ≤ H t := mul_nonneg (gz.bounds t).1
    (add_nonneg (mul_nonneg hc.le (F_bounds g t).1)
      (mul_nonneg (mul_nonneg ha.le (ga.bounds t).1) (Q_bounds g t).1))
  have hu (t : ℝ) : H t ≤ fZ t * (a+c) := by
    refine mul_le_mul_of_nonneg_left ?_ (gz.bounds t).1
    rw [add_comm a c]
    exact add_le_add (mul_le_of_le_one_right hc.le (F_bounds g t).2)
      ((mul_le_of_le_one_right (mul_nonneg ha.le (ga.bounds t).1) (Q_bounds g t).2).trans
        (mul_le_of_le_one_right ha.le (ga.bounds t).2))
  have cutoff (t : ℝ) (h : fA t * Q f t = 0) : H t ≤ c * F f t := by
    unfold H
    rw [mul_assoc a, h, mul_zero, add_zero]
    exact mul_le_of_le_one_left (mul_nonneg hc.le (F_bounds g t).1) (gz.bounds t).2
  have full (t : ℝ) (h₁ : fA t = 1) (h₂ : fZ t = 1) (h₃ : ∀ j, f j t = 1) :
      H t = a+c := by
    obtain ⟨hl, hp⟩ := both_full h₃
    simp [H, h₁, h₂, hl, hp, add_comm]
  refine ⟨fun t => H t / (a+c), smooth.div_const _, ?_, ?_, ?_⟩
  · intro t
    exact ⟨div_nonneg (hn t) hpos.le, (div_le_iff₀ hpos).mpr (hu t)⟩
  · change H 1 / (a+c) = 1
    rw [full 1 ga.one gz.one fun j => (g j).one, div_self hpos.ne']
  have hid (t : ℝ) : (a+c) * (H t / (a+c)) = H t := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
  simp only [hid]
  intro x
  let s := fun m => center m - x
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun m => H (s m)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun m => hn (s m))
  have hhi : IsCoboundedUnder (· ≥ ·) atTop (fun m => H (s m)) :=
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun m =>
      (hu (s m)).trans (mul_le_of_le_one_left hpos.le (gz.bounds (s m)).2))).isCoboundedUnder_ge
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    filter_upwards [ga.hit x hx, gz.hit x (hbz (hab hx)), sync x hx]
      with m h₁ h₂ h₃ using full _ h₁ h₂ h₃
  · intro hx hxa
    have hxe : ∀ j, x ∈ E j := mem_iInter.mp (hB ▸ hx)
    have ht : Tendsto (fun m => c * F f (s m)) atTop (𝓝 c) := by
      simpa only [mul_one] using
        (F_tendsto (s := s) g fun j => (g j).hit x (hxe j)).const_mul c
    apply le_antisymm
    · refine liminf_le_of_frequently_le ?_ hlo
      refine (ga.miss x hxa).mono fun m hm => ?_
      exact (cutoff (s m) (by rw [show fA (s m) = 0 from hm, zero_mul])).trans
        (mul_le_of_le_one_right hc.le (F_bounds g _).2)
    · apply le_of_forall_lt_imp_le_of_dense
      intro y hy
      refine le_liminf_of_le hhi ?_
      filter_upwards [gz.hit x (hbz hx), ht.eventually (lt_mem_nhds hy)] with m h₁ h₂
      refine (show y < c * F f (s m) from h₂).le.trans ?_
      change _ ≤ fZ (s m) * (c * F f (s m) + a * fA (s m) * Q f (s m))
      rw [show fZ (s m) = 1 from h₁, one_mul]
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg ha.le (ga.bounds _).1) (Q_bounds g _).1)
  · intro hx
    obtain ⟨j, hj⟩ : ∃ j, x ∉ E j := by
      by_contra! h
      exact hx (hB.symm ▸ mem_iInter.mpr h)
    have ht : ∀ᶠ m in atTop, (j:ℝ) + 1 ≤ s m := by
      obtain ⟨N, hN⟩ := exists_nat_ge ((j:ℝ)+1+x)
      filter_upwards [eventually_ge_atTop N] with m hm
      exact (le_sub_iff_add_le.mpr
        (hN.trans ((Nat.cast_le.mpr hm).trans (center_large m))))
    have hs : c * (1 - weight (j+1)) < c := by
      linarith only [mul_pos hc (weight_pos (j+1))]
    refine lt_of_le_of_lt (liminf_le_of_frequently_le ?_ hlo) hs
    refine ((g j).miss x hj |>.and_eventually ht).mono fun m hm => ?_
    obtain ⟨hl, hp⟩ := both_miss (t := s m) g hm.1 hm.2
    exact (cutoff (s m) (by rw [hp, mul_zero])).trans
      (mul_le_mul_of_nonneg_left hl hc.le)
  · intro hx
    refine le_antisymm (liminf_le_of_frequently_le ?_ hlo)
      (le_liminf_of_le hhi (Eventually.of_forall fun m => hn (s m)))
    refine (gz.miss x hx).mono fun m hm => ?_
    exact (hu (s m)).trans (by rw [show fZ (s m) = 0 from hm, zero_mul])

end Gravity.Origin

#print axioms Gravity.Origin.blend
