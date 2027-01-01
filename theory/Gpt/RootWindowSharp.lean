import Gpt.RootWindowWidths

/-!
Two widths are extremal. For 0 < t < L the exact upper and lower bounds
on moving t-windows already follow from L and L+t. Additional widths
of any size ≥ L cannot further improve either bound.
-/
noncomputable section
namespace Gravity.Windows.Widths
open MeasureTheory Filter Set Topology

variable {W : Widths} {s t c : ℝ} {f : ℝ → ℝ}

def leftPrice (W : Widths) (s : ℝ) :=
  min ((1+W.e)*W.L) ((1+W.e)*s + 2*W.e*W.L)

def reversePrice (W : Widths) (s : ℝ) :=
  min 0 ((1-W.e)*s + 2*W.e*W.L)

theorem left_floor (W : Widths) (hs : 0 < s) :
    W.leftPrice s ≤ envelope W.tests s := by
  refine le_envelope ?_
  intro a b ha hw
  obtain ⟨P,N,hp,hn,rfl,rfl⟩ := totals hw
  have hn₀ : 0 ≤ N := hn.elim (fun h => h.ge) (fun h => W.pos.le.trans h)
  have hp' : W.L ≤ P := hp.resolve_left (by linarith)
  have h₁ : 0 ≤ 1+W.e := by linarith [W.lo]
  unfold leftPrice
  rcases hn with rfl|hn
  · exact (min_le_left _ _).trans (by linarith [mul_le_mul_of_nonneg_left hp' h₁])
  · apply (min_le_right _ _).trans
    linarith [mul_le_mul_of_nonneg_left ha h₁,mul_le_mul_of_nonneg_left hn W.lo]

theorem reverse_floor (W : Widths) (hs : -W.L < s) :
    W.reversePrice s ≤ envelope W.tests s := by
  refine le_envelope ?_
  intro a b ha hw
  obtain ⟨P,N,hp,hn,rfl,rfl⟩ := totals hw
  unfold reversePrice
  rcases hp with rfl|hp
  · have eq : N = 0 := hn.resolve_right (by linarith)
    rw [eq,mul_zero,mul_zero,sub_zero]
    exact min_le_left _ _
  · apply (min_le_right _ _).trans
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr W.hi),mul_le_mul_of_nonneg_left hp W.lo]

lemma via_left {b : ℝ} (hb : b < t) (h : Controls W.tests t c) (F : ℝ → ℝ)
    (hc : Continuous F) (hp : ∀ s, b < s → F s ≤ envelope W.tests s) :
    F t ≤ c := by
  have ht : Tendsto F (𝓝[<] t) (𝓝 (F t)) := hc.continuousWithinAt
  refine le_of_tendsto ht ?_
  have hi : ∀ᶠ s in 𝓝[<] t, b < s :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)
  exact (hi.and eventually_mem_nhdsWithin).mono fun s he =>
    (hp s he.1).trans ((sharp_continuous _ _ _).mp h _ he.2)

theorem forward_iff (ht : 0 < t) (hs : t ≤ W.L) (hm : W.L+t ∈ W.S) :
    Controls W.tests t c ↔ W.leftPrice t ≤ c := by
  constructor
  · intro h
    exact via_left ht h W.leftPrice (by unfold leftPrice; fun_prop) (fun _ => W.left_floor)
  · intro h
    rw [sharp_continuous]
    intro s he
    apply le_trans _ h
    refine le_min (envelope_le (one_up W.first) (he.le.trans hs)) ?_
    have w := (one_up hm).add (minus W.first)
    have b := envelope_le w (show s ≤ W.L+t + -W.L by linarith)
    linarith

theorem reverse_iff (hs : t < W.L) (hm : W.L+t ∈ W.S) :
    Controls W.tests (-t) c ↔ W.reversePrice (-t) ≤ c := by
  constructor
  · intro h
    exact via_left (neg_lt_neg hs) h W.reversePrice (by unfold reversePrice; fun_prop)
      (fun _ => W.reverse_floor)
  · intro h
    rw [sharp_continuous]
    intro s he
    apply le_trans _ h
    have wt : 0 ≤ t := by linarith [W.least hm]
    refine le_min (envelope_le Walk.start (by linarith)) ?_
    have w := (one_up W.first).add (minus hm)
    have b := envelope_le w (show s ≤ W.L + -(W.L+t) by linarith)
    linarith

theorem two_windows (ht : 0 < t) (hs : t < W.L) (hm : W.L+t ∈ W.S) (lo hi : ℝ) :
    (∀ f, W.Reads f → ∀ x, lo ≤ (∫ y in x..x+t,f y) ∧ (∫ y in x..x+t,f y) ≤ hi) ↔
      lo ≤ max 0 ((1-W.e)*t-2*W.e*W.L) ∧
        min ((1+W.e)*W.L) ((1+W.e)*t+2*W.e*W.L) ≤ hi := by
  have hneg : W.reversePrice (-t) = -max 0 ((1-W.e)*t-2*W.e*W.L) := by
    unfold reversePrice
    simp only [min_def,max_def]
    split_ifs <;> linarith
  change _ ↔ _ ∧ W.leftPrice t ≤ hi
  rw [← forward_iff ht hs.le hm,← neg_le_neg_iff,← hneg,← reverse_iff hs hm]
  constructor
  · intro h
    refine ⟨fun f hf x => ?_,fun f hf x => (h f (reads_iff.mpr hf) x).2⟩
    have h₁ := (h f (reads_iff.mpr hf) (x + -t)).1
    rw [show x + -t + t = x by ring,intervalIntegral.integral_symm] at h₁
    linarith
  · rintro ⟨l,u⟩ f hf x
    have h₁ := l f (reads_iff.mp hf) (x+t)
    rw [add_neg_cancel_right,intervalIntegral.integral_symm] at h₁
    exact ⟨by linarith,u f (reads_iff.mp hf) x⟩

#print axioms forward_iff
#print axioms reverse_iff
#print axioms two_windows
end Gravity.Windows.Widths
