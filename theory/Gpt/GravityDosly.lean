import Gpt.GravitySpectralFocus
import Gpt.GravitySpectrum
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-!
Comparison to Došlý, Math. Slovaca 40 (1990), pp. 88, 94–96,
system (4.1) and the displayed conjecture. The independent left
and right limits use the product filter, and the liminf lives in
the extended reals. The conclusion includes a common target window.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n}

theorem mCut_hermitian (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (u v : ℝ) :
    (mCut D u v).IsHermitian := by
  have he := (flipLinear n).toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (hD.intervalIntegrable (-u) v)
  change (∫ s in -u..v, (D s)ᵀ) = (∫ s in -u..v, D s)ᵀ at he
  have hh : (∫ s in -u..v, D s)ᵀ = (∫ s in -u..v, D s) := by
    rw [← he]
    exact intervalIntegral.integral_congr (fun t _ => (hs t).eq)
  change (∫ s in -u..v, D s)ᴴ = _
  simpa [mCut] using hh

def twoEnded (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) : EReal :=
  liminf (fun p : ℝ × ℝ => (largest hn (mCut_hermitian hD hs (-p.1) p.2) : EReal))
    (atBot ×ˢ atTop)

theorem independent_no_strip (r : ℝ) : ¬ ClosedStrip (Tail (fun _ _ => True) r) := by
  rintro ⟨A, B, _, _, hA, hB, hh⟩
  have ha : ¬ Ici r ⊆ A := fun he => hA (top_unique (Real.volume_Ici ▸ measure_mono he))
  have hb : ¬ Ici r ⊆ B := fun he => hB (top_unique (Real.volume_Ici ▸ measure_mono he))
  obtain ⟨x, hx, hx'⟩ := not_subset.mp ha
  obtain ⟨y, hy, hy'⟩ := not_subset.mp hb
  exact (not_or.mpr ⟨hx', hy'⟩) (hh x y ⟨trivial, hx, hy⟩)

theorem spectral_eventually_iff (hn : 0 < n) (hD : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (c : ℝ) :
    (∀ᶠ p : ℝ × ℝ in atBot ×ˢ atTop,
      (c : EReal) ≤ largest hn (mCut_hermitian hD hs (-p.1) p.2)) ↔
      ∃ r : ℝ, ∀ u v, Tail (fun _ _ => True) r u v → MatrixHigh c (mCut D u v) := by
  rw [eventually_prod_iff]
  constructor
  · rintro ⟨pa, ha, pb, hb, hh⟩
    obtain ⟨u, hu⟩ := eventually_atBot.mp ha
    obtain ⟨v, hv⟩ := eventually_atTop.mp hb
    refine ⟨max (-u) v, ?_⟩
    rintro x y ⟨_, hx, hy⟩
    have h₁ : -u ≤ x := (le_max_left _ _).trans hx
    have h₂ : v ≤ y := (le_max_right _ _).trans hy
    have he := hh (hu (-x) (by linarith)) (hv y h₂)
    simp only [neg_neg, EReal.coe_le_coe_iff] at he
    exact (matrixHigh_iff_largest hn (mCut_hermitian hD hs x y)).mpr he
  · rintro ⟨r, hr⟩
    refine ⟨_, eventually_le_atBot (-r), _, eventually_ge_atTop r, ?_⟩
    intro x hx y hy
    apply EReal.coe_le_coe
    exact (matrixHigh_iff_largest hn (mCut_hermitian hD hs (-x) y)).mp
      (hr _ _ ⟨trivial, by linarith, hy⟩)

theorem twoEnded_pos_iff (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    0 < twoEnded hn hD hs ↔ SpectralPositive (fun _ _ => True) D := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := EReal.exists_between_coe_real h
    obtain ⟨r, hr⟩ := (spectral_eventually_iff hn hD hs c).mp
      ((eventually_lt_of_lt_liminf he).mono fun _ hz => hz.le)
    exact ⟨r, c, EReal.coe_pos.mp hc, hr⟩
  · rintro ⟨r, c, hc, he⟩
    exact (EReal.coe_pos.mpr hc).trans_le (le_liminf_of_le
      (h := (spectral_eventually_iff hn hD hs c).mpr ⟨r, he⟩))

theorem twoEnded_nonneg_iff (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    0 ≤ twoEnded hn hD hs ↔ SpectralWeak (fun _ _ => True) D := by
  constructor
  · intro h ε hε
    have he : ((-ε:ℝ) : EReal) < twoEnded hn hD hs := lt_of_lt_of_le (by simpa) h
    exact (spectral_eventually_iff hn hD hs _).mp
      ((eventually_lt_of_lt_liminf he).mono fun _ hz => hz.le)
  · intro h
    by_contra! hne
    obtain ⟨c, hc, he⟩ := EReal.exists_between_coe_real hne
    have hn' : 0 < -c := by simpa using he
    have hh := h (-c) hn'
    simp only [neg_neg] at hh
    exact hc.not_ge (le_liminf_of_le (h := (spectral_eventually_iff hn hD hs c).mpr hh))

theorem dosly_window (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : 0 < twoEnded hn hD hs) : Target D :=
  spectral_positive_focus independent_no_strip hD hs ((twoEnded_pos_iff hn hD hs).mp h)

theorem dosly_conjugate (hn : 0 < n) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : 0 < twoEnded hn hD hs) : ∃ a b, Conjugate D a b := by
  obtain ⟨L, _, ht⟩ := dosly_window hn hD hs h
  obtain ⟨t, _, he⟩ := ht (-L-1) (by linarith)
  exact ⟨_, t, he⟩

end Gravity.Parallel
