import Gpt.GravityOptical

/-!
The split is chosen from the primitive of the measured Ricci contraction.
No optical field, limit or measurability of the pair relation is used.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory

def leftPrim (R : ℝ → ℝ) (u : ℝ) : ℝ := cut R u 0
def rightPrim (R : ℝ → ℝ) (v : ℝ) : ℝ := cut R 0 v

def layer (F : ℝ → ℝ) (a c : ℝ) : Set ℝ := Ici a ∩ {t | c ≤ F t}

def Ample (F : ℝ → ℝ) (a k c : ℝ) : Prop :=
  ∃ L, a ≤ L ∧ ENNReal.ofReal k < volume (layer F a c ∩ Icc a L)

variable {F G R : ℝ → ℝ} {a b k c : ℝ} {Γ : ℝ → ℝ → Prop}

theorem finite_layer (h : ¬ Ample F a k c) : volume (layer F a c) ≤ ENNReal.ofReal k := by
  let S (L : ℝ) := layer F a c ∩ Icc a L
  have hs : Monotone S := fun _ _ e => inter_subset_inter_right _ (Icc_subset_Icc_right e)
  have he : (⋃ L, S L) = layer F a c :=
    Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
      (fun x hx => mem_iUnion.mpr ⟨x, hx, hx.1, le_rfl⟩)
  rw [← he, hs.measure_iUnion]
  refine iSup_le fun L => ?_
  by_cases hL : a ≤ L
  · exact le_of_not_gt (fun e => h ⟨L, hL, e⟩)
  · simp [S, Icc_eq_empty_of_lt (lt_of_not_ge hL)]

theorem some_ample (hf : Continuous F) (a k : ℝ) (hk : 0 < k) :
    ∃ c, Ample F a k c := by
  have he : a ≤ a+k+1 := by linarith
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr he) hf.continuousOn
  refine ⟨F z, a+k+1, he, ?_⟩
  have hs : Icc a (a+k+1) ⊆ layer F a (F z) ∩ Icc a (a+k+1) :=
    fun t ht => ⟨⟨ht.1, hz ht⟩, ht⟩
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Real.volume_Icc]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

theorem Ample.mono (h : Ample F a k c) (hb : b ≤ c) : Ample F a k b := by
  obtain ⟨L, hl, hh⟩ := h
  exact ⟨L, hl, lt_of_lt_of_le hh
    (measure_mono fun _ hx => ⟨⟨hx.1.1, le_trans hb hx.1.2⟩, hx.2⟩)⟩

theorem ample_dichotomy (hΓ : ¬ ClosedStrip (Tail Γ a)) (hf : Continuous F)
    (hg : Continuous G) (hh : ∀ u v, Tail Γ a u v → b ≤ F u + G v) (k c : ℝ) :
    Ample F a k c ∨ Ample G a k (b-c) := by
  by_contra! h
  refine hΓ ⟨layer F a c, layer G a (b-c),
    isClosed_Ici.inter (isClosed_le continuous_const hf),
    isClosed_Ici.inter (isClosed_le continuous_const hg),
    (lt_of_le_of_lt (finite_layer h.1) ENNReal.ofReal_lt_top).ne,
    (lt_of_le_of_lt (finite_layer h.2) ENNReal.ofReal_lt_top).ne, ?_⟩
  intro u v huv
  by_cases hu : c ≤ F u
  · exact Or.inl ⟨huv.2.1, hu⟩
  · exact Or.inr ⟨huv.2.2, show b-c ≤ G v by linarith [hh u v huv]⟩

/-- A nonzero tolerance permits a finite walk between the two threshold regimes. -/
theorem ample_pair (hΓ : ¬ ClosedStrip (Tail Γ a)) (hf : Continuous F)
    (hg : Continuous G) (hh : ∀ u v, Tail Γ a u v → b ≤ F u + G v)
    (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y, b - ε ≤ x+y ∧ Ample F a k x ∧ Ample G a k y := by
  obtain ⟨p, hp⟩ := some_ample hf a k hk
  obtain ⟨q, hq⟩ := some_ample hg a k hk
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-p-q)/ε)
  have he := (div_lt_iff₀ hε).mp hn
  by_contra h
  have hi : ∀ i : ℕ, Ample F a k (p+i*ε) := by
    intro i
    induction i with
    | zero => simpa
    | succ i ih =>
      apply (ample_dichotomy hΓ hf hg hh k _).resolve_right
      intro hx
      exact h ⟨_, _, by push_cast; linarith, ih, hx⟩
  exact h ⟨_, _, by linarith, hi n, hq⟩

theorem split_prim (hR : Continuous R) (u v : ℝ) :
    leftPrim R u + rightPrim R v = cut R u v := by
  simpa only [leftPrim, rightPrim, cut, neg_zero] using
    (intervalIntegral.integral_add_adjacent_intervals
      (hR.intervalIntegrable (-u) 0 (μ := volume)) (hR.intervalIntegrable 0 v))

theorem rightPrim_cont (hR : Continuous R) : Continuous (rightPrim R) := by
  unfold rightPrim cut
  rw [neg_zero]
  exact primitive_cont hR 0

theorem leftPrim_cont (hR : Continuous R) : Continuous (leftPrim R) := by
  have he : leftPrim R = fun t => -rightPrim R (-t) := by
    funext t
    simp only [rightPrim, leftPrim, cut, neg_zero]
    rw [intervalIntegral.integral_symm]
  rw [he]
  exact ((rightPrim_cont hR).comp continuous_neg).neg

end Gravity
