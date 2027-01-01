import Gpt.RootIntegrability

/-!
Windows of summable total length with a uniform bound on the number
of windows in each unit cell. Degenerate windows are allowed.
-/

noncomputable section
namespace Gravity
open MeasureTheory Set

structure Grid (K : ℕ) where
  left : ℕ → Fin K → ℝ
  right : ℕ → Fin K → ℝ
  lower : ∀ (n : ℕ) j, (n:ℝ) ≤ left n j
  order : ∀ n j, left n j ≤ right n j
  upper : ∀ n j, right n j ≤ (n:ℝ)+1
  small : ∀ j, Summable (fun n => right n j - left n j)

def Grid.hits {K : ℕ} (g : Grid K) (x : ℝ) : Prop :=
  ∃ (n : ℕ) (j : Fin K), x ∈ Icc (g.left n j) (g.right n j)

def ThinStrip (Γ : ℝ → ℝ → Prop) : Prop :=
  ∃ (K J : ℕ) (g : Grid K) (h : Grid J), ∀ u v, Γ u v → g.hits u ∨ h.hits v

lemma grid_sum {A : Set ℝ} (hA : volume A ≠ ⊤)
    (l r : ℕ → ℝ) (hl : ∀ n : ℕ, (n:ℝ) ≤ l n)
    (ho : ∀ n, l n ≤ r n) (hr : ∀ n, r n ≤ (n:ℝ)+1)
    (hsub : ∀ n, Ioo (l n) (r n) ⊆ A) :
    Summable (fun n => r n - l n) := by
  let S := fun n => Ioo (l n) (r n)
  have he (n j : ℕ) (hnj : n < j) : Disjoint (S n) (S j) := by
    have hh : (n:ℝ)+1 ≤ j := by exact_mod_cast hnj
    exact Set.disjoint_left.mpr fun x hx hx' => by
      have := hx.2.trans_le ((hr n).trans (hh.trans (hl j)))
      exact this.asymm hx'.1
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun {i j} hij => (lt_or_gt_of_ne hij).elim (he i j) (fun h => (he j i h).symm)
  have hsum : ∑' n, volume (S n) ≠ ⊤ := by
    rw [← measure_iUnion hd (fun _ => measurableSet_Ioo)]
    exact (lt_of_le_of_lt (measure_mono (iUnion_subset hsub)) hA.lt_top).ne
  refine (ENNReal.summable_toReal hsum).congr (fun n => ?_)
  rw [show S n = Ioo _ _ from rfl,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (ho n))]

/-- Enclose one bucket of marked times. A vacant bucket is parked at
the left endpoint and does not cost any length. -/
lemma grid_hull (n : ℕ) {S A : Set ℝ} (hc : IsClosed S)
    (hsub : S ⊆ Icc (n:ℝ) (n+1))
    (hbridge : ∀ x ∈ S, ∀ y ∈ S, Ioo x y ⊆ A) :
    ∃ l r : ℝ, (n:ℝ) ≤ l ∧ l ≤ r ∧ r ≤ (n:ℝ)+1 ∧ S ⊆ Icc l r ∧ Ioo l r ⊆ A := by
  by_cases hn : S.Nonempty
  · have hs : IsCompact S := isCompact_Icc.of_isClosed_subset hc hsub
    obtain ⟨l,hl⟩ := hs.exists_isLeast hn
    obtain ⟨r,hr⟩ := hs.exists_isGreatest hn
    exact ⟨l,r,(hsub hl.1).1,hl.2 hr.1,(hsub hr.1).2,
      fun _ hx => ⟨hl.2 hx,hr.2 hx⟩,hbridge _ hl.1 _ hr.1⟩
  · refine ⟨n,n,le_rfl,le_rfl,by linarith,?_,?_⟩
    · exact fun x hx => (hn ⟨x,hx⟩).elim
    · simp

theorem grid_envelope {A : Set ℝ} (hA : volume A ≠ ⊤)
    {K : ℕ} (S : ℕ → Fin K → Set ℝ)
    (hc : ∀ n j, IsClosed (S n j))
    (hsub : ∀ n j, S n j ⊆ Icc (n:ℝ) (n+1))
    (hb : ∀ n j, ∀ x ∈ S n j, ∀ y ∈ S n j, Ioo x y ⊆ A) :
    ∃ g : Grid K, ∀ n j, ∀ x ∈ S n j, g.hits x := by
  choose l r he using fun n j => grid_hull n (hc n j) (hsub n j) (hb n j)
  let g : Grid K :=
    { left := l, right := r, lower := fun n j => (he n j).1
      order := fun n j => (he n j).2.1
      upper := fun n j => (he n j).2.2.1
      small := fun j => grid_sum hA (fun n => l n j) (fun n => r n j)
        (fun n => (he n j).1) (fun n => (he n j).2.1)
        (fun n => (he n j).2.2.1) (fun n => (he n j).2.2.2.2) }
  exact ⟨g, fun n j x hx => ⟨n,j,(he n j).2.2.2.1 hx⟩⟩

#print axioms grid_envelope
end Gravity
