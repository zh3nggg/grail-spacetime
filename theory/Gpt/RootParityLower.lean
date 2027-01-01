import Gpt.RootParityLowerLine
import Gpt.RootParityPairs

/-!
Sharp lower bound on the number of records needed to witness an
inconsistency. At the same length scale, radius, tolerance and intensity
one can realize every proper subtable. Missing any label leaves the two
pins in separate components or removes a pin altogether.
-/

noncomputable section
namespace Gravity.Windows.Widths.ParityLower
open Set

variable {ι : Type*} {W : Widths} {R α : ℝ} {k i j m : ℕ} {a : ι → ℕ}

/-- A missing chain site m separates upper from lower slopes.
Missing k+1 leaves the whole chain low, missing k+2 leaves it high. -/
def slope (W : Widths) (k m i : ℕ) :=
  if i=k+1 ∨ (i ≤ k ∧ m≠k+1 ∧ i<m) then 1+W.e else 1-W.e

private theorem next_slope (W : Widths) (hj : j ≤ k) (rj : j ≠ m)
    (h : i+1=j) : slope W k m i = slope W k m j := by
  unfold slope
  split_ifs <;> first | rfl | omega

private theorem ordered_pair (lo : 0 < W.e) (hi : W.e < 1)
    (he : k%2=0) (hm : m ≤ k+2) (h : i < j) (bj : j ≤ k+2) (ri : i ≠ m) (rj : j ≠ m) :
    Edge W (site W k i) (height W k i) (site W k j) (height W k j)
      (slope W k m i) (slope W k m j) := by
  rcases (show j ≤ k ∨ j=k+1 ∨ j=k+2 by omega) with t|t|t
  · have s := h.le.trans t
    rw [site_line W s,height_line W s,site_line W t,height_line W t]
    exact ⟨fun _ => line_contacts lo hi h _ _ (next_slope W t rj),
      fun e => (not_lt.mpr (Nat.cast_le.mpr h.le) e).elim⟩
  · subst j
    have s : i ≤ k := by omega
    rw [site_line W s,height_line W s,site_z,height_z]
    apply with_z lo hi
    intro hz
    unfold slope
    split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega
  subst j
  rw [site_w,height_w]
  by_cases s : i ≤ k
  · rw [site_line W s,height_line W s]
    apply with_w lo hi he s
    intro hw
    unfold slope
    split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega
  have t : i=k+1 := by omega
  subst i
  rw [site_z,height_z]
  exact z_w lo hi _ _ _

theorem feasible (lo : 0 < W.e) (hi : W.e < 1)
    (he : k%2=0) (hm : m ≤ k+2) (ha : ∀ i, a i ≤ k+2) (gap : ∀ i, a i ≠ m) :
    W.Tangent (mark W k ∘ a) (reading W k ∘ a) (slope W k m ∘ a) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    simp only [Function.comp_apply,slope,Slopes]
    split <;> constructor <;> first | linarith | constructor <;> linarith
  · intro i j h
    have e := separate hi (ha i) (ha j) h
    exact ⟨congrArg (reading W k) e,congrArg (slope W k m) e⟩
  intro i j h
  have l := (mark_lt W k (a j) (a i)).mp h
  apply (normalized W k (a j) (a i) _ _).mpr
  rcases lt_trichotomy (a j) (a i) with s|s|s
  · exact (ordered_pair lo hi he hm s (ha i) (gap j) (gap i)).1 l
  · exact (l.ne (congrArg (site W k) s)).elim
  exact (ordered_pair lo hi he hm s (ha j) (gap i) (gap j)).2 l

private theorem realize [Finite ι] [Nonempty ι]
    (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2) (hR : 3*W.L ≤ 2*R)
    (hk : 2 ≤ k) (he : k%2=0) (room : (k : ℝ) < 2*R/W.L)
    (bound : ∀ i, a i ≤ k+2) (bm : m ≤ k+2) (gap : ∀ i, a i ≠ m) :
    W.allLong.Records α R (mark W k ∘ a) (reading W k ∘ a) :=
  Records.of_smooth ha (by change W.L ≤ 2*R; linarith [W.pos]) hs
    (fun i => Ioo_subset_Icc_self (interior hi hk room (a i)))
    (feasible lo hi he bm bound gap).realize

/-- The order and multiplicities of labels do not affect feasibility. -/
theorem possible_iff [Finite ι] (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2) (hR : 3*W.L ≤ 2*R)
    (hk : 2 ≤ k) (he : k%2=0) (room : (k : ℝ) < 2*R/W.L) (bound : ∀ i, a i ≤ k+2) :
    W.allLong.Records α R (mark W k ∘ a) (reading W k ∘ a) ↔ ¬ Chain.Full (k+2) a := by
  constructor
  · intro p full
    obtain ⟨_,q⟩ := Records.paint (W:=W) p ha hR (fun i => interior hi hk room (a i))
    exact impossible lo hi he full q
  intro miss
  cases isEmpty_or_nonempty ι with
  | inl e =>
    obtain ⟨B,D,w,g,_⟩ := realize lo hi ha hs hR hk he room (a := fun _ : Unit => 0)
      (fun _ => Nat.zero_le _) (m:=1) (by omega) (fun _ => Nat.zero_ne_one)
    exact ⟨B,D,w,g,fun i => isEmptyElim i⟩
  | inr ne =>
    unfold Chain.Full at miss
    push Not at miss
    obtain ⟨m,bm,gap⟩ := miss
    exact realize lo hi ha hs hR hk he room bound bm gap

/-- At every even chain length fitting strictly inside the slab, all
k+3 positions are distinct and interior. Every smaller set of labels
can be recorded, while the full list cannot. -/
theorem minimal (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2) (hR : 3*W.L ≤ 2*R)
    (hk : 2 ≤ k) (he : k%2=0) (room : (k : ℝ) < 2*R/W.L) :
    ∃ X Y : Fin (k+3) → ℝ, Function.Injective X ∧ (∀ i, X i ∈ Ioo (-R) R) ∧
      ¬ W.allLong.Records α R X Y ∧
      ∀ s : Finset (Fin (k+3)), s.card < k+3 →
        W.allLong.Records α R (fun i : ↥s => X i) (fun i : ↥s => Y i) := by
  have bound (i : Fin (k+3)) : i.val ≤ k+2 := Nat.le_of_lt_succ i.isLt
  refine ⟨fun i => mark W k i.val,fun i => reading W k i.val,
    fun i j h => Fin.ext (separate hi (bound i) (bound j) h),
    fun i => interior hi hk room i.val,?_,?_⟩
  · intro p
    have hf : Chain.Full (k+2) (fun i : Fin (k+3) => i.val) :=
      fun i bi => ⟨⟨i,Nat.lt_succ_of_le bi⟩,rfl⟩
    exact (possible_iff lo hi ha hs hR hk he room bound).mp p hf
  intro s hcard
  apply (possible_iff lo hi ha hs hR hk he room
    (a := fun i : ↥s => i.val.val) (fun i => bound i.val)).mpr
  intro hf
  have eq : s = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    obtain ⟨j,hj⟩ := hf i.val (bound i)
    exact (Fin.ext hj : j.val = i) ▸ j.property
  simp [eq] at hcard

/-- Take the largest even number of unit gaps strictly below the
dimensionless span. The open-slab condition is strict even at an
integer span. -/
theorem lower (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2)
    (room : 3 ≤ 2*R/W.L) (p : W.WitnessSize α R j) :
    2*((⌈2*R/W.L⌉₊-1)/2)+3 ≤ j := by
  let D := ⌈2*R/W.L⌉₊
  let K := 2*((D-1)/2)
  have hD : 2 < D := Nat.lt_ceil.mpr (by norm_num; linarith)
  have hk : 2 ≤ K := by unfold K; omega
  have he : K%2=0 := by unfold K; omega
  have fit : (K:ℝ) < 2*R/W.L := Nat.lt_ceil.mp (show K < D by unfold K; omega)
  obtain ⟨X,Y,_,hx,bad,proper⟩ :=
    minimal lo hi ha hs ((le_div_iff₀ W.pos).mp room) hk he fit
  obtain ⟨s,_,small,conflict⟩ := p (K+3) (by omega) X Y hx bad
  have full : K+3 ≤ s.card := le_of_not_gt fun h => conflict (proper s h)
  exact full.trans small

#print axioms feasible
#print axioms possible_iff
#print axioms minimal
#print axioms lower


end Gravity.Windows.Widths.ParityLower
