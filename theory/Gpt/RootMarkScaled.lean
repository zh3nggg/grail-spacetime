import Gpt.RootMarkHelly

/-!
Minimal obstructions at fixed window length, slab radius and tolerance.
For gaps at least L the two active faces are invariant under a common
change of longitudinal scale and a separate change of tolerance.
-/
noncomputable section
namespace Gravity.Windows.Widths.Chain.Scaled
open Set
open Triple (observation)

variable {ι : Type*} {W : Widths} {R α t d : ℝ} {N : ℕ} {a : ι → ℕ}

def x (W : Widths) (c : ℝ) (N i : ℕ) := W.L * (X N i - c)
def y (W : Widths) (N i : ℕ) := W.L * (X N i + W.e * delta N i)

private def Link (t d : ℝ) (u v : Bool) :=
  (-t ≤ d ∧ d ≤ t) ∧
  (d = -t → u = v ∧ (1 < t → u = true)) ∧
  (d = t → u = v ∧ (1 < t → u = false))

private theorem paint_eq (lo : 0 < W.e) (b : ι → Bool) (i j : ι) :
    W.paint b i = W.paint b j ↔ b i = b j := by
  unfold paint
  cases b i <;> cases b j <;> simp <;> linarith

private theorem contact_iff (lo : 0 < W.e) (hi : W.e < 1)
    (ht : 1 ≤ t) (b : ι → Bool) (i j : ι) :
    W.Contacts (W.L*t) (W.L*(t + W.e*d)) (W.paint b i) (W.paint b j) ↔
      Link t d (b i) (b j) := by
  let f (z : ℝ) := W.L * (t + W.e*z)
  have hm : StrictMono f := fun _ _ h => mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_left h lo) _) W.pos
  have lm : f (-t) = (1-W.e)*(W.L*t) := by unfold f; ring
  have lp : f t = (1+W.e)*(W.L*t) := by unfold f; ring
  have hL : W.L ≤ W.L*t := le_mul_of_one_le_right W.pos.le ht
  have narrow : W.L < W.L*t ↔ 1 < t := by
    simpa using (mul_lt_mul_iff_right₀ W.pos (b:=1) (c:=t))
  have top : W.paint b i = 1+W.e ↔ b i = false := by
    unfold paint
    cases b i <;> simp
    linarith
  have bot : W.paint b i = 1-W.e ↔ b i = true := by
    unfold paint
    cases b i <;> simp
    linarith
  have eq := paint_eq lo b i j
  change W.Contacts (W.L*t) (f d) _ _ ↔ _
  constructor
  · intro p
    have r := p.long hL
    have s := p.bottom hL
    have q := p.top hL
    rw [← lm, ← lp, hm.le_iff_le, hm.le_iff_le] at r
    rw [← lm, hm.injective.eq_iff, eq, narrow, bot] at s
    rw [← lp, hm.injective.eq_iff, eq, narrow, top] at q
    exact ⟨r,s,q⟩
  rintro ⟨r,s,q⟩
  have hl := hm.monotone r.1
  rw [lm] at hl
  have hp := lt_of_lt_of_le (mul_pos (sub_pos.mpr hi) (W.pos.trans_le hL)) hl
  have hn := not_lt.mpr hL
  refine ⟨hp, fun h => (hn h).elim, fun h => (hn h).elim, fun h => (hn h).elim,
    fun _ => ⟨hl, (hm.monotone r.2).trans_eq lp⟩, fun _ => ?_, fun _ => ?_⟩
  · rw [← lm, hm.injective.eq_iff, eq, narrow, bot]
    exact s
  rw [← lp, hm.injective.eq_iff, eq, narrow, top]
  exact q

private theorem tangent_iff (lo : 0 < W.e) (hi : W.e < 1)
    (ha : ∀ i, a i ≤ N) (c : ℝ) (b : ι → Bool) :
    W.Tangent (x W c N ∘ a) (y W N ∘ a) (W.paint b) ↔
      (∀ i j, a i = a j → b i = b j) ∧
      ∀ i j, a j < a i →
        Link (X N (a i) - X N (a j)) (delta N (a i) - delta N (a j)) (b i) (b j) := by
  have lt (i j : ι) : (x W c N ∘ a) j < (x W c N ∘ a) i ↔ a j < a i := by
    simp only [Function.comp_apply,x,mul_lt_mul_iff_right₀ W.pos,sub_lt_sub_iff_right]
    exact ordered (ha j) (ha i)
  have pair (i j : ι) (h : a j < a i) :
      W.Contacts ((x W c N ∘ a) i - (x W c N ∘ a) j)
        ((y W N ∘ a) i - (y W N ∘ a) j) (W.paint b i) (W.paint b j) ↔
        Link (X N (a i) - X N (a j)) (delta N (a i) - delta N (a j)) (b i) (b j) := by
    rw [← contact_iff lo hi (spacing h (ha i)) b i j]
    simp only [Function.comp_apply,x,y]
    ring_nf
  constructor
  · intro h
    refine ⟨fun i j e => (paint_eq lo b i j).mp (h.same i j ?_).2,
      fun i j l => (pair i j l).mp (h.contact i j ((lt i j).mpr l))⟩
    simp only [Function.comp_apply,e]
  rintro ⟨hs,hp⟩
  refine ⟨?_,?_,fun i j l => (pair i j ((lt i j).mp l)).mpr (hp i j ((lt i j).mp l))⟩
  · intro i
    unfold Slopes paint
    split <;> constructor <;> first | linarith | constructor <;> linarith
  intro i j e
  have eq : a i = a j := le_antisymm
    (le_of_not_gt fun h => ((lt i j).mpr h).ne e.symm)
    (le_of_not_gt fun h => ((lt j i).mpr h).ne e)
  exact ⟨congrArg (y W N) eq, (paint_eq lo b i j).mpr (hs i j eq)⟩

def center (N : ℕ) := ((N : ℝ)+2)/2

theorem interior (room : (N : ℝ)+2 < 2*R/W.L) {i : ℕ} (hi : i ≤ N) :
    x W (center N) N i ∈ Ioo (-R) R := by
  have bound : 0 ≤ X N i ∧ X N i ≤ (N:ℝ)+2 := by
    have hu : (i:ℝ) ≤ N := by exact_mod_cast hi
    have hl := Nat.cast_nonneg (α:=ℝ) i
    unfold X
    split_ifs <;> constructor <;> linarith
  have room' := (lt_div_iff₀ W.pos).mp room
  unfold x center
  constructor <;> linarith [mul_nonneg W.pos.le bound.1,
    mul_le_mul_of_nonneg_left bound.2 W.pos.le]

/-- At fixed slab size, tolerance and intensity the same labels obstruct
exact simultaneous realization. The list may repeat labels or omit any
number of them, including both ends. -/
private theorem possible_iff_nonempty [Finite ι] [Nonempty ι]
    (lo : 0 < W.e) (hi : W.e < 1) (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2)
    (h : 2 ≤ N) (he : N%2 = 0) (room : (N : ℝ)+2 < 2*R/W.L)
    (hp : ∀ i, a i ≤ N) :
    W.allLong.Records α R (x W (center N) N ∘ a) (y W N ∘ a) ↔ ¬ Full N a := by
  have hR : 3*W.L ≤ 2*R := by
    have hm : (2:ℝ) ≤ N := by exact_mod_cast h
    linarith [(lt_div_iff₀ W.pos).mp room, mul_le_mul_of_nonneg_right hm W.pos.le, W.pos]
  rw [exact_iff (X:=x W (center N) N ∘ a) (Y:=y W N ∘ a) ha hR hs (fun i => interior room (hp i)),
    ← Chain.possible_iff h he hp]
  unfold Possible
  rw [exact_iff (X:=X N ∘ a) (Y:=Y N ∘ a) (scale_pos N) (span N) (slight N) (fun i => inside (hp i))]
  have baseX : x observation 0 N = X N := by
    funext i
    simp [x,observation]
  have baseY : y observation N = Y N := by
    funext i
    simp only [y,Y,observation]
    ring
  apply exists_congr
  intro b
  have base := tangent_iff (by norm_num [observation] : 0 < observation.e)
    (by norm_num [observation]) hp 0 b
  rw [baseX,baseY] at base
  exact (tangent_iff lo hi hp (center N) b).trans base.symm

/-- The empty family is also feasible by restriction of a singleton
realization in the same slab. -/
theorem possible_iff [Finite ι]
    (lo : 0 < W.e) (hi : W.e < 1) (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2)
    (h : 2 ≤ N) (he : N%2 = 0) (room : (N : ℝ)+2 < 2*R/W.L)
    (hp : ∀ i, a i ≤ N) :
    W.allLong.Records α R (x W (center N) N ∘ a) (y W N ∘ a) ↔ ¬ Full N a := by
  cases isEmpty_or_nonempty ι with
  | inr ne => exact possible_iff_nonempty lo hi ha hs h he room hp
  | inl he' =>
    constructor
    · intro _ hf
      obtain ⟨i,_⟩ := hf 0 (Nat.zero_le _)
      exact isEmptyElim i
    intro _
    have miss : ¬ Full N (fun _ : Unit => 0) := by
      intro hf
      obtain ⟨_,e⟩ := hf 1 (by omega)
      exact Nat.zero_ne_one e
    obtain ⟨B,D,w,g,_⟩ := (possible_iff_nonempty lo hi ha hs h he room
      (a := fun _ : Unit => 0) (fun _ => Nat.zero_le _)).mpr miss
    exact ⟨B,D,w,g,fun i => isEmptyElim i⟩

def marks (W : Widths) (N : ℕ) (i : Fin (N+1)) := x W (center N) N i.val
def readings (W : Widths) (N : ℕ) (i : Fin (N+1)) := y W N i.val

/-- All marks are distinct and interior. Every strictly smaller set of
labels is simultaneously realized by a vacuum sandwich, whereas the full
set is impossible. The measurement parameters are unchanged throughout. -/
theorem minimal (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2)
    (h : 2 ≤ N) (he : N%2 = 0) (room : (N : ℝ)+2 < 2*R/W.L) :
    StrictMono (marks W N) ∧ (∀ i, marks W N i ∈ Ioo (-R) R) ∧
    ¬ W.allLong.Records α R (marks W N) (readings W N) ∧
    ∀ s : Finset (Fin (N+1)), s.card < N+1 →
      W.allLong.Records α R (fun i : ↥s => marks W N i) (fun i : ↥s => readings W N i) := by
  have bound (i : Fin (N+1)) : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  refine ⟨?_,fun i => interior room (bound i),?_,?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right ((ordered (bound i) (bound j)).mpr hij) _) W.pos
  · intro p
    have hf : Full N (fun i : Fin (N+1) => i.val) :=
      fun i hi => ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
    exact (possible_iff lo hi ha hs h he room bound).mp p hf
  intro s hcard
  apply (possible_iff lo hi ha hs h he room
    (a := fun i : ↥s => i.val.val) (fun i => bound i.val)).mpr
  intro hf
  have eq : s = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    obtain ⟨j,hj⟩ := hf i.val (bound i)
    exact (Fin.ext hj : j.val = i) ▸ j.property
  simp [eq] at hcard

/-- A fixed-span lower bound within three labels of the ceiling of the
dimensionless span. The even length selected here is the largest one
whose two double end gaps fit strictly inside the slab. -/
theorem lower (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2) (room : 4 < 2*R/W.L) :
    ∃ n : ℕ, ⌈2*R/W.L⌉₊ ≤ n+3 ∧ ∃ X Y : Fin n → ℝ,
      StrictMono X ∧ (∀ i, X i ∈ Ioo (-R) R) ∧
      ¬ W.allLong.Records α R X Y ∧
      ∀ s : Finset (Fin n), s.card < n →
        W.allLong.Records α R (fun i : ↥s => X i) (fun i : ↥s => Y i) := by
  let D := ⌈2*R/W.L⌉₊
  let M := 2*((D-3)/2)
  have hd : 4 < D := Nat.lt_ceil.mpr (by simpa using room)
  have hm : 2 ≤ M := by unfold M; omega
  have he : M%2 = 0 := by unfold M; omega
  have fit : (M : ℝ)+2 < 2*R/W.L := by
    have hn : M+2 < D := by unfold M; omega
    simpa using (Nat.lt_ceil.mp hn)
  exact ⟨M+1,show D ≤ M+1+3 by unfold M; omega,
    marks W M,readings W M,minimal lo hi ha hs hm he fit⟩

#print axioms possible_iff
#print axioms minimal
#print axioms lower


end Gravity.Windows.Widths.Chain.Scaled
