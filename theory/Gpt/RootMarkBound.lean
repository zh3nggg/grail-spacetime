import Gpt.RootMarkCriterion

/-!
For exact observations on a fixed open slab a bad finite family has a
bad subfamily of size at most ceil (2R/L) + 2. At separation L an active
constraint can equate two slopes without prescribing either. Group all
positions in the same translate of the L-lattice. Inside each group,
assign the lower slope exactly where some one additional position forces
it. A second additional position suffices to rule out any contrary pin.
Coincident marks do not consume additional lattice positions.
-/

noncomputable section
namespace Gravity.Windows.Widths
open Set
open scoped Classical

variable {ι : Type*} {W : Widths} {R α x y d : ℝ} {X Y : ι → ℝ} {i j : ι}

namespace SpanBound

/-- A common finite list of possible positions for the class of x.
Some positions of the list need not be occupied by any mark. -/
def lattice (W : Widths) (R x : ℝ) : Finset ℝ :=
  (Finset.range ⌈2*R/W.L⌉₊).image fun k : ℕ =>
    x - (⌊(x+R)/W.L⌋₊ : ℝ)*W.L + (k:ℝ)*W.L

theorem lattice_size (W : Widths) (R x : ℝ) :
    (lattice W R x).card ≤ ⌈2*R/W.L⌉₊ :=
  Finset.card_image_le.trans (Finset.card_range _).le

theorem mem_lattice (W : Widths) (hx : x ∈ Ioo (-R) R) : x ∈ lattice W R x := by
  refine Finset.mem_image.mpr ⟨⌊(x+R)/W.L⌋₊, Finset.mem_range.mpr ?_, by ring⟩
  have hn : 0 ≤ (x+R)/W.L := div_nonneg (by linarith [hx.1]) W.pos.le
  exact (Nat.floor_lt hn).mpr
    ((div_lt_div_of_pos_right (by linarith [hx.2] : x+R < 2*R) W.pos).trans_le (Nat.le_ceil _))

theorem lattice_step (hx : -R < x) (h : y-x = W.L) :
    lattice W R y = lattice W R x := by
  have hn : 0 ≤ (x+R)/W.L := div_nonneg (by linarith) W.pos.le
  have he : (y+R)/W.L = (x+R)/W.L + 1 := by
    rw [show y+R = x+R+W.L by linarith,add_div,div_self W.pos.ne']
  have hb : y - (⌊(y+R)/W.L⌋₊ : ℝ)*W.L = x - (⌊(x+R)/W.L⌋₊ : ℝ)*W.L := by
    rw [he,Nat.floor_add_one hn,Nat.cast_add,Nat.cast_one]
    linarith
  simp only [lattice,hb]

/-- Temporary slope tests on a set of positions. Equal positions will
receive the very same value, even across repeated observations. -/
structure Check (W : Widths) (X Y : ι → ℝ) (s : Finset ℝ) (V : ℝ → ℝ) : Prop where
  range : ∀ i, X i ∈ s → W.Slopes (V (X i))
  contact : ∀ i j, X i ∈ s → X j ∈ s → X j < X i →
    W.Contacts (X i-X j) (Y i-Y j) (V (X i)) (V (X j))

theorem Check.mono {s t : Finset ℝ} {V : ℝ → ℝ} (p : Check W X Y s V) (ht : t ⊆ s) :
    Check W X Y t V :=
  ⟨fun i hi => p.range i (ht hi),fun i j hi hj => p.contact i j (ht hi) (ht hj)⟩

def Small (W : Widths) (R : ℝ) (X Y : ι → ℝ) :=
  ∀ s : Finset ℝ, s.Nonempty → s.card ≤ ⌈2*R/W.L⌉₊ + 2 → ∃ V, Check W X Y s V

/-- A one-position extension in which the value at x is forced. -/
def Pin (W : Widths) (R : ℝ) (X Y : ι → ℝ) (x d : ℝ) :=
  ∃ z : ℝ, ∀ V, Check W X Y (insert z (lattice W R x)) V → V x = d

def label (W : Widths) (R : ℝ) (X Y : ι → ℝ) (x : ℝ) : ℝ :=
  if Pin W R X Y x (1-W.e) then 1-W.e else 1+W.e

theorem Small.extend (p : Small W R X Y) (x y z : ℝ) :
    ∃ V, Check W X Y (insert y (lattice W R x)) V ∧
         Check W X Y (insert z (lattice W R x)) V := by
  let s := lattice W R x
  have hc : (insert y (insert z s)).card ≤ ⌈2*R/W.L⌉₊ + 2 := by
    calc
      _ ≤ (insert z s).card + 1 := Finset.card_insert_le _ _
      _ ≤ s.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ _ := Nat.add_le_add_right (lattice_size W R x) 2
  obtain ⟨V,hV⟩ := p _ ⟨_, Finset.mem_insert_self _ _⟩ hc
  refine ⟨V,hV.mono ?_,hV.mono (Finset.subset_insert _ _)⟩
  exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)

theorem Small.forced (p : Small W R X Y) (h : Pin W R X Y x d)
    (hd : d = 1-W.e ∨ d = 1+W.e) : label W R X Y x = d := by
  unfold label
  split
  · rename_i h₀
    obtain ⟨y,hy⟩ := h₀
    obtain ⟨z,hz⟩ := h
    obtain ⟨V,hu,hv⟩ := p.extend x y z
    exact (hy V hu).symm.trans (hz V hv)
  · rename_i h₀
    rcases hd with rfl|rfl
    · exact (h₀ h).elim
    · rfl

theorem Small.range (p : Small W R X Y) (hx : X i ∈ Ioo (-R) R) :
    W.Slopes (label W R X Y (X i)) := by
  unfold label
  split
  · rename_i h
    obtain ⟨y,hy⟩ := h
    obtain ⟨V,hu,_⟩ := p.extend (X i) y y
    rw [← hy V hu]
    exact hu.range i (Finset.mem_insert_of_mem (mem_lattice W hx))
  · exact ⟨by linarith [W.lo],by linarith [W.lo],le_rfl⟩

/-- A saturated pair off the critical spacing gives separate pins at both ends. -/
theorem Small.both (p : Small W R X Y)
    (hi : X i ∈ Ioo (-R) R) (hj : X j ∈ Ioo (-R) R) (hij : X j < X i)
    (hd : d = 1-W.e ∨ d = 1+W.e)
    (h : ∀ u v, W.Contacts (X i-X j) (Y i-Y j) u v → u = d ∧ v = d) :
    label W R X Y (X i) = d ∧ label W R X Y (X j) = d := by
  constructor
  · apply p.forced _ hd
    refine ⟨X j,fun V hv => ?_⟩
    exact (h _ _ (hv.contact i j (Finset.mem_insert_of_mem (mem_lattice W hi))
      (Finset.mem_insert_self _ _) hij)).1
  · apply p.forced _ hd
    refine ⟨X i,fun V hv => ?_⟩
    exact (h _ _ (hv.contact i j (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (mem_lattice W hj)) hij)).2

/-- At the critical spacing two linked marks belong to the same group.
Any extension forcing one to its lower value also forces the other. -/
theorem linked (Y : ι → ℝ)
    (hi : X i ∈ Ioo (-R) R) (hj : X j ∈ Ioo (-R) R)
    (hij : X j < X i) (hl : X i-X j = W.L)
    (h : ∀ u v, W.Contacts (X i-X j) (Y i-Y j) u v → u = v) :
    label W R X Y (X i) = label W R X Y (X j) := by
  have he := lattice_step hj.1 hl
  have eq (z V) (hv : Check W X Y (insert z (lattice W R (X i))) V) : V (X i) = V (X j) :=
    h _ _ (hv.contact i j (Finset.mem_insert_of_mem (mem_lattice W hi))
      (Finset.mem_insert_of_mem (by rw [he]; exact mem_lattice W hj)) hij)
  have hiff : Pin W R X Y (X i) (1-W.e) ↔ Pin W R X Y (X j) (1-W.e) := by
    unfold Pin
    rw [← he]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,fun V hv => (eq z V hv).symm.trans (hz V hv)⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,fun V hv => (eq z V hv).trans (hz V hv)⟩
  simp only [label,hiff]

theorem Small.long_face (p : Small W R X Y)
    (hi : X i ∈ Ioo (-R) R) (hj : X j ∈ Ioo (-R) R)
    (hij : X j < X i) (hl : W.L ≤ X i-X j)
    (hd : d = 1-W.e ∨ d = 1+W.e)
    (h : ∀ u v, W.Contacts (X i-X j) (Y i-Y j) u v → u = v ∧ (W.L < X i-X j → u = d)) :
    label W R X Y (X i) = label W R X Y (X j) ∧
      (W.L < X i-X j → label W R X Y (X i) = d) := by
  rcases hl.eq_or_lt with hl|hl
  · exact ⟨linked Y hi hj hij hl.symm (fun u v hv => (h u v hv).1),
      fun hn => False.elim (hn.ne hl)⟩
  obtain ⟨hu,hv⟩ := p.both hi hj hij hd fun u v hv =>
    ⟨(h u v hv).2 hl,(h u v hv).1.symm.trans ((h u v hv).2 hl)⟩
  exact ⟨hu.trans hv.symm,fun _ => hu⟩

theorem Small.assemble (p : Small W R X Y)
    (hx : ∀ i, X i ∈ Ioo (-R) R) (hy : ∀ i j, X i = X j → Y i = Y j) :
    W.Tangent X Y (fun i => label W R X Y (X i)) := by
  refine ⟨fun i => p.range (hx i),fun i j h => ⟨hy i j h,congrArg (label W R X Y) h⟩,?_⟩
  intro i j hij
  obtain ⟨V,hV,_⟩ := p.extend (X i) (X j) (X j)
  have q := hV.contact i j (Finset.mem_insert_of_mem (mem_lattice W (hx i)))
    (Finset.mem_insert_self _ _) hij
  refine ⟨q.pos,q.short,?_,?_,q.long,?_,?_⟩
  · exact fun h e => p.both (hx i) (hx j) hij (Or.inl rfl) (fun _ _ w => w.shortLo h e)
  · exact fun h e => p.both (hx i) (hx j) hij (Or.inr rfl) (fun _ _ w => w.shortHi h e)
  · exact fun h e => p.long_face (hx i) (hx j) hij h (Or.inl rfl) (fun _ _ w => w.bottom h e)
  · exact fun h e => p.long_face (hx i) (hx j) hij h (Or.inr rfl) (fun _ _ w => w.top h e)

/-- Replace a set of positions by at most one actual index at each.
Unoccupied positions may use any index, which causes no loss. -/
theorem of_samples [Nonempty ι] (hx : ∀ i, X i ∈ Ioo (-R) R)
    (p : ∀ s : Finset ι, s.Nonempty → s.card ≤ ⌈2*R/W.L⌉₊ + 2 →
      ∃ V, W.Tangent (fun i : ↥s => X i) (fun i : ↥s => Y i) V) :
    W.Tangent X Y (fun i => label W R X Y (X i)) := by
  have same : ∀ i j, X i = X j → Y i = Y j := by
    intro i j e
    have hc : ({i,j} : Finset ι).card ≤ ⌈2*R/W.L⌉₊ + 2 := by
      have h := Finset.card_insert_le i ({j} : Finset ι)
      rw [Finset.card_singleton] at h
      exact h.trans (Nat.le_add_left _ _)
    obtain ⟨_,q⟩ := p _ ⟨i,by simp⟩ hc
    exact (q.same ⟨i,by simp⟩ ⟨j,by simp⟩ e).1
  refine Small.assemble ?_ hx same
  intro s hn hc
  let a := Function.invFun X
  let t := s.image a
  obtain ⟨V,hV⟩ := p t (hn.image a) (Finset.card_image_le.trans hc)
  let v := fun x => if h : a x ∈ t then V ⟨a x,h⟩ else 1+W.e
  have choose (i : ι) (hi : X i ∈ s) :
      ∃ j : ↥t, X j = X i ∧ Y j = Y i ∧ V j = v (X i) := by
    have h : a (X i) ∈ t := Finset.mem_image_of_mem a hi
    have e : X (a (X i)) = X i := Function.invFun_eq ⟨i,rfl⟩
    exact ⟨⟨a (X i),h⟩,e,same _ _ e,by simp only [v,dite_eq_left h]⟩
  refine ⟨v,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,_,e⟩ := choose i hi
    rw [← e]
    exact hV.range j
  intro i j hi hj hij
  obtain ⟨k,ek,yk,vk⟩ := choose i hi
  obtain ⟨l,el,yl,vl⟩ := choose j hj
  have b := hV.contact k l (show X l < X k by rw [el,ek]; exact hij)
  simpa only [ek,el,yk,yl,vk,vl] using b

end SpanBound

/-- On a fixed slab, testing all nonempty subfamilies up to this
cardinality is equivalent to exact realisation by a single vacuum beam. -/
theorem bounded_iff [Finite ι] [Nonempty ι]
    (ha : 0 < α) (hR : 3*W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2)
    (hx : ∀ i, X i ∈ Ioo (-R) R) :
    W.allLong.Records α R X Y ↔
      ∀ s : Finset ι, s.Nonempty → s.card ≤ ⌈2*R/W.L⌉₊ + 2 →
        W.allLong.Records α R (fun i : ↥s => X i) (fun i : ↥s => Y i) := by
  constructor
  · rintro ⟨B,D,u,v,h⟩ s _ _
    exact ⟨B,D,u,v,fun i j => h i j⟩
  intro p
  apply (exact_iff ha hR hs hx).mpr
  apply Tangent.painted (V:=fun i => SpanBound.label W R X Y (X i))
  refine SpanBound.of_samples hx ?_
  intro s hn hc
  obtain ⟨a,h⟩ := Records.paint (W:=W) (p s hn hc) ha hR (fun i => hx i)
  exact ⟨_,h⟩

/-- In particular, a bad table has a bad subtable of at most
ceil (2R/L) + 2 entries, even if some of the positions coincide. -/
theorem obstruction_bound [Finite ι] [Nonempty ι]
    (ha : 0 < α) (hR : 3*W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2)
    (hx : ∀ i, X i ∈ Ioo (-R) R) (h : ¬ W.allLong.Records α R X Y) :
    ∃ s : Finset ι, s.Nonempty ∧ s.card ≤ ⌈2*R/W.L⌉₊ + 2 ∧
      ¬ W.allLong.Records α R (fun i : ↥s => X i) (fun i : ↥s => Y i) := by
  rw [bounded_iff ha hR hs hx] at h
  push Not at h
  exact h

#print axioms SpanBound.Small.assemble
#print axioms SpanBound.of_samples
#print axioms bounded_iff
#print axioms obstruction_bound

end Gravity.Windows.Widths
