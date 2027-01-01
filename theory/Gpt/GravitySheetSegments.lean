import Gpt.GravityStationRigidity

/-!
The grouped-fiber input can be dropped. Order intervals isomorphic
to a compact real interval will identify the two coordinate directions
on the origin sheet. Completeness of these intervals matters across
long focusing jumps.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Label := ℝ × ℝ
abbrev SheetMap (n : ℕ) := Station n → Label ≃ Label

def atLabel {n : ℕ} (x : FieldVec n) (p : Label) : Point n := co p.1 p.2 x

def onSheet {n : ℕ} (D : ℝ → Mat n) (x : FieldVec n) (p q : Label) : Prop :=
  Reach (g D) (atLabel x p) (atLabel x q)

def SheetMatch {n : ℕ} (D E : ℝ → Mat n) (T : SheetMap n) : Prop :=
  ∀ (x y : Station n) (p q : Label), Reach (g D) (atLabel x p) (atLabel y q) ↔
    Reach (g E) (atLabel x (T x p)) (atLabel y (T y q))

def ChartSegment {X : Type*} (R : X → X → Prop) (p q : X) : Prop :=
  ∃ (a b : ℝ) (f : ℝ → X), a ≤ b ∧ f a = p ∧ f b = q ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, R (f s) (f t) ↔ s ≤ t) ∧
    ∀ z, R p z → R z q → ∃ t ∈ Icc a b, f t = z

section
variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {p q : X}

theorem ChartSegment.map (h : ChartSegment R p q) (e : X ≃ Y)
    (he : ∀ p q, R p q ↔ S (e p) (e q)) :
    ChartSegment S (e p) (e q) := by
  obtain ⟨a,b,f,hab,rfl,rfl,hf,hs⟩ := h
  refine ⟨a,b,e ∘ f,hab,rfl,rfl,fun s h₁ t h₂ => (he _ _).symm.trans (hf s h₁ t h₂),?_⟩
  intro z hu hv
  obtain ⟨r,rfl⟩ := e.surjective z
  obtain ⟨t,ht,rfl⟩ := hs r ((he _ _).mpr hu) ((he _ _).mpr hv)
  exact ⟨t,ht,rfl⟩

theorem ChartSegment.rel (h : ChartSegment R p q) : R p q := by
  obtain ⟨a,b,f,hab,rfl,rfl,hf,_⟩ := h
  exact (hf a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)).mpr hab

theorem ChartSegment.chain (h : ChartSegment R p q)
    {x y : X} (hx : R p x) (hx' : R x q) (hy : R p y) (hy' : R y q) :
    R x y ∨ R y x := by
  obtain ⟨a,b,f,hab,rfl,rfl,hf,hs⟩ := h
  obtain ⟨s,h₁,rfl⟩ := hs x hx hx'
  obtain ⟨t,h₂,rfl⟩ := hs y hy hy'
  rw [hf s h₁ t h₂,hf t h₂ s h₁]
  exact le_total _ _

theorem ChartSegment.complete (h : ChartSegment R p q)
    (A : Set X) (hn : A.Nonempty) (hA : ∀ z ∈ A, R p z ∧ R z q) :
    ∃ x, R p x ∧ R x q ∧ (∀ z ∈ A, R z x) ∧
      ∀ y, R p y → R y q → (∀ z ∈ A, R z y) → R x y := by
  obtain ⟨a,b,f,hab,rfl,rfl,hf,hs⟩ := h
  let V := Icc a b ∩ f ⁻¹' A
  obtain ⟨z,hz⟩ := hn
  obtain ⟨r,hr,rfl⟩ := hs z (hA z hz).1 (hA z hz).2
  have hn : V.Nonempty := ⟨r,hr,hz⟩
  have hb : ∀ t ∈ V, t ≤ b := fun _ h => h.1.2
  have hL : BddAbove V := ⟨b,fun _ h => hb _ h⟩
  have hh : sSup V ∈ Icc a b :=
    ⟨hr.1.trans (le_csSup hL (show r ∈ V from ⟨hr,hz⟩)),csSup_le hn hb⟩
  refine ⟨f (sSup V),(hf a (left_mem_Icc.mpr hab) _ hh).mpr hh.1,
    (hf _ hh b (right_mem_Icc.mpr hab)).mpr hh.2,?_,?_⟩
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := hs y (hA _ hy).1 (hA _ hy).2
    exact (hf _ ht _ hh).mpr (le_csSup hL ⟨ht,hy⟩)
  · intro y hy hy' hy''
    obtain ⟨t,ht,rfl⟩ := hs y hy hy'
    exact (hf _ hh _ ht).mpr (csSup_le hn (fun z hz => (hf _ hz.1 _ ht).mp (hy'' _ hz.2)))

end

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {p q : Label}

theorem SheetMatch.symm (h : SheetMatch D E T) :
    SheetMatch E D (fun x => (T x).symm) := by
  intro x y p q
  simpa using (h x y ((T x).symm p) ((T y).symm q)).symm

theorem SheetMatch.segment (h : SheetMatch D E T) (x : Station n)
    (hp : ChartSegment (onSheet D x) p q) :
    ChartSegment (onSheet E x) (T x p) (T x q) :=
  hp.map (T x) (h x x)

theorem vertical_segment (D : ℝ → Mat n) (x : FieldVec n) (s : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    ChartSegment (onSheet D x) (s,a) (s,b) := by
  refine ⟨a,b,fun t => (s,t),hab,rfl,rfl,fun v _ w _ => vertical_iff_all D x s v w,?_⟩
  rintro ⟨t,v⟩ h₁ h₂
  have ht : s = t := le_antisymm (Reach.u_le h₁) (Reach.u_le h₂)
  subst t
  exact ⟨v,⟨(vertical_iff_all D x s _ _).mp h₁,(vertical_iff_all D x s _ _).mp h₂⟩,rfl⟩

end Gravity.Plane
