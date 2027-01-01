import Gpt.RootPrimitive

/-! No regularity is needed for the given relation. A positive relaxation
of a cut superlevel passes from bounded local complexity to closed strips. -/
noncomputable section
namespace Gravity
open Set MeasureTheory

variable {Γ : ℝ → ℝ → Prop} {R F G W V : ℝ → ℝ} {a b C d : ℝ}

def superpair (F G : ℝ → ℝ) (b : ℝ) (x y : ℝ) := b ≤ F x + G y

theorem relaxed_pair (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s)) (hf : Continuous F)
    (hg : Continuous G) (hw : Continuous W) (hv : Continuous V)
    (hw' : ∀ x, 0 ≤ W x) (hv' : ∀ x, 0 ≤ V x)
    (uw : UnitBudget W C) (uv : UnitBudget V C)
    (df : Downslope F W) (dg : Downslope G V)
    (hh : ∀ x y, Tail Γ a x y → b ≤ F x + G y) (hd : 0 < d) (s : ℝ) :
    ¬ ClosedStrip (Tail (superpair F G (b-4*d)) s) := by
  rintro ⟨A,B,_,_,hA,hB,hcov⟩
  have hp (x y : ℝ) (hx : s ≤ x) (hy : s ≤ y) (ha : x ∉ A) (hb : y ∉ B) :
      F x + G y < b - 4*d := by
    exact lt_of_not_ge fun h => (hcov x y ⟨h,hx,hy⟩).elim ha hb
  let S := F '' (Ici s \ A)
  obtain ⟨x₀,hx₀,hx⟩ := exists_outside hA s
  obtain ⟨y₀,hy₀,hy⟩ := exists_outside hB s
  have hs : S.Nonempty := ⟨F x₀,x₀,⟨hx₀,hx⟩,rfl⟩
  have hub (y : ℝ) (hy : s ≤ y) (hb : y ∉ B) : b-4*d-G y ∈ upperBounds S := by
    rintro _ ⟨x,⟨hx,ha⟩,rfl⟩
    exact le_of_lt (lt_sub_iff_add_lt.mpr (hp x y hx hy ha hb))
  let p := sSup S
  have hf' (x : ℝ) (hx : s ≤ x) (ha : x ∉ A) : F x ≤ p :=
    le_csSup (show BddAbove S from ⟨_,hub y₀ hy₀ hy⟩) ⟨x,⟨hx,ha⟩,rfl⟩
  have hg' (y : ℝ) (hy : s ≤ y) (hb : y ∉ B) : G y ≤ b-4*d-p := by
    have := csSup_le hs (hub y hy hb)
    unfold p
    linarith
  obtain ⟨K,g,hg1⟩ := grid_above hA hf hw hw' uw df hf' hd
  obtain ⟨J,g',hg'⟩ := grid_above hB hg hv hv' uv dg hg' hd
  refine hΓ (max 0 (max s a)) ⟨K,J,g,g',?_⟩
  rintro x y ⟨h,hx,hy⟩
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hx
  obtain ⟨hy,hy'⟩ := max_le_iff.mp hy
  obtain ⟨hxs,hxa⟩ := max_le_iff.mp hx'
  obtain ⟨hys,hya⟩ := max_le_iff.mp hy'
  by_cases e : p+2*d ≤ F x
  · exact Or.inl (hg1 x hx hxs e)
  · exact Or.inr (hg' y hy hys (by linarith [hh x y ⟨h,hxa,hya⟩]))

theorem relaxed_cut (hΓ : ∀ s, ¬ ThinStrip (Tail Γ s)) (hr : Continuous R)
    (hu : UnitBudget (negative R) C)
    (hh : ∀ x y, Tail Γ a x y → b ≤ cut R x y) (hd : 0 < d) :
    ∀ s, ¬ ClosedStrip (Tail (superpair (leftPrim R) (rightPrim R) (b-4*d)) s) := by
  have hn : Continuous (negative R) := hr.neg.max continuous_const
  refine relaxed_pair (a:=a) hΓ (leftPrim_cont hr) (rightPrim_cont hr) (hn.comp continuous_neg)
    hn (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hu.flip hu
    (left_down hr) (right_down hr) ?_ hd
  intro x y he
  rw [split_prim hr]
  exact hh x y he

#print axioms relaxed_pair
#print axioms relaxed_cut
end Gravity
