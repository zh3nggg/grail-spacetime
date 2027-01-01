import Gpt.GravitySheetOrigin

/-!
When the two coordinates on the origin sheet interchange, every
source vertical line at every station sweeps all target phases in
strict order. Its image has only one point at each such phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {φ ψ : ℝ ≃o ℝ}

theorem Interchanged.symm (h : Interchanged T φ ψ) :
    Interchanged (fun x => (T x).symm) ψ.symm φ.symm := by
  intro a b
  apply (T (origin n)).symm_apply_eq.mpr
  rw [h,φ.apply_symm_apply,ψ.apply_symm_apply]

theorem Interchanged.input (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (he : Continuous E) (x : Station n) (hx : x.val ≠ 0) (p : Label) (v : ℝ) :
    (∃ t, Reach (g D) (co t v 0) (atLabel x p)) ↔ φ v < (T x p).1 := by
  rw [← origin_input he x hx]
  have hh (t : ℝ) : Reach (g D) (co t v 0) (atLabel x p) ↔
      Reach (g E) (co (φ v) (ψ t) 0) (atLabel x (T x p)) := by
    have hh := h (origin n) x (t,v) p
    rw [h₀] at hh
    exact hh
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨ψ t,(hh t).mp ht⟩
  · rintro ⟨w,hw⟩
    obtain ⟨t,rfl⟩ := ψ.surjective w
    exact ⟨t,(hh t).mpr hw⟩

theorem Interchanged.phase (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (he : Continuous E) (x : Station n) (s v : ℝ) :
    φ.symm (T x (s,v)).1 = v + φ.symm (T x (s,0)).1 := by
  by_cases hx : x.val = 0
  · have hh : x = origin n := Subtype.ext hx
    rw [hh,h₀,h₀]
    simp
  have hh (r : ℝ) : r < φ.symm (T x (s,v)).1 ↔ r < v + φ.symm (T x (s,0)).1 := by
    rw [φ.lt_symm_apply,← h₀.input h he x hx]
    have hi (t : ℝ) : Reach (g D) (co t r 0) (atLabel x (s,v)) ↔
        Reach (g D) (co t (r-v) 0) (atLabel x (s,0)) := by
      simpa only [atLabel,co,trans_co,sub_eq_add_neg,add_neg_cancel] using
        reach_translate (D := D) (co t r 0) (atLabel x (s,v)) (-v)
    simp only [hi,h₀.input h he x hx]
    rw [← φ.lt_symm_apply]
    constructor <;> intro ha <;> linarith
  exact le_antisymm (not_lt.mp fun hl => (lt_irrefl _) ((hh _).mp hl))
    (not_lt.mp fun hl => (lt_irrefl _) ((hh _).mpr hl))

def Sweep (E : ℝ → Mat n) (x : FieldVec n) (f : ℝ → ℝ) : Prop :=
  ∀ a b, a < b → onSheet E x (a,f a) (b,f b) ∧
    ∀ w, onSheet E x (a,f a) (b,w) → f b ≤ w

theorem Interchanged.sweep (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (he : Continuous E) (x : Station n) (s : ℝ) :
    ∃ f, Sweep E x f := by
  let k := φ.symm (T x (s,0)).1
  let V (t : ℝ) := φ.symm t - k
  let f (t : ℝ) := (T x (s,V t)).2
  have hr (t : ℝ) : T x (s,V t) = (t,f t) := by
    refine Prod.ext ?_ rfl
    apply φ.symm.injective
    rw [h₀.phase h he]
    exact sub_add_cancel _ _
  refine ⟨f,?_⟩
  intro a b hab
  have hl : V a < V b := sub_lt_sub_right (φ.symm.strictMono hab) k
  have hh : onSheet E x (a,f a) (b,f b) := by
    rw [← hr,← hr]
    exact (h x x _ _).mp ((vertical_iff_all D x s _ _).mpr hl.le)
  refine ⟨hh,?_⟩
  intro w hw
  rcases le_or_gt (f b) w with hle|hgt
  · exact hle
  have hn : onSheet E x (b,w) (b,f b) := (vertical_iff_all E x b _ _).mpr hgt.le
  obtain ⟨⟨t,v⟩,ht⟩ := (T x).surjective (b,w)
  rw [← hr,← ht] at hw
  rw [← ht,← hr] at hn
  have ht₀ := (h x x _ _).mpr hw
  have ht₁ := (h x x _ _).mpr hn
  have hts : s = t := le_antisymm ht₀.u_le ht₁.u_le
  subst t
  have heq : φ.symm b = v + k := by
    have hq := h₀.phase h he x s v
    rw [ht] at hq
    exact hq
  have hv : V b = v := sub_eq_iff_eq_add.mpr heq
  have ht' := hr b
  rw [hv,ht] at ht'
  exact (congrArg Prod.snd ht'.symm).le

end Gravity.Plane
