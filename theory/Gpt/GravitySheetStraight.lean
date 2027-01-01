import Gpt.GravitySheetOrigin

/-!
Preserving the origin phase direction forces every other sheet
to preserve that same direction and the same phase coordinate.
After that, grouped rigidity applies without any extra input data.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {φ ψ : ℝ ≃o ℝ}

theorem lt_sections {a b : ℝ} (h : ∀ s, s < a ↔ φ s < b) : b = φ a := by
  apply le_antisymm
  · exact not_lt.mp (fun h₀ => (lt_irrefl a) ((h a).mpr h₀))
  · apply not_lt.mp
    intro h₀
    have hh := (h (φ.symm b)).mp (φ.symm_apply_lt.mpr h₀)
    rw [φ.apply_symm_apply] at hh
    exact (lt_irrefl b) hh

theorem Straight.phase (h₀ : Straight T φ ψ) (h : SheetMatch D E T)
    (hd : Continuous D) (he : Continuous E) (x : Station n) (p : Label) :
    (T x p).1 = φ p.1 := by
  by_cases hx : x.val = 0
  · have hh : x = origin n := Subtype.ext hx
    rw [hh]
    exact congrArg Prod.fst (h₀ p.1 p.2)
  apply lt_sections
  intro s
  rw [← origin_input hd x hx p s,← origin_input he x hx (T x p) (φ s)]
  have hh (v : ℝ) : Reach (g D) (co s v 0) (atLabel x p) ↔
      Reach (g E) (co (φ s) (ψ v) 0) (atLabel x (T x p)) := by
    have hh := h (origin n) x (s,v) p
    rw [h₀] at hh
    exact hh
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨ψ v,(hh v).mp hv⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := ψ.surjective w
    exact ⟨v,(hh v).mpr hw⟩

theorem Straight.fibers (h₀ : Straight T φ ψ) (h : SheetMatch D E T)
    (hd : Continuous D) (he : Continuous E) :
    ∃ W : Station n → ℝ → ℝ ≃ ℝ, (∀ x s v, T x (s,v) = (φ s,W x s v)) ∧
      FiberMatch (stations n) D E (fun _ => φ.toEquiv) W := by
  have hf := h₀.phase h hd he
  let f (x : Station n) (s v : ℝ) := (T x (s,v)).2
  have hh (x : Station n) (s v : ℝ) : T x (s,v) = (φ s,f x s v) :=
    Prod.ext (hf _ _) rfl
  have hb (x : Station n) (s : ℝ) : Function.Bijective (f x s) := by
    constructor
    · intro v w hw
      have h' : T x (s,v) = T x (s,w) := by rw [hh,hh,hw]
      exact congrArg Prod.snd ((T x).injective h')
    · intro w
      obtain ⟨⟨t,v⟩,ht⟩ := (T x).surjective (φ s,w)
      rw [hh] at ht
      have hts : t = s := φ.injective (congrArg Prod.fst ht)
      subst t
      exact ⟨v,congrArg Prod.snd ht⟩
  refine ⟨fun x s => Equiv.ofBijective (f x s) (hb x s),hh,?_⟩
  intro x y s t v w
  have hr := h x y (s,v) (t,w)
  rw [hh,hh] at hr
  exact hr

def StandardMap (T : SheetMap n) (c d b : ℝ) : Prop :=
  ∀ (x : Station n) s v, T x (s,v) = (c*s+d,c⁻¹*v+b)

theorem Straight.standard (h₀ : Straight T φ ψ) (h : SheetMatch D E T) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ c d b : ℝ, 0 < c ∧ D = changeClock c d E ∧ StandardMap T c d b := by
  obtain ⟨W,hw,hf⟩ := h₀.fibers h hd he
  obtain ⟨c,d,b,hc,hz,hp,hW⟩ := (station_rigidity i hd hs he ht).mp hf
  refine ⟨c,d,b,hc,hz,?_⟩
  intro x s v
  exact (hw x s v).trans (Prod.ext (hp x s) (hW x s v))

theorem StandardMap.match_sheet {c d b : ℝ} (hw : StandardMap T c d b)
    (hc : 0 < c) (hz : D = changeClock c d E) : SheetMatch D E T := by
  rintro x y ⟨s,v⟩ ⟨t,w⟩
  rw [hw,hw]
  exact clockEvent_reach hc hz b _ _

end Gravity.Plane
