import Gpt.GravitySheetCoordinates
import Gpt.GravityAuditDilation

/-!
The first coordinate at any station is tested by which origin
events can send a signal to it. This observable is intrinsic to
the marked relation and does not require marks along the fibers.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {s t : ℝ} {F : Label ≃ Label}

theorem separate_orders {f g : ℝ → ℝ} (e : Label ≃ Label)
    (h : ∀ a b, e (a,b) = (f a,g b))
    (hr : ∀ p q : Label, p.1 ≤ q.1 → p.2 ≤ q.2 → onSheet E 0 (e p) (e q)) :
    ∃ φ ψ : ℝ ≃o ℝ, ∀ a b, e (a,b) = (φ a,ψ b) := by
  have hf : StrictMono f := by
    intro a b hab
    have hh := hr (a,0) (b,0) hab.le le_rfl
    rw [h,h] at hh
    refine lt_of_le_of_ne (show f a ≤ f b from Reach.u_le hh) ?_
    intro he
    have heq : e (a,0) = e (b,0) := by rw [h,h,he]
    exact hab.ne (congrArg Prod.fst (e.injective heq))
  have hg : StrictMono g := by
    intro a b hab
    have hh := hr (0,a) (0,b) le_rfl hab.le
    rw [h,h] at hh
    refine lt_of_le_of_ne ((vertical_iff_all E 0 (f 0) _ _).mp hh) ?_
    intro he
    have heq : e (0,a) = e (0,b) := by rw [h,h,he]
    exact hab.ne (congrArg Prod.snd (e.injective heq))
  have h₁ : Function.Surjective f := by
    intro x
    obtain ⟨⟨a,b⟩,he⟩ := e.surjective (x,0)
    rw [h] at he
    exact ⟨a,congrArg Prod.fst he⟩
  have h₂ : Function.Surjective g := by
    intro x
    obtain ⟨⟨a,b⟩,he⟩ := e.surjective (0,x)
    rw [h] at he
    exact ⟨b,congrArg Prod.snd he⟩
  exact ⟨hf.orderIsoOfSurjective f h₁,hg.orderIsoOfSurjective g h₂,h⟩

def Straight (T : SheetMap n) (φ ψ : ℝ ≃o ℝ) : Prop :=
  ∀ a b, T (origin n) (a,b) = (φ a,ψ b)

def Interchanged (T : SheetMap n) (φ ψ : ℝ ≃o ℝ) : Prop :=
  ∀ a b, T (origin n) (a,b) = (φ b,ψ a)

theorem SheetMatch.origin_law (h : SheetMatch D E T) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ φ ψ : ℝ ≃o ℝ, Straight T φ ψ ∨ Interchanged T φ ψ := by
  have hr : ∀ p q : Label, p.1 ≤ q.1 → p.2 ≤ q.2 →
      onSheet E 0 (T (origin n) p) (T (origin n) q) :=
    fun p q hp hq => (h (origin n) (origin n) _ _).mp (origin_product D hp hq)
  rcases separate_axes (h.local_axes hd hs he ht) with hu|hv
  · obtain ⟨φ,ψ,hφ⟩ := separate_orders _ hu hr
    exact ⟨φ,ψ,Or.inl hφ⟩
  · let e := (Equiv.prodComm ℝ ℝ).trans (T (origin n))
    have hh (a b : ℝ) : e (a,b) = ((T (origin n) (0,a)).1,(T (origin n) (b,0)).2) := hv b a
    obtain ⟨φ,ψ,hφ⟩ := separate_orders (E := E) e hh
      (fun p q hp hq => hr (p.2,p.1) (q.2,q.1) hq hp)
    exact ⟨φ,ψ,Or.inr (fun a b => hφ b a)⟩

theorem origin_input (hd : Continuous D) (x : FieldVec n) (hx : x ≠ 0) (p : Label)
    (s : ℝ) :
    (∃ v, Reach (g D) (co s v 0) (atLabel x p)) ↔ s < p.1 := by
  constructor
  · rintro ⟨v,hv⟩
    have hu : s ≤ p.1 := hv.u_le
    exact hu.lt_of_ne (fun he => hx ((reach_equal_u_all D he).mp hv).1.symm)
  · intro hs
    obtain ⟨w,hw⟩ := fibers_rise hd hs 0 x 0
    have hh := (reach_translate (D := D) _ _ (p.2-w)).mp hw
    exact ⟨p.2-w,by simpa [co,trans_co,atLabel] using hh⟩

end Gravity.Plane
