import Gpt.GravitySampling
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
Glue local covers of thickened samples without any compactness of
the optical fields or regularity of the sample relation. The selection
filter preserves each endpoint choice and all finite unions of choices.
-/
noncomputable section
namespace Gravity
open Set MeasureTheory Filter
open scoped ENNReal

structure Neighborhoods (P : ℝ → Set ℝ) : Prop where
  opens : ∀ t, IsOpen (P t)
  self : ∀ t, t ∈ P t
  swap : ∀ t s, s ∈ P t → t ∈ P s

variable {ι : Type*} {P Q : ℝ → Set ℝ} {a b : ℝ≥0∞}
  {A B : ι → Set ℝ} {Γ : ℝ → ℝ → Prop}

def selected (l : Filter ι) (P : ℝ → Set ℝ) (A : ι → Set ℝ) :=
  {u | ∀ᶠ i in l, P u ⊆ A i}

theorem Neighborhoods.volume_selected (hp : Neighborhoods P)
    {l : Filter ι} [NeBot l] (ha : ∀ᶠ i in l, volume (A i) ≤ a) :
    volume (closure (selected l P A)) ≤ a := by
  let S := selected l P A
  let U := ⋃ u ∈ S, P u
  have ho : IsOpen U := isOpen_biUnion (fun u _ => hp.opens u)
  have he : closure S ⊆ U := by
    intro x hx
    obtain ⟨u, hu, hs⟩ := mem_closure_iff.mp hx (P x) (hp.opens x) (hp.self x)
    exact mem_iUnion₂.mpr ⟨u, hs, hp.swap _ _ hu⟩
  apply (measure_mono he).trans
  rw [ho.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  obtain ⟨T, ht, hf, hs⟩ := hc.elim_finite_subcover_image (c := P) (b := S)
    (fun u _ => hp.opens u) hK
  have hh : ∀ᶠ i in l, ∀ u ∈ T, P u ⊆ A i :=
    (eventually_all_finite hf).mpr (fun u hu => ht hu)
  obtain ⟨i, hv, hl⟩ := (ha.and hh).exists
  exact (measure_mono (hs.trans (iUnion₂_subset hl))).trans hv

theorem rectangle_side {X Y S T : Set ℝ}
    (h : ∀ u ∈ S, ∀ v ∈ T, u ∈ X ∨ v ∈ Y) : S ⊆ X ∨ T ⊆ Y := by
  by_cases hx : S ⊆ X
  · exact Or.inl hx
  obtain ⟨u, hu, hne⟩ := not_subset.mp hx
  exact Or.inr fun v hv => (h u hu v hv).resolve_left hne

theorem glue_rectangles (hp : Neighborhoods P) (hq : Neighborhoods Q)
    {l : Filter ι} [NeBot l]
    (ha : ∀ᶠ i in l, volume (A i) ≤ a) (hb : ∀ᶠ i in l, volume (B i) ≤ b)
    (hr : ∀ u v, Γ u v → ∀ᶠ i in l,
      ∀ x ∈ P u, ∀ y ∈ Q v, x ∈ A i ∨ y ∈ B i) :
    ∃ S T : Set ℝ, IsClosed S ∧ IsClosed T ∧ volume S ≤ a ∧ volume T ≤ b ∧
      ∀ u v, Γ u v → u ∈ S ∨ v ∈ T := by
  let f := Ultrafilter.of l
  have he : (f : Filter ι) ≤ l := Ultrafilter.of_le _
  refine ⟨closure (selected f P A), closure (selected f Q B),
    isClosed_closure, isClosed_closure,
    hp.volume_selected (ha.filter_mono he), hq.volume_selected (hb.filter_mono he), ?_⟩
  intro u v huv
  have hh : ∀ᶠ i in f, P u ⊆ A i ∨ Q v ⊆ B i :=
    ((hr u v huv).filter_mono he).mono fun _ h => rectangle_side h
  exact (Ultrafilter.eventually_or.mp hh).imp
    (fun h => subset_closure (show u ∈ selected f P A from h))
    (fun h => subset_closure (show v ∈ selected f Q B from h))

end Gravity
