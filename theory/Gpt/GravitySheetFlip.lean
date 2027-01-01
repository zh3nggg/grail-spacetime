import Gpt.GravitySheetOrigin

/-!
The exchange of the two null axes is a true extra isometry of
the flat chart. This branch is necessary in the ungrouped theorem.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {φ ψ : ℝ ≃o ℝ}
  {p q : Point n}

def swapNull (n : ℕ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (p v) (p u) (trans p)
    map_add' := by intro x y; funext i; cases i <;> rfl
    map_smul' := by intro a x; funext i; cases i <;> rfl }

theorem swapNull_involutive (n : ℕ) : Function.Involutive (swapNull n) := by
  intro p
  funext i
  cases i <;> rfl

theorem swapNull_pair (p x y : Point n) :
    pair (g 0) (swapNull n p) (swapNull n x) (swapNull n y) = pair (g 0) p x y := by
  rw [pair_formula,pair_formula]
  change profile 0 (swapNull n p) * x v * y v - x v * y u - x u * y v + trans x ⬝ᵥ trans y = _
  simp [profile]
  ring

theorem future.swap {k : Point n} (h : future (g 0) p k) :
    future (g 0) (swapNull n p) (swapNull n k) := by
  refine ⟨?_,by rw [swapNull_pair]; exact h.2.1,fun _ => h.1⟩
  change 0 ≤ k v
  rcases h.1.eq_or_lt with hu|hu
  · exact h.2.2 hu.symm
  have hh := h.2.1
  simp only [pair_formula,profile,Pi.zero_apply,zero_mulVec,dotProduct_zero,
    neg_zero,zero_mul] at hh
  by_contra! hv
  nlinarith [mul_neg_of_pos_of_neg hu hv,self_nonneg (trans k)]

theorem Reach.swap_flat (h : Reach (g 0) p q) :
    Reach (g 0) (swapNull n p) (swapNull n q) := by
  obtain ⟨a,b,P,hab,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  have hc : ContDiff ℝ 1 (swapNull n) := (swapNull n).contDiff
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hc.locallyLipschitz.locallyLipschitzOn
  refine ⟨a,b,swapNull n ∘ P,hab,rfl,rfl,
    hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  exact ⟨_,(swapNull n).hasFDerivAt.comp_hasDerivAt t hk,hv.swap⟩

theorem swapNull_reach (p q : Point n) :
    Reach (g 0) p q ↔ Reach (g 0) (swapNull n p) (swapNull n q) := by
  refine ⟨Reach.swap_flat,fun h => ?_⟩
  have hh := h.swap_flat
  rwa [swapNull_involutive n p,swapNull_involutive n q] at hh

def switchInputs (T : SheetMap n) : SheetMap n :=
  fun x => (Equiv.prodComm ℝ ℝ).trans (T x)

theorem switchInputs_iff :
    SheetMatch 0 E (switchInputs T) ↔ SheetMatch 0 E T := by
  constructor
  · rintro h x y ⟨s,v⟩ ⟨t,w⟩
    exact (swapNull_reach _ _).trans (h x y (v,s) (w,t))
  · rintro h x y ⟨s,v⟩ ⟨t,w⟩
    exact (swapNull_reach _ _).trans (h x y (v,s) (w,t))

theorem Interchanged.switch (h : Interchanged T φ ψ) : Straight (switchInputs T) φ ψ :=
  fun a b => h b a

end Gravity.Plane
