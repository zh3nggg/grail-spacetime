import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

noncomputable section
namespace Gravity.Plane
open Module Filter Set Metric
open scoped Topology

/-!
A local C¹ argument for the dimension obstruction. A maximal-rank
derivative is straightened in its effective coordinates. Along the
remaining directions the reparametrized derivative vanishes identically.
-/

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Defect

lemma no_common_kernel {W : Set X} {x v : X} {g : X → Y}
    (hw : W ∈ 𝓝 x) (hi : Set.InjOn g W)
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ fderiv ℝ g y v = 0) : v = 0 := by
  let L (t : ℝ) := x + t • v
  have hd (t : ℝ) : HasDerivAt L v t := by
    simpa [L] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have hc : Tendsto L (𝓝 0) (𝓝 x) := by
    have hh := (hd 0).continuousAt
    change Tendsto L (𝓝 0) (𝓝 (L 0)) at hh
    simpa [L] using hh
  have h₀ : ∀ᶠ t in 𝓝 (0:ℝ), L t ∈ W ∧ HasDerivAt (g ∘ L) 0 t := by
    filter_upwards [hc.eventually (show ∀ᶠ y in 𝓝 x, y ∈ W from hw),hc.eventually h] with t ht he
    exact ⟨ht, (he.1.hasFDerivAt.comp_hasDerivAt t (hd t)).congr_deriv he.2⟩
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h₀
  have h₁ : (0:ℝ) ∈ ball (0:ℝ) ε := mem_ball_self hε
  have h₂ : ε/2 ∈ ball (0:ℝ) ε := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hh : g (L (ε/2)) = g (L 0) := by
    apply IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball (0:ℝ) ε).isPreconnected
      (f := g ∘ L) _ _ h₂ h₁
    · exact fun t ht => (he ht).2.differentiableAt.differentiableWithinAt
    · exact fun t ht => (he ht).2.deriv
  have hl := hi (he h₂).1 (he h₁).1 hh
  have hz : (ε/2) • v = 0 := by simpa [L] using hl
  exact (smul_eq_zero.mp hz).resolve_left (half_pos hε).ne'

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

def dimension (A : X →L[ℝ] Y) := finrank ℝ (LinearMap.range A.toLinearMap)

omit [FiniteDimensional ℝ X] in
lemma splitting (A : X →L[ℝ] Y) :
    ∃ B : Y →L[ℝ] X, ∀ x, A (B (A x)) = A x := by
  let F := A.toLinearMap
  obtain ⟨C,hC⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨P,hP⟩ := F.range.subtype.exists_leftInverse_of_injective F.range.ker_subtype
  refine ⟨LinearMap.toContinuousLinearMap (C.comp P),?_⟩
  intro x
  have hp : P (F x) = F.rangeRestrict x := DFunLike.congr_fun hP (F.rangeRestrict x)
  have hc : F.rangeRestrict (C (F.rangeRestrict x)) = F.rangeRestrict x :=
    DFunLike.congr_fun hC _
  change F (C (P (F x))) = F x
  rw [hp]
  exact congrArg Subtype.val hc

omit [FiniteDimensional ℝ X] in
lemma maximum {U : Set X} (hn : U.Nonempty) (A : X → X →L[ℝ] Y) :
    ∃ p ∈ U, ∀ x ∈ U, dimension (A x) ≤ dimension (A p) := by
  let r (x : X) := dimension (A x)
  have hb : BddAbove (r '' U) := by
    refine ⟨finrank ℝ Y,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (LinearMap.range (A x).toLinearMap).finrank_le
  obtain ⟨p,hp,he⟩ := Nat.sSup_mem (hn.image r) hb
  refine ⟨p,hp,fun x hx => ?_⟩
  change r x ≤ r p
  rw [he]
  exact le_csSup hb (mem_image_of_mem r hx)

omit [FiniteDimensional ℝ Y] in
lemma kernel {A H : X →L[ℝ] Y} {B : Y →L[ℝ] X} (hr : dimension H ≤ dimension A)
    (he : ∀ x, A (B (H x)) = A x) {v : X} (hv : A v = 0) : H v = 0 := by
  have hi : H.toLinearMap.ker ≤ A.toLinearMap.ker := by
    intro x hx
    change H x = 0 at hx
    change A x = 0
    rw [← he,hx,map_zero,map_zero]
  have hk : H.toLinearMap.ker = A.toLinearMap.ker := by
    apply Submodule.eq_of_le_of_finrank_le hi
    unfold dimension at hr
    have h₁ := A.toLinearMap.finrank_range_add_finrank_ker
    have h₂ := H.toLinearMap.finrank_range_add_finrank_ker
    omega
  change v ∈ H.toLinearMap.ker
  rw [hk]
  exact hv

omit [FiniteDimensional ℝ X] in
lemma composite_dimension (A : X →L[ℝ] Y) (C : X →L[ℝ] X) :
    dimension (A.comp C) ≤ dimension A := by
  apply Submodule.finrank_mono
  exact LinearMap.range_comp_le_range C.toLinearMap A.toLinearMap

lemma straighten {U : Set X} {p : X} {f : X → Y} {A : X →L[ℝ] Y}
    (ho : IsOpen U) (hp : p ∈ U) (hc : ContDiffOn ℝ 1 f U)
    (ha : HasFDerivAt f A p)
    (hm : ∀ x ∈ U, dimension (fderiv ℝ f x) ≤ dimension A)
    (hi : Set.InjOn f U) : Function.Injective A := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨B,hB⟩ := splitting A
  let H (x : X) := x + B (f x - A x)
  have he (x : X) : A (H x) = A (B (f x)) := by
    simp only [H,map_add,map_sub,hB]
    rw [add_comm,sub_add_cancel]
  have hc' : ContDiffAt ℝ 1 H p :=
    contDiffAt_id.add (B.contDiff.contDiffAt.comp p
      ((hc.contDiffAt (ho.mem_nhds hp)).sub A.contDiff.contDiffAt))
  let I := ContinuousLinearEquiv.refl ℝ X
  have hh : HasFDerivAt H (I : X →L[ℝ] X) p := by
    apply ((hasFDerivAt_id p).fun_add (B.hasFDerivAt.comp p
      (ha.fun_sub A.hasFDerivAt))).congr_fderiv
    ext x
    simp [I]
  let g := hc'.localInverse hh one_ne_zero
  have hg : ContDiffAt ℝ 1 g (H p) := hc'.to_localInverse hh one_ne_zero
  have he₀ : g (H p) = p := hc'.localInverse_apply_image hh one_ne_zero
  have hg₁ : ∀ᶠ z in 𝓝 (H p), H (g z) = z :=
    (hc'.hasStrictFDerivAt hh one_ne_zero).eventually_right_inverse
  have hg₂ : ∀ᶠ z in 𝓝 (H p), g z ∈ U :=
    hg.continuousAt.eventually (ho.eventually_mem (he₀.symm ▸ hp))
  let W := {z | H (g z) = z ∧ g z ∈ U}
  have hw : W ∈ 𝓝 (H p) := hg₁.and hg₂
  have hj : Set.InjOn (f ∘ g) W := by
    intro x hx y hy hxy
    exact hx.1.symm.trans ((congrArg H (hi hx.2 hy.2 hxy)).trans hy.1)
  change Function.Injective A.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  change A v = 0 at hv
  change v = 0
  apply no_common_kernel hw hj
  filter_upwards [hg.eventually (by simp), hg₁.eventually_nhds,hg₂] with z hz hz' hu
  have hdf := (hc.contDiffAt (ho.mem_nhds hu)).differentiableAt_one.hasFDerivAt
  have hdg := hz.differentiableAt_one.hasFDerivAt
  have hF := hdf.comp z hdg
  refine ⟨hF.differentiableAt,?_⟩
  have he' : (A.comp B) ∘ (f ∘ g) =ᶠ[𝓝 z] A := by
    filter_upwards [hz'] with y hy
    exact (he (g y)).symm.trans (congrArg A hy)
  have hder := ((A.comp B).hasFDerivAt.comp z hF).unique
    (A.hasFDerivAt.congr_of_eventuallyEq he')
  rw [hF.fderiv]
  exact kernel ((composite_dimension _ _).trans (hm _ hu))
    (B := B) (fun u => DFunLike.congr_fun hder u) hv

end Defect

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem smooth_injection_dim {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) {f : X → Y}
    (hc : ContDiffOn ℝ 1 f U) (hi : Set.InjOn f U) :
    finrank ℝ X ≤ finrank ℝ Y := by
  obtain ⟨p,hp,hm⟩ := Defect.maximum hne (fderiv ℝ f)
  have hd := (hc.contDiffAt (ho.mem_nhds hp)).differentiableAt_one.hasFDerivAt
  exact LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ f p).toLinearMap)
    (Defect.straighten ho hp hc hd hm hi)

end Gravity.Plane

