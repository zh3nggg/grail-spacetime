import Gpt.GravityCausalAffine

/-!
Arbitrary focused waves need not have closed reachability.
Nevertheless, any strictly positive vertical allowance makes a
given causal path robust to small changes of both endpoint clocks
at fixed transverse positions. An affine variation works directly
on absolutely continuous paths, also along their vertical pieces.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {c d m b : ℝ} {p q : Point n}

theorem compact_eventually {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hK : IsCompact K) {U : Set (X × Y)}
    (hu : IsOpen U) (hx : ∀ y ∈ K, (x,y) ∈ U) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, (z,y) ∈ U := by
  have hh : ({x} : Set X) ×ˢ K ⊆ U := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    exact (show z = x from hz).symm ▸ hx y hy
  obtain ⟨V,W,hv,_,h₁,h₂,hvw⟩ :=
    generalized_tube_lemma isCompact_singleton hK hu hh
  filter_upwards [hv.mem_nhds (h₁ (mem_singleton x))] with z hz
  exact fun y hy => hvw ⟨hz,h₂ hy⟩

def tilt (n : ℕ) (c m : ℝ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (c*p u) (c⁻¹*p v + m*p u) (trans p)
    map_add' := by intro x y; funext i; cases i <;> simp [co,trans,mul_add]; ring
    map_smul' := by intro a x; funext i; cases i <;> simp [co,trans] <;> ring }

def vary (c d m b : ℝ) (p : Point n) : Point n :=
  tilt n c m p + co d b 0

theorem vary_eq (c d m b : ℝ) (p : Point n) :
    vary c d m b p = co (c*p u+d) (c⁻¹*p v+m*p u+b) (trans p) := by
  funext i
  cases i with
  | u => rfl
  | v => rfl
  | w i => exact add_zero _

abbrev Variation := ℝ × ℝ × ℝ

def tiltCost (D : ℝ → Mat n) (z : Variation) (p : Point n) : ℝ :=
  z.1^2 * profile D (co (z.1*p u+z.2.1) 0 (trans p)) - profile D p - 2*z.1*z.2.2

theorem tiltCost_cont (hd : Continuous D) :
    Continuous (fun z : Variation × Point n => tiltCost D z.1 z.2) := by
  simp only [tiltCost,profile,co,trans_co]
  have hc : Continuous (fun z : Variation × Point n => trans z.2) :=
    continuous_pi fun i => (continuous_apply (w i)).comp continuous_snd
  have he : Continuous (fun z : Variation × Point n => D (z.1.1 * z.2 u + z.1.2.1)) :=
    hd.comp (by fun_prop)
  have hu : Continuous (fun z : Variation × Point n => D (z.2 u)) := hd.comp (by fun_prop)
  exact ((((continuous_fst.fst.pow 2).mul (hc.dotProduct (he.matrix_mulVec hc)).neg).sub
    (hc.dotProduct (hu.matrix_mulVec hc)).neg)).sub
      ((continuous_const.mul continuous_fst.fst).mul continuous_fst.snd.snd)

theorem vary_pair (D : ℝ → Mat n) (hc : 0 < c) (d m b : ℝ) (p k : Point n) :
    pair (g D) (vary c d m b p) (tilt n c m k) (tilt n c m k) =
      pair (g D) p k k + tiltCost D (c,d,m) p * (k u)^2 := by
  rw [vary_eq,pair_formula,pair_formula]
  change profile D (co _ _ (trans p)) * (c*k u) * (c*k u) -
    (c*k u)*(c⁻¹*k v+m*k u) - (c⁻¹*k v+m*k u)*(c*k u) + trans k ⬝ᵥ trans k = _
  simp only [tiltCost,profile,co,trans_co]
  field_simp
  ring

theorem Reach.vary (h : Reach (g D) p q) (hd : Continuous D) (hm : 0 < m) :
    ∀ᶠ z : Variation in 𝓝 (1,0,m), ∀ b, Reach (g D) (Plane.vary z.1 z.2.1 z.2.2 b p)
      (Plane.vary z.1 z.2.1 z.2.2 b q) := by
  obtain ⟨a,r,P,har,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  let U := {z : Variation × Point n | tiltCost D z.1 z.2 < 0}
  have hu : IsOpen U := isOpen_lt (tiltCost_cont hd) continuous_const
  have hx (y : Point n) (_ : y ∈ P '' uIcc a r) : ((1,0,m),y) ∈ U := by
    simp [U,tiltCost,profile,trans_co,co,hm]
  have hp : ∀ᶠ z : Variation in 𝓝 (1,0,m), 0 < z.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [compact_eventually hK hu hx,hp] with z hz hc
  intro b
  let L := Plane.vary (n := n) z.1 z.2.1 z.2.2 b
  have hl : ContDiff ℝ 1 L := (tilt n z.1 z.2.2).contDiff.add contDiff_const
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hl.locallyLipschitz.locallyLipschitzOn
  refine ⟨a,r,L ∘ P,har,rfl,rfl,hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc] with t hs hm'
  obtain ⟨k,hk,hv⟩ := hs
  have hn : tiltCost D z (P t) < 0 :=
    hz _ (mem_image_of_mem P (show t ∈ uIcc a r by rwa [uIcc_of_le har]))
  refine ⟨tilt n z.1 z.2.2 k,
    (((tilt n z.1 z.2.2).hasFDerivAt).comp_hasDerivAt t hk).add_const _,?_,?_,?_⟩
  · exact mul_nonneg hc.le hv.1
  · rw [Function.comp_apply]
    unfold L
    rw [vary_pair D hc]
    exact add_nonpos hv.2.1 (mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg _))
  · intro h₀
    have hu : k u = 0 := (mul_eq_zero.mp h₀).resolve_left hc.ne'
    change 0 ≤ z.1⁻¹*k v + z.2.2*k u
    rw [hu,mul_zero,add_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hv.2.2 hu)

end Gravity.Plane
