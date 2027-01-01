import Gpt.GravityPointVariation

/-!
The transverse sites need not be isolated. Add a constant
transverse shift plus a term linear in the phase, compensating
the mixed velocity by a vertical term. The only change in the
causal inequality is a multiple of the squared phase speed.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {c d m b : ℝ} {p q : Point n}

abbrev Glide (n : ℕ) := Variation × FieldVec n × FieldVec n

def glideLinear (c m : ℝ) (H : FieldVec n) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (c*p u) (c⁻¹*(p v + H ⬝ᵥ trans p) + m*p u)
      (trans p + p u • H)
    map_add' := by
      intro x y
      have hh : trans (x+y) = trans x + trans y := rfl
      funext i
      cases i with
      | u => simp [co,mul_add]
      | v => simp only [co,Pi.add_apply,hh,dotProduct_add]; ring
      | w i => simp [co,trans]; ring
    map_smul' := by
      intro a x
      have hh : trans (a • x) = a • trans x := rfl
      funext i
      cases i with
      | u => simp [co,mul_left_comm]
      | v => simp only [co,Pi.smul_apply,hh,dotProduct_smul,smul_eq_mul,RingHom.id_apply]; ring
      | w i => simp [co,trans]; ring }

def glide (z : Glide n) (b : ℝ) (p : Point n) : Point n :=
  glideLinear z.1.1 z.1.2.2 z.2.1 p + co z.1.2.1 b z.2.2

theorem glide_eq (c d m b : ℝ) (H X : FieldVec n) (p : Point n) :
    glide ((c,d,m),H,X) b p = co (c*p u+d) (c⁻¹*(p v + H ⬝ᵥ trans p)+m*p u+b)
      (trans p + p u • H + X) := by
  funext i
  cases i <;> rfl

def glideCost (D : ℝ → Mat n) (z : Glide n) (p : Point n) : ℝ :=
  z.1.1^2 * profile D (co (z.1.1*p u+z.1.2.1) 0 (trans p + p u • z.2.1 + z.2.2))
    - profile D p - 2*z.1.1*z.1.2.2 + z.2.1 ⬝ᵥ z.2.1

theorem glideCost_cont (hd : Continuous D) :
    Continuous (fun z : Glide n × Point n => glideCost D z.1 z.2) := by
  simp only [glideCost,profile,co,trans_co]
  have hc : Continuous (fun z : Glide n × Point n => trans z.2) :=
    continuous_pi fun i => (continuous_apply (w i)).comp continuous_snd
  have he : Continuous (fun z : Glide n × Point n => D (z.1.1.1 * z.2 u + z.1.1.2.1)) :=
    hd.comp (by fun_prop)
  have hu : Continuous (fun z : Glide n × Point n => D (z.2 u)) := hd.comp (by fun_prop)
  have hw : Continuous (fun z : Glide n × Point n =>
      trans z.2 + z.2 u • z.1.2.1 + z.1.2.2) :=
    (hc.add (((continuous_apply u).comp continuous_snd).smul continuous_fst.snd.fst)).add
      continuous_fst.snd.snd
  exact (((((continuous_fst.fst.fst.pow 2).mul (hw.dotProduct (he.matrix_mulVec hw)).neg).sub
    (hc.dotProduct (hu.matrix_mulVec hc)).neg)).sub
      ((continuous_const.mul continuous_fst.fst.fst).mul continuous_fst.fst.snd.snd)).add
        (continuous_fst.snd.fst.dotProduct continuous_fst.snd.fst)

theorem glide_pair (D : ℝ → Mat n) (hc : 0 < c) (d m b : ℝ) (H X : FieldVec n)
    (p k : Point n) :
    pair (g D) (glide ((c,d,m),H,X) b p) (glideLinear c m H k) (glideLinear c m H k) =
      pair (g D) p k k + glideCost D ((c,d,m),H,X) p * (k u)^2 := by
  rw [glide_eq,pair_formula,pair_formula]
  change profile D (co _ _ _) * (c*k u) * (c*k u) -
    (c*k u)*(c⁻¹*(k v+H ⬝ᵥ trans k)+m*k u) - (c⁻¹*(k v+H ⬝ᵥ trans k)+m*k u)*(c*k u) +
    (trans k+k u • H) ⬝ᵥ (trans k+k u • H) = _
  have hx : (trans k+k u • H) ⬝ᵥ (trans k+k u • H) =
      trans k ⬝ᵥ trans k + 2*k u*(H ⬝ᵥ trans k) + (k u)^2*(H ⬝ᵥ H) := by
    simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm (trans k) H]
    ring
  rw [hx]
  simp only [glideCost,profile,co,trans_co]
  field_simp
  ring

theorem Reach.glide (h : Reach (g D) p q) (hd : Continuous D) (hm : 0 < m) :
    ∀ᶠ z : Glide n in 𝓝 ((1,0,m),0,0), ∀ b,
      Reach (g D) (Plane.glide z b p) (Plane.glide z b q) := by
  obtain ⟨a,r,P,har,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  let U := {z : Glide n × Point n | glideCost D z.1 z.2 < 0}
  have hu : IsOpen U := isOpen_lt (glideCost_cont hd) continuous_const
  have hx (y : Point n) (_ : y ∈ P '' uIcc a r) : (((1,0,m),0,0),y) ∈ U := by
    simp [U,glideCost,profile,trans_co,co,hm]
  have hp : ∀ᶠ z : Glide n in 𝓝 ((1,0,m),0,0), 0 < z.1.1 :=
    continuous_fst.fst.continuousAt.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [compact_eventually hK hu hx,hp] with z hz hc
  intro b
  let L := Plane.glide z b
  let T := glideLinear z.1.1 z.1.2.2 z.2.1
  have hl : ContDiff ℝ 1 L := T.contDiff.add contDiff_const
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hl.locallyLipschitz.locallyLipschitzOn
  refine ⟨a,r,L ∘ P,har,rfl,rfl,hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc] with t hs hm'
  obtain ⟨k,hk,hv⟩ := hs
  have hn : glideCost D z (P t) < 0 :=
    hz _ (mem_image_of_mem P (show t ∈ uIcc a r by rwa [uIcc_of_le har]))
  refine ⟨T k,((T.hasFDerivAt).comp_hasDerivAt t hk).add_const _,?_,?_,?_⟩
  · exact mul_nonneg hc.le hv.1
  · rw [Function.comp_apply]
    change pair (g D) (Plane.glide (z.1,z.2.1,z.2.2) b (P t)) (glideLinear _ _ _ k)
      (glideLinear _ _ _ k) ≤ 0
    rw [glide_pair D hc]
    exact add_nonpos hv.2.1 (mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg _))
  · intro h₀
    have hu : k u = 0 := (mul_eq_zero.mp h₀).resolve_left hc.ne'
    change 0 ≤ z.1.1⁻¹*(k v+z.2.1 ⬝ᵥ trans k) + z.1.2.2*k u
    rw [hu,mul_zero,add_zero,hv.vertical hu,dotProduct_zero,add_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hv.2.2 hu)

end Gravity.Plane
