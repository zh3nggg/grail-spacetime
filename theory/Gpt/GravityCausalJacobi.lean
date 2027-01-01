import Gpt.GravityGlobalBeam

/-!
Prescribing transverse data at one or two arbitrary instants.
The two-point interpolation uses the finite-interval fundamental
matrix and the segment-to-line extension theorem.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator ENat

variable {n : ℕ} {a b : ℝ} {D : ℝ → Mat n} {y z : ℝ → FieldVec n}

theorem field_initial (hd : Continuous D) (s : ℝ) (x v : FieldVec n) :
    ∃ y, GlobalField D y ∧ y s = x ∧ deriv y s = v := by
  obtain ⟨f,hf,hr⟩ := exists_global_state hd s (x,v)
  have he : HasDerivAt (fun t => (f t).1) (f s).2 s :=
    (ContinuousLinearMap.fst ℝ (FieldVec n) (FieldVec n)).hasFDerivAt.comp_hasDerivAt s (hr s)
  exact ⟨_,globalField_of_state hd hr,congrArg Prod.fst hf,he.deriv.trans (congrArg Prod.snd hf)⟩

theorem GlobalField.add (hy : GlobalField D y) (hz : GlobalField D z) :
    GlobalField D (fun t => y t + z t) := by
  refine ⟨hy.1.add hz.1,fun t => ?_⟩
  have he : deriv (fun s => y s + z s) = fun s => deriv y s + deriv z s :=
    funext fun s => (((hy.1.differentiable (by norm_num) s).hasDerivAt).fun_add
      (hz.1.differentiable (by norm_num) s).hasDerivAt).deriv
  rw [he,Matrix.mulVec_add,neg_add]
  exact (hy.2 t).fun_add (hz.2 t)

theorem GlobalField.smul (hy : GlobalField D y) (c : ℝ) :
    GlobalField D (fun t => c • y t) := by
  refine ⟨(contDiff_const (c := c)).smul hy.1,fun t => ?_⟩
  have he : deriv (fun s => c • y s) = fun s => c • deriv y s :=
    funext fun s => ((hy.1.differentiable (by norm_num) s).hasDerivAt.const_smul c).deriv
  rw [he,Matrix.mulVec_smul,← smul_neg]
  exact (hy.2 t).const_smul c

theorem field_endpoints (hd : Continuous D) (hab : a < b) (h : ¬ Conjugate D a b)
    (x z : FieldVec n) :
    ∃ y, GlobalField D y ∧ y a = x ∧ y b = z := by
  obtain ⟨y,hy,hx,_⟩ := field_initial hd a x 0
  obtain ⟨J,V,hJ⟩ := exists_vertex hd hab.le
  have hu : IsUnit (J b).det :=
    isUnit_iff_ne_zero.mpr (fun he => h (hJ.conjugate hab le_rfl he))
  let v := (J b)⁻¹ *ᵥ (z - y b)
  obtain ⟨w,hw,he⟩ := (hJ.field le_rfl v).extend hd hab
  have h₀ : w a = J a *ᵥ v := funext (he a (left_mem_Icc.mpr hab.le))
  have h₁ : w b = J b *ᵥ v := funext (he b (right_mem_Icc.mpr hab.le))
  refine ⟨_,hy.add hw,?_,?_⟩
  · simp [hx,h₀,hJ.1]
  · simp only [h₁,v,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
    abel

theorem GlobalField.C1 (hy : GlobalField D y) : ContDiff ℝ 1 y :=
  hy.1.of_le (by norm_num)

theorem GlobalField.velocity_C1 (hy : GlobalField D y) : ContDiff ℝ 1 (deriv y) := by
  have he := hy.1
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num] at he
  exact he.deriv'

end Gravity.Parallel
