import Gpt.GravityPlaneProjection
import Gpt.GravityAuditPlaneBranch
import Gpt.GravityAuditKernelModel

/-!
Between two distinct affine parameters. A nonzero transverse field
lifts by parallel transport, and projection loses no solutions with
two endpoint zeros. The zero-u-speed null generators are separate.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {a b : ℝ}

theorem lift_conjugate (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t) (hc : ∀ t, V t u ≠ 0)
    (h : Conjugate (rayMatrix D P V) a b) :
    rayConjugate (g D) (inverse D) P V a b := by
  obtain ⟨hab,Y,hY,ha,hb,i,t,ht,hne⟩ := h
  obtain ⟨y,hy,he⟩ := hY.extend (rayMatrix_cont hd.continuous hg) hab
  have dy (s : ℝ) : HasDerivAt y (deriv y s) s :=
    (hy.1.differentiable (by norm_num) s).hasDerivAt
  let J (s : ℝ) := lift (V s) (y s)
  let W (s : ℝ) := lift (V s) (deriv y s)
  have hj (s : ℝ) : covRate (g D) (inverse D) P V J W s :=
    lift_rate hd hs (hg s) (hc s) (dy s)
  have hj' (s : ℝ) : HasDerivAt J
      (W s - connection (g D) (inverse D) (P s) (V s) (J s)) s := hj s
  have hcont : Continuous J := continuous_iff_continuousAt.mpr fun s => (hj' s).continuousAt
  refine ⟨hab,J,⟨hcont.continuousOn,W,fun s _ => ⟨hj s,?_⟩⟩,?_,?_,t,ht,?_⟩
  · rw [show J s = lift (V s) (y s) from rfl,rayForce_lift_neg hd hs _ _ (hc s)]
    exact lift_rate hd hs (hg s) (hc s) (hy.2 s)
  · have hya : y a = 0 := funext (fun i => (he a (left_mem_Icc.mpr hab.le) i).trans (ha i))
    rw [show J a = lift (V a) (y a) from rfl,hya,lift_zero]
  · have hyb : y b = 0 := funext (fun i => (he b (right_mem_Icc.mpr hab.le) i).trans (hb i))
    rw [show J b = lift (V b) (y b) from rfl,hyb,lift_zero]
  · intro hn
    exact hne ((he t ht i).symm.trans (congrFun hn (w i)))

theorem ray_conjugate_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t) :
    rayConjugate (g D) (inverse D) P V a b ↔
      Conjugate (rayTidal (g D) (inverse D) P V) a b := by
  rw [rayTidal_eq hd hs]
  refine ⟨project_conjugate hd hs,fun h => ?_⟩
  apply lift_conjugate hd hs hg _ h
  intro t ht
  have hz (s : ℝ) : rayMatrix D P V s = 0 := by
    simp [rayMatrix,u_speed hd hs hg s t,ht]
  exact no_conjugate_of_nonpos (rayMatrix_cont hd.continuous hg)
    (fun s _ x => by simp [hz]) h

theorem generic_eval (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k : Point n) (x y : FieldVec n) :
    genericForm (g D) (inverse D) p k (generator n) (lift k x) (lift k y) (generator n) =
      -(k u)^4 * (x ⬝ᵥ (D (p u) *ᵥ y)) := by
  simp only [genericForm,curvature_form hd hs,wedgeU,generator,lift,trans_co,co,
    zero_smul,sub_zero,sub_self,smul_zero,zero_sub,zero_dotProduct,dotProduct_zero,
    Matrix.mulVec_smul,Matrix.mulVec_zero,Matrix.mulVec_neg,smul_dotProduct,
    dotProduct_neg,dotProduct_smul,smul_eq_mul,zero_mul,mul_zero,add_zero]
  simp [pair_formula,trans_co,co]
  ring

theorem ray_generic_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (h : nullRay (g D) (inverse D) P V) :
    rayGeneric (g D) (inverse D) P V ↔ ∃ t, rayTidal (g D) (inverse D) P V t ≠ 0 := by
  rw [rayTidal_eq hd hs]
  constructor
  · intro hgen
    have hc := generic_u_ne_zero hd hs h hgen
    obtain ⟨t,x,y,z,r,he⟩ := hgen
    refine ⟨t,fun hz => he ?_⟩
    have hh : D (P t u) = 0 := (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (hc t))
    simp [genericForm,curvature_form hd hs,hh]
  · rintro ⟨t,ht⟩
    by_contra hn
    apply ht
    ext i j
    have hc : V t u ≠ 0 := fun h₀ => ht (by simp [rayMatrix,h₀])
    have he : genericForm (g D) (inverse D) (P t) (V t) (generator n)
        (lift (V t) (Pi.single i 1)) (lift (V t) (Pi.single j 1)) (generator n) = 0 :=
      Classical.byContradiction fun h₁ => hn ⟨t,_,_,_,_,h₁⟩
    rw [generic_eval hd hs] at he
    have hh : D (P t u) i j = 0 := by simpa [hc] using he
    simp [rayMatrix,hh]

end Gravity.Plane
