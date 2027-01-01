import Gpt.GravityPointFrame
import Gpt.GravityPointPast

/-!
Sharp failure of ambient identification in a proper affine
hyperplane. In flat spacetime the ambiguity comes from a global
affine isometry fixing every sampled event, not just from two
coincidental numerical travel times.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {x z : FieldVec n}

def mirror (z : FieldVec n) : Mat n :=
  1 - (2/(z ⬝ᵥ z)) • Matrix.vecMulVec z z

theorem mirror_apply (z x : FieldVec n) :
    mirror z *ᵥ x = x - (2/(z ⬝ᵥ z)*(z ⬝ᵥ x)) • z := by
  rw [mirror,sub_mulVec,one_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec]
  funext i
  simp [mul_comm,mul_assoc]

theorem mirror_dot (hz : z ≠ 0) (x y : FieldVec n) :
    (mirror z *ᵥ x) ⬝ᵥ (mirror z *ᵥ y) = x ⬝ᵥ y := by
  have hn : z ⬝ᵥ z ≠ 0 := mt dotProduct_self_eq_zero.mp hz
  simp only [mirror_apply,sub_dotProduct,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,dotProduct_comm x z]
  field_simp
  ring

theorem mirror_orthogonal (hz : z ≠ 0) : (mirror z)ᵀ * mirror z = 1 := by
  ext i j
  have hh := inFrame_dot (mirror z) 1 (basis i) (basis j)
  rw [mul_one,one_mulVec,mirror_dot hz,basis_dot,basis_dot] at hh
  by_cases h : i = j
  · subst j
    simpa [basis,Matrix.mulVec_single] using hh
  · simpa [basis,Matrix.mulVec_single,h] using hh

theorem mirror_fixed (hx : x ⬝ᵥ z = 0) : mirror z *ᵥ x = x := by
  rw [mirror_apply,dotProduct_comm z x,hx,mul_zero,zero_smul,sub_zero]

theorem mirror_reversed (hz : z ≠ 0) : mirror z *ᵥ z = -z := by
  rw [mirror_apply,div_mul_cancel₀ _ (mt dotProduct_self_eq_zero.mp hz),two_smul]
  abel

theorem mirror_flat (Q : Mat n) (hQ : Qᵀ * Q = 1) (a : FieldVec n) (p q : Point n) :
    Reach (g 0) p q ↔ Reach (g 0) (spatial Q a p) (spatial Q a q) := by
  have ht : ∀ t, ((0 : ℝ → Mat n) t).IsSymm := fun _ => by simp [Matrix.IsSymm]
  have hi := spatial_reach ht hQ (a := a) (by simp) p q
  have h₀ : inFrame Q (0 : ℝ → Mat n) = 0 := by funext t; simp [inFrame]
  rwa [h₀] at hi

theorem flat_invisible_symmetry (hn : S.Nonempty) (hf : ¬ FullSites S) :
    ∃ (Q : Mat n) (a : FieldVec n), Qᵀ * Q = 1 ∧
      (∀ r : Record S, spatial Q a (event r) = event r) ∧
      (∃ p : Point n, spatial Q a p ≠ p) ∧
      (∀ p q : Point n, Reach (g 0) p q ↔ Reach (g 0) (spatial Q a p) (spatial Q a q)) := by
  unfold FullSites at hf
  have hh := mt (And.intro hn) hf
  push Not at hh
  obtain ⟨z,hz,h₀⟩ := hh
  obtain ⟨o,ho⟩ := hn
  let Q := mirror z
  let a := o - Q *ᵥ o
  have hQ : Qᵀ * Q = 1 := mirror_orthogonal h₀
  refine ⟨Q,a,hQ,?_,?_,mirror_flat _ hQ _⟩
  · intro r
    have hr : Q *ᵥ (r.1.val - o) = r.1.val - o := mirror_fixed (hz _ r.1.property _ ho)
    rw [mulVec_sub] at hr
    have h₁ : Q *ᵥ r.1.val + a = r.1.val := by
      unfold a
      rw [show Q *ᵥ r.1.val + (o-Q *ᵥ o) = Q *ᵥ r.1.val - Q *ᵥ o + o by abel,
        hr,sub_add_cancel]
    rw [spatial_eq]
    change co _ _ (Q *ᵥ r.1.val + a) = _
    rw [h₁]
    rfl
  · refine ⟨co 0 0 (o+z),?_⟩
    intro he
    rw [spatial_eq,trans_co,mulVec_add] at he
    have h₁ := congrArg trans he
    have h₂ : Q *ᵥ z = -z := mirror_reversed h₀
    rw [trans_co,trans_co,h₂] at h₁
    unfold a at h₁
    have h₃ : z + z = 0 := by
      calc
        _ = (o+z)-(Q *ᵥ o + -z + (o - Q *ᵥ o)) := by abel
        _ = 0 := sub_eq_zero.mpr h₁.symm
    have h₄ : (2 : ℝ) • z = 0 := (two_smul _ _).trans h₃
    exact h₀ ((smul_eq_zero.mp h₄).resolve_left two_ne_zero)

theorem flat_past_injective_iff (S : Set (FieldVec n)) :
    Function.Injective (pastSample 0 S) ↔ FullSites S := by
  constructor
  · intro h
    by_cases hn : S.Nonempty
    · by_contra hf
      obtain ⟨Q,a,_,hr,⟨p,hp⟩,ht⟩ := flat_invisible_symmetry hn hf
      apply hp
      apply h
      ext r
      exact ((ht (event r) p).trans (by rw [hr]; rfl)).symm
    · have he : pastSample 0 S (axis n 0) = pastSample 0 S (axis n 1) := by
        ext r
        exact (hn ⟨_,r.1.property⟩).elim
      exact (zero_ne_one (congrFun (h he) u)).elim
  · exact past_separates (D := 0) continuous_const (fun _ => by simp [Matrix.IsSymm])

theorem universal_past_iff (S : Set (FieldVec n)) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      Function.Injective (pastSample D S)) ↔ FullSites S :=
  ⟨fun h => (flat_past_injective_iff S).mp
    (h 0 continuous_const (fun _ => by simp [Matrix.IsSymm])),
    fun h _ hd hs => past_separates hd hs h⟩

end Gravity.Plane
