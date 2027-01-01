import Gpt.GravityAffineScale

/-!
Covariance under affine clocks. The zero-speed case is included
by a separate calculation, with pointwise zero tidal matrix.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Filter MeasureTheory Set Module
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {c d : ℝ}

theorem scaled_eigen {M N : Mat n} (hm : M.IsHermitian) (hn : N.IsHermitian)
    (hc : 0 < c) (he : N = c • M) (j : Fin (Fintype.card (Fin n))) :
    hn.eigenvalues₀ j = c * hm.eigenvalues₀ j := by
  apply le_antisymm
  · rw [mul_comm,← div_le_iff₀ hc]
    obtain ⟨S,hS,h⟩ := (kHigh_iff_eigenvalue hn j).mpr (le_refl _)
    refine (kHigh_iff_eigenvalue hm j).mp ⟨S,hS,fun x hx => ?_⟩
    have hh := h x hx
    conv at hh => rhs; rw [he,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    rw [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm _ c]
    exact hh
  · obtain ⟨S,hS,h⟩ := (kHigh_iff_eigenvalue hm j).mpr (le_refl _)
    refine (kHigh_iff_eigenvalue hn j).mp ⟨S,hS,fun x hx => ?_⟩
    rw [he,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x hx) hc.le

theorem affine_read (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hz : E = changeClock c d D)
    (j : Fin (Fintype.card (Fin n))) (p : ℝ × ℝ) :
    spectralCut he ht j p =
      ((|c| : ℝ) : EReal) * spectralCut hd hs j (changeEnds c d p) := by
  unfold spectralCut
  rw [← EReal.coe_mul]
  congr 1
  by_cases hc : c = 0
  · rw [hc,abs_zero,zero_mul]
    apply scalar_eigen
    simp [mCut,hz,changeClock,hc]
  apply scaled_eigen _ _ (abs_pos.mpr hc)
  rw [hz,changeClock_cut D hc]
 
theorem affine_values (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hz : E = changeClock c d D) :
    (∀ x, canonical E x = ((|c| : ℝ) : EReal) * canonical D x) ∧
    ∀ j, canonicalLevel he ht j = ((|c| : ℝ) : EReal) * canonicalLevel hd hs j := by
  constructor
  · intro x
    rw [hz]
    by_cases hc : c = 0
    · have hzero : projectedCut (changeClock c d D) x = fun _ => 0 := by
        funext p
        simp [hc,projectedCut,mCut,changeClock]
      rw [canonical,hzero,liminf_const]
      simp [hc]
    exact canonical_changeClock hd hs ha hc d x
  intro j
  have hh : spectralCut he ht j =
      fun p => ((|c| : ℝ) : EReal) * (spectralCut hd hs j ∘ changeEnds c d) p :=
    funext (affine_read hd hs he ht hz j)
  unfold canonicalLevel
  rw [hh]
  by_cases hc : c = 0
  · simp [hc,liminf_const]
  have hl := ((canonicalLevel_limit hd hs ha j).1).comp (changeEnds_tendsto hc d)
  exact (EReal.Tendsto.const_mul (a := ((|c| : ℝ) : EReal)) hl
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).liminf_eq

end Gravity.Parallel

namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n}

theorem ray_clock (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t) :
    rayTidal (g D) (inverse D) P V = changeClock (V 0 u) (P 0 u) D := by
  rw [rayTidal_eq hd hs]
  funext t
  rw [rayMatrix,u_position hd hs hg 0 t,u_speed hd hs hg t 0,changeClock]
  rw [sub_zero,mul_comm t,add_comm]

theorem ray_values (h : Observed D)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t) :
    ∃ r : Observed (rayTidal (g D) (inverse D) P V),
      (∀ x, canonical (rayTidal (g D) (inverse D) P V) x =
        ((|V 0 u| : ℝ) : EReal) * canonical D x) ∧
      ∀ j, r.level j = ((|V 0 u| : ℝ) : EReal) * h.level j := by
  have hd := h.smooth.differentiable (by simp)
  have he := ray_smooth h.smooth h.symm hg
  have ht : ∀ t, (rayTidal (g D) (inverse D) P V t).IsSymm := by
    rw [rayTidal_eq hd h.symm]
    exact rayMatrix_symm h.symm P V
  have ha := ((all_disconjugate_iff hd h.symm).mpr h.no_pair) P V hg
  have h' := (observed_iff _).mpr ⟨he,ht,fun a b =>
    mt (ray_conjugate_iff hd h.symm hg).mpr (ha a b)⟩
  exact ⟨h',affine_values h.smooth.continuous h.symm h.no_pair he.continuous ht
    (ray_clock hd h.symm hg)⟩

end Gravity.Plane
