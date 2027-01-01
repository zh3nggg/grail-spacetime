import Gpt.GravityPlaneFull

/-!
The transverse system has a unique trajectory on any finite open
interval, without a uniform bound on the profile over the real line.
The u-speed is constant for every complete geodesic.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff NNReal

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {a b s : ℝ}

theorem scalar_unique {f g h : ℝ → ℝ} (hi : s ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (h t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (h t) t)
    (he : f s = g s) : EqOn f g (Ioo a b) := by
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv.trans (hg t ht).deriv.symm) hi he

theorem u_speed (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t) (s t : ℝ) :
    V s u = V t u := by
  have hh (r : ℝ) := ((geodesic_iff hd hs).mp (hg r)).2.1
  exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun r _ => (hh r).differentiableAt.differentiableWithinAt)
    (fun r _ => (hh r).deriv) (mem_univ s) (mem_univ t)

theorem u_position (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t) (s t : ℝ) :
    P t u = P s u + (t-s) * V s u := by
  have hp (r : ℝ) : HasDerivAt (fun x => P x u) (V s u) r := by
    rw [u_speed hd hs hg s r]
    exact (point_rate_iff.mp (hg r).1).1
  have hq (r : ℝ) : HasDerivAt (fun x => P s u + (x-s)*V s u) (V s u) r := by
    simpa using! (((hasDerivAt_id' r).sub_const s).mul_const (V s u)).const_add (P s u)
  exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun r _ => (hp r).differentiableAt.differentiableWithinAt)
    (fun r _ => (hq r).differentiableAt.differentiableWithinAt)
    (fun r _ => (hp r).deriv.trans (hq r).deriv.symm)
    (mem_univ s) (by simp) (mem_univ t)

theorem field_local_unique {f g : ℝ → FieldState n} (hi : s ∈ Ioo a b)
    (hc : ContinuousOn D (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (fieldSystem D t (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (fieldSystem D t (g t)) t)
    (he : f s = g s) : EqOn f g (Ioo a b) := by
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hi.1.trans hi.2).le) hc.norm
  let K := max 1 ‖D r‖
  have hk : 1 ≤ K := le_max_left _ _
  let M : ℝ≥0 := ⟨K,zero_le_one.trans hk⟩
  have hl (t : ℝ) (ht : t ∈ Ioo a b) :
      LipschitzOnWith M (fieldSystem D t) univ := by
    apply LipschitzWith.lipschitzOnWith
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]
    apply max_le
    · exact (norm_snd_le (x-y)).trans (le_mul_of_one_le_left (norm_nonneg _) hk)
    · change ‖-(D t *ᵥ x.1) - -(D t *ᵥ y.1)‖ ≤ _
      rw [neg_sub_neg,norm_sub_rev,← Matrix.mulVec_sub]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul ((hr (Ioo_subset_Icc_self ht)).trans (le_max_right _ _))
          (norm_fst_le (x-y)) (norm_nonneg _) (zero_le_one.trans hk))
  exact ODE_solution_unique_of_mem_Ioo (v := fieldSystem D) (s := fun _ => univ)
    hl hi (fun t ht => ⟨hf t ht,trivial⟩) (fun t ht => ⟨hg t ht,trivial⟩) he

end Gravity.Plane
