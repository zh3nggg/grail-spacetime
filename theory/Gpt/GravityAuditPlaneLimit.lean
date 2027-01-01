import Gpt.GravityMultiplicity

/-!
Compactness of orthonormal k-frames selects one plane for a nested
family of lower bounds. No continuity of the family in time is needed.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set
open scoped Matrix.Norms.Operator

variable {n k : ℕ} {c : ℝ} {M : ℝ → Mat n}

private abbrev Frame (n k : ℕ) := Fin k → EuclideanSpace ℝ (Fin n)

private def raw (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Vec n :=
  WithLp.linearEquiv 2 ℝ (Vec n)

private def mix (F : Frame n k) (v : Fin k → ℝ) : Vec n :=
  ∑ i, v i • raw n (F i)

private def frames (k : ℕ) (c : ℝ) (A : Mat n) : Set (Frame n k) :=
  {F | Orthonormal ℝ F} ∩ {F | ∀ v, c * (mix F v ⬝ᵥ mix F v) ≤ mix F v ⬝ᵥ (A *ᵥ mix F v)}

private theorem frames_closed (k : ℕ) (c : ℝ) (A : Mat n) :
    IsClosed (frames k c A) := by
  apply IsClosed.inter
  · simp only [orthonormal_iff_ite, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => ?_
    have he := (raw n).toLinearMap.continuous_of_finiteDimensional
    have hc : Continuous (fun F : Frame n k => mix F v) :=
      continuous_finsetSum _ (fun i _ => by
        have hi : Continuous (fun F : Frame n k => raw n (F i)) :=
          he.comp (continuous_apply (A := fun _ : Fin k => EuclideanSpace ℝ (Fin n)) i)
        exact hi.const_smul (v i))
    have hd : Continuous (fun F : Frame n k => A *ᵥ mix F v) :=
      A.mulVecLin.continuous_of_finiteDimensional.comp hc
    exact isClosed_le (continuous_const.mul (hc.dotProduct hc)) (hc.dotProduct hd)

private theorem frames_compact (k : ℕ) (c : ℝ) (A : Mat n) :
    IsCompact (frames k c A) := by
  refine (isCompact_closedBall (0 : Frame n k) 1).of_isClosed_subset (frames_closed k c A) ?_
  intro F hF
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (hF.1.norm_eq_one i).le

private theorem frames_nonempty {A : Mat n} (h : KHigh k c A) :
    (frames k c A).Nonempty := by
  obtain ⟨S,hS,h⟩ := h
  let T := S.map (raw n).symm.toLinearMap
  have ht : k ≤ finrank ℝ T := by
    change k ≤ finrank ℝ (S.map (raw n).symm.toLinearMap)
    rwa [LinearEquiv.finrank_map_eq]
  let e := stdOrthonormalBasis ℝ T
  let F : Frame n k := T.subtypeₗᵢ ∘ (e ∘ Fin.castLE ht)
  have ho : Orthonormal ℝ F :=
    (e.orthonormal.comp _ (Fin.castLE_injective ht)).comp_linearIsometry T.subtypeₗᵢ
  have he (i : Fin k) : raw n (F i) ∈ S := by
    have hmem : F i ∈ T := (e (Fin.castLE ht i)).property
    obtain ⟨x,hx,he⟩ := hmem
    rw [← he]
    simpa using hx
  refine ⟨F,ho,fun v => h (mix F v) ?_⟩
  exact S.sum_mem fun i _ => S.smul_mem (v i) (he i)

theorem common_high_plane (_hs : ∀ a ≥ 0, (M a).IsSymm)
    (ha : ∀ a ≥ 0, ∀ b ≥ a, ∀ x : Vec n, x ⬝ᵥ (M b *ᵥ x) ≤ x ⬝ᵥ (M a *ᵥ x))
    (hh : ∀ a ≥ 0, KHigh k c (M a)) :
    ∃ S : Plane n, k ≤ finrank ℝ S ∧
      ∀ a ≥ 0, ∀ x ∈ S, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M a *ᵥ x) := by
  let E (m : ℕ) := frames k c (M m)
  have dec : ∀ m, E (m+1) ⊆ E m := by
    intro m F h
    exact ⟨h.1,fun v => (h.2 v).trans (ha m (Nat.cast_nonneg _) ((m+1:ℕ):ℝ)
      (Nat.cast_le.mpr (Nat.le_succ m)) _)⟩
  obtain ⟨F,hF⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E dec
    (fun m => frames_nonempty (hh m (Nat.cast_nonneg _))) (frames_compact _ _ _)
    (fun _ => frames_closed _ _ _)
  have ho : Orthonormal ℝ F := (mem_iInter.mp hF 0).1
  have hi : LinearIndependent ℝ (raw n ∘ F) :=
    ho.linearIndependent.map_injOn (raw n).toLinearMap (raw n).injective.injOn
  refine ⟨Submodule.span ℝ (range (raw n ∘ F)),?_,?_⟩
  · rw [finrank_span_eq_card hi,Fintype.card_fin]
  · intro a ha' x hx
    obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    obtain ⟨m,hm⟩ := exists_nat_gt a
    exact ((mem_iInter.mp hF m).2 v).trans (ha a ha' m hm.le _)

end Gravity.Parallel
