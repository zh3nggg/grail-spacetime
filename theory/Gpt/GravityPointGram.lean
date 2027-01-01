import Gpt.GravityPointEdges
import Gpt.GravityPointAngle
import Gpt.GravityAuditStationCard

/-!
The unknown order isomorphism of phases disappears after a product
identity on pairs of matrix entries. At one phase, its limiting
identity constrains the positions of all target markers to form
a scaled orthogonal frame. No derivative of the clock is taken.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {φ : ℝ ≃o ℝ}
  {V : Station n → FieldVec m} {A : SheetMap n}

theorem Alignment.gram (h : Alignment D E (fun x : Station n => x.val) V A)
    (hp : ∀ x p, (A x p).1 = φ p.1) (hv : V (origin n) = 0)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (i j k : Fin n) :
    V (marker j) ⬝ᵥ V (marker i) =
      (basis j ⬝ᵥ basis i) * (V (marker k) ⬝ᵥ V (marker k)) := by
  obtain ⟨c,_,hh⟩ := h.comparison hp hv k hd hs he ht
  let X (i j : Fin n) (t : ℝ) :=
    (t-0) * crossDelay (flight (Reach (g D))) (basis i) (basis j) 0 t
  let Y (i j : Fin n) (t : ℝ) :=
    (φ t-φ 0) * crossDelay (flight (Reach (g E))) (V (marker i)) (V (marker j)) (φ 0) (φ t)
  have hc : Tendsto φ (𝓝[>] 0) (𝓝[>] φ 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      φ.continuous.continuousWithinAt (Eventually.mono self_mem_nhdsWithin
        (fun _ hw => φ.strictMono hw))
  have hX (i j : Fin n) : Tendsto (X i j) (𝓝[>] 0) (𝓝 (-(basis j ⬝ᵥ basis i))) :=
    cross_angle hd hs 0 _ _
  have hY (i j : Fin n) : Tendsto (Y i j) (𝓝[>] 0) (𝓝 (-(V (marker j) ⬝ᵥ V (marker i)))) :=
    (cross_angle he ht (φ 0) (V (marker i)) (V (marker j))).comp hc
  have heq : (fun t => X k k t * Y i j t) =ᶠ[𝓝[>] 0] (fun t => X i j t * Y k k t) := by
    filter_upwards [hh 0] with t h₀
    unfold X Y
    rw [h₀ k k,h₀ i j]
    ring
  have h₁ := tendsto_nhds_unique (((hX k k).mul (hY i j)).congr' heq) ((hX i j).mul (hY k k))
  have h₂ : basis k ⬝ᵥ basis k = 1 := by rw [basis_dot]; simp [basis]
  simpa only [neg_mul_neg,h₂,one_mul] using h₁

def placedFrame (V : Station n → FieldVec m) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => V (marker j) i

theorem placedFrame_apply (hv : V (origin n) = 0) (x : Station n) :
    placedFrame V *ᵥ x.val = V x := by
  rcases station_cases x with rfl|⟨j,rfl⟩
  · exact (Matrix.mulVec_zero _).trans hv.symm
  · change placedFrame V *ᵥ basis j = V (marker j)
    funext i
    simp [placedFrame,basis,Matrix.mulVec,dotProduct_single]

theorem Alignment.orthogonal (h : Alignment D E (fun x : Station n => x.val) V A)
    (hp : ∀ x p, (A x p).1 = φ p.1) (hv : V (origin n) = 0)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hu : ∃ x, V x ⬝ᵥ V x = 1) : (placedFrame V)ᵀ * placedFrame V = 1 := by
  obtain ⟨x,hx⟩ := hu
  rcases station_cases x with rfl|⟨k,rfl⟩
  · simp [hv] at hx
  ext i j
  have hh := h.gram hp hv hd hs he ht j i k
  rw [hx,mul_one,basis_dot] at hh
  change V (marker i) ⬝ᵥ V (marker j) = (1 : Mat n) i j
  rw [hh]
  by_cases hij : i = j
  · subst j
    simp [basis]
  · simp [basis,hij]

end Gravity.Plane
