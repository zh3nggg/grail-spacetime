import Gpt.GravityLineRange

/-!
For a single launch the difference between two arrival phases
is a positive definite quadratic form in the source position.
Consequently any failure after fixed-phase recovery puts the
entire array on one ellipsoid.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {L : Set (Sender n)} {T : Set ℝ}

/-- The algebraic condition of lying on a translated ellipsoid.
For a full affine span its squared radius is necessarily positive. -/
def OnEllipsoid (S : Set (FieldVec n)) : Prop :=
  ∃ (M : Mat n) (k : ℝ) (r : FieldVec n), M.IsSymm ∧
    (∀ x : FieldVec n, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) ∧
    ∀ x ∈ S, x ⬝ᵥ (M *ᵥ x) = k + x ⬝ᵥ r

theorem arrival_matrix (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) :
    ∃ M : Mat n, M.IsSymm ∧ ∀ z : FieldVec n,
      flight (Reach (g D)) a b z 0 = z ⬝ᵥ (M *ᵥ z) := by
  choose Y hY h₀ h₁ using
    (fun i : Fin n => field_endpoints hd hab (ha _ _) (basis i) 0)
  let A : Mat n := Matrix.of fun i j => deriv (Y i) a j
  have hw (i : Fin n) (Z : ℝ → FieldVec n) (hZ : GlobalField D Z) (hc : Z b = 0) :
      Z a ⬝ᵥ deriv (Y i) a = deriv Z a i := by
    have hh := flight_wronskian hs hZ (hY i) a b
    rw [h₀,h₁,hc,basis_dot,zero_dotProduct,zero_dotProduct,sub_zero,sub_eq_zero] at hh
    exact hh
  refine ⟨(-(2:ℝ)⁻¹) • A,?_,?_⟩
  · unfold Matrix.IsSymm
    ext i j
    have hh := hw j (Y i) (hY i) (h₁ i)
    rw [h₀,basis_dot] at hh
    simp only [A,Matrix.smul_apply,Matrix.transpose_apply,Matrix.of_apply,hh]
  intro z
  obtain ⟨Z,hZ,hz,he⟩ := field_endpoints hd hab (ha _ _) z 0
  have hh : A *ᵥ z = deriv Z a := by
    funext i
    change deriv (Y i) a ⬝ᵥ z = deriv Z a i
    rw [dotProduct_comm,← hz,hw i Z hZ he]
  rw [flight_action hd hb hZ hab hz he,zero_dotProduct,smul_mulVec,hh,dotProduct_smul,
    smul_eq_mul]
  ring

theorem delay_gap_matrix (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hbc : b < c) :
    ∃ M : Mat n, M.IsSymm ∧ (∀ x : FieldVec n, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) ∧
      ∀ z : FieldVec n, flight (Reach (g D)) a b z 0 -
        flight (Reach (g D)) a c z 0 = z ⬝ᵥ (M *ᵥ z) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  obtain ⟨A,hA,h₁⟩ := arrival_matrix hd hs hb ha hab
  obtain ⟨C,hC,h₂⟩ := arrival_matrix hd hs hb ha (hab.trans hbc)
  have he (z : FieldVec n) : flight (Reach (g D)) a b z 0 -
      flight (Reach (g D)) a c z 0 = z ⬝ᵥ ((A-C) *ᵥ z) := by
    rw [h₁,h₂,sub_mulVec,dotProduct_sub]
  exact ⟨A-C,hA.sub hC,fun x hx => by
    rw [← he]
    exact sub_pos.mpr (flight_falls hd hs hb ha hab hbc hx),he⟩

theorem AffineRead.ellipsoid (h : AffineRead D S a b c) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (hbc : b < c) : OnEllipsoid S := by
  obtain ⟨A,hA,hp,hq⟩ := delay_gap_matrix hd hs ha hab hbc
  obtain ⟨k,r,h⟩ := h
  exact ⟨A,k,r,hA,hp,fun x hx => (hq x).symm.trans (h x hx)⟩

theorem resolves_of_no_ellipsoid (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hf : FullSites S) (he : ¬ OnEllipsoid S) (a : ℝ) :
    ResolvesOver D (launch a S) (Ioi a) := by
  apply (launch_range_iff hd hs ha nonempty_Ioi (fun _ ht => ht)).mpr
  exact ⟨hf,fun _ hb _ _ hbc h => he (h.ellipsoid hd hs ha hb hbc)⟩

end Gravity.Plane
