import Gpt.GravityPointCoupling
import Gpt.GravityAuditStationCard

/-!
Exactly one standard transverse site is absent. In four spacetime
dimensions the criterion is a single off-diagonal entry somewhere
strictly before the receiving phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {a b : ℝ} {M : Mat n}

def omitSite (j : Fin n) : Set (FieldVec n) :=
  {x | x = 0 ∨ ∃ i : Fin n, i ≠ j ∧ x = basis i}

theorem omit_hyperplane (j : Fin n) : HyperplaneSites (omitSite j) (basis j) := by
  refine ⟨Or.inl rfl,?_,?_⟩
  · intro h
    exact marker_ne_origin j (Subtype.ext h)
  intro z
  constructor
  · intro h
    refine ⟨z j,?_⟩
    funext i
    by_cases hij : i = j
    · subst i
      simp [basis]
    · have he := h (basis i) (Or.inr ⟨i,hij,rfl⟩)
      rw [basis_dot] at he
      simp [basis,he,hij]
  · rintro ⟨c,rfl⟩ x (rfl|⟨i,hij,rfl⟩)
    · rw [zero_dotProduct]
    · rw [basis_dot]
      simp [basis,hij]

theorem preserved_basis_iff (M : Mat n) (j : Fin n) :
    Preserved M (basis j) ↔ ∀ i, i ≠ j → M i j = 0 := by
  constructor
  · rintro ⟨c,hc⟩ i hi
    simpa [basis,Matrix.mulVec_single,hi] using congrFun hc i
  · intro h
    refine ⟨M j j,?_⟩
    funext i
    by_cases hi : i = j
    · subst i
      simp [basis,Matrix.mulVec_single]
    · simp [basis,Matrix.mulVec_single,h i hi,hi]

theorem omitted_phase_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (j : Fin n) (b : ℝ) :
    ResolvesAt D (omitSite j) b ↔ ∃ t < b, ∃ i, i ≠ j ∧ D t i j ≠ 0 := by
  rw [hyperplane_resolves_iff (omit_hyperplane j) hd hs ha b]
  simp only [preserved_basis_iff,not_forall,exists_prop]

theorem omitted_all_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (j : Fin n) :
    Function.Injective (pastSample D (omitSite j)) ↔
      ∀ b, ∃ t < b, ∃ i, i ≠ j ∧ D t i j ≠ 0 := by
  rw [injective_iff_all_phases ⟨_,(omit_hyperplane j).1⟩ hd]
  exact forall_congr' (omitted_phase_iff hd hs ha j)

def twoSites : Set (FieldVec 2) := {0,basis 0}

theorem twoSites_eq : twoSites = omitSite (1 : Fin 2) := by
  ext x
  constructor
  · rintro (rfl|hx)
    · exact Or.inl rfl
    · exact Or.inr ⟨0,by decide,hx⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact Or.inl rfl
    · have h₀ : i = 0 := by omega
      exact Or.inr (congrArg basis h₀)

theorem two_sites_iff {D : ℝ → Mat 2} (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (b : ℝ) :
    ResolvesAt D twoSites b ↔ ∃ t < b, D t 0 1 ≠ 0 := by
  rw [twoSites_eq,omitted_phase_iff hd hs ha]
  constructor
  · rintro ⟨t,ht,i,hi,hh⟩
    have he : i = 0 := by omega
    exact ⟨t,ht,he ▸ hh⟩
  · rintro ⟨t,ht,hh⟩
    exact ⟨t,ht,0,by decide,hh⟩

theorem two_sites_all_iff {D : ℝ → Mat 2} (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    Function.Injective (pastSample D twoSites) ↔ ∀ b, ∃ t < b, D t 0 1 ≠ 0 := by
  rw [injective_iff_all_phases ⟨0,Or.inl rfl⟩ hd]
  exact forall_congr' (two_sites_iff hd hs ha)

end Gravity.Plane
