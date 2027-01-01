import Gpt.GravityLineCore

/-!
For a fixed receiving phase b, the data map on the whole
(u=b) slice is injective precisely when, at every transverse
midpoint, the terminal velocities of the incoming transverse
Jacobi solutions affinely span the transverse space.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {Y : ℝ → FieldVec n} {L : Set (Sender n)}

/-- Used only with an earlier phase and no conjugate pairs. -/
def terminalVelocity (D : ℝ → Mat n) (b : ℝ) (x : FieldVec n)
    (l : Sender n) : FieldVec n := by
  classical
  exact if h : ∃ Z, GlobalField D Z ∧ Z l.1 = l.2 ∧ Z b = x then
    deriv h.choose b else 0

theorem terminal_eq (hd : Continuous D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (hy : GlobalField D Y) (h₁ : Y a = y) (h₂ : Y b = x) :
    terminalVelocity D b x (a,y) = deriv Y b := by
  classical
  let h : ∃ Z, GlobalField D Z ∧ Z (a,y).1 = (a,y).2 ∧ Z b = x := ⟨Y,hy,h₁,h₂⟩
  have he : h.choose = Y := by
    obtain ⟨hz,hs,ht⟩ := h.choose_spec
    by_contra hn
    have hh : (fun t => h.choose t - Y t) ≠ 0 := by
      intro he
      apply hn
      funext t
      exact sub_eq_zero.mp (congrFun he t)
    exact ha a b ((conjugate_iff_global hd).mpr ⟨hab,_,sub_global hz hy,
      sub_eq_zero.mpr (hs.trans h₁.symm),sub_eq_zero.mpr (ht.trans h₂.symm),hh⟩)
  rw [terminalVelocity,dite_eq_left h,he]

theorem reads_iff_velocities (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hu : BeforePhase L b)
    (x z : FieldVec n) (v w : ℝ) :
    Reads D L b (x+z) (x-z) v w ↔
      ∀ p ∈ terminalVelocity D b x '' L, 2 * (z ⬝ᵥ p) = v-w := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  unfold Reads
  rw [Set.forall_mem_image]
  refine forall_congr' fun l => forall_congr' fun hl => ?_
  have hab := hu l hl
  obtain ⟨Y,hy,h₁,h₂⟩ := field_endpoints hd hab (ha _ _) l.2 x
  exact (reads_midpoint hd hs hb ha hab hy h₁ h₂ z v w).trans
    (by rw [← terminal_eq hd ha hab hy h₁ h₂])

theorem resolving_iff_velocities (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hu : BeforePhase L b) :
    Resolving D L b ↔ ∀ x : FieldVec n, FullSites (terminalVelocity D b x '' L) := by
  constructor
  · intro h x
    have hl : L.Nonempty := by
      by_contra! he
      have hh := (h 0 0 0 1 (by simp [Reads,he])).2
      exact zero_ne_one hh
    obtain ⟨p,hp⟩ := hl.image (terminalVelocity D b x)
    refine ⟨⟨p,hp⟩,?_⟩
    intro z hz
    have hh : Reads D L b (x+z) (x-z) (2 * (z ⬝ᵥ p)) 0 := by
      apply (reads_iff_velocities hd hs ha hu _ _ _ _).mpr
      intro q hq
      have hv := hz q hq p hp
      rw [dotProduct_comm, dotProduct_sub, sub_eq_zero] at hv
      rw [hv,sub_zero]
    have hx := (h _ _ _ _ hh).1
    rw [sub_eq_add_neg,add_right_inj] at hx
    have h₂ : (2 : ℝ) • z = 0 := by rw [two_smul,← sub_neg_eq_add,← hx,sub_self]
    exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero
  · intro h x y v w hh
    let m := (2:ℝ)⁻¹ • (x+y)
    let z := (2:ℝ)⁻¹ • (x-y)
    have h₁ : m+z=x := by
      rw [show m+z = (2:ℝ)⁻¹ • ((x+y)+(x-y)) from (smul_add _ _ _).symm,
        show (x+y)+(x-y) = (2:ℝ) • x by rw [two_smul]; abel,inv_smul_smul₀ two_ne_zero]
    have h₂ : m-z=y := by
      rw [show m-z = (2:ℝ)⁻¹ • ((x+y)-(x-y)) from (smul_sub _ _ _).symm,
        show (x+y)-(x-y) = (2:ℝ) • y by rw [two_smul]; abel,inv_smul_smul₀ two_ne_zero]
    have he := (reads_iff_velocities hd hs ha hu m z v w).mp (by rwa [h₁,h₂])
    have hz : z = 0 := by
      apply (h m).2
      intro p hp q hq
      rw [dotProduct_comm,dotProduct_sub]
      linarith [he p hp,he q hq]
    obtain ⟨p,hp⟩ := (h m).1
    have hv := he p hp
    rw [hz,zero_dotProduct,mul_zero] at hv
    exact ⟨by rw [← h₁,← h₂,hz,add_zero,sub_zero],sub_eq_zero.mp hv.symm⟩

end Gravity.Plane
