import Gpt.GravityFlightNetwork
import Gpt.GravityFlightLabels

/-!
Covariance of the two reconstructions. The common unit on the
vertical coordinate is permitted to change by any positive
constant. The time and integrated tide scale reciprocally.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {φ : ℝ → ℝ} {H F : Times n}
  {a b c d A : ℝ} {P : Grid}

def Rescaled (H F : Times n) (φ : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ a b, a < b → coupler H a b = A • coupler F (φ a) (φ b)

theorem Fits.rescaled {ψ : ℝ → FieldVec n → ℝ} (hf : Fits H F φ ψ) :
    Rescaled H F φ 1 := by
  intro a b hab
  ext i j
  simp only [coupler,Matrix.of_apply,crossDelay,hf a b hab,tagged,reset,one_smul]
  ring

theorem Rescaled.tick_eq (h : Rescaled H F φ A) (hab : a < b) (i : Fin n) :
    tick H (basis i) a b = A⁻¹ * tick F (basis i) (φ a) (φ b) := by
  change -((coupler H a b i i)⁻¹) = A⁻¹ * -((coupler F (φ a) (φ b) i i)⁻¹)
  rw [h a b hab,Matrix.smul_apply,smul_eq_mul,mul_inv,mul_neg]

theorem Rescaled.advance_eq (h : Rescaled H F φ A) (hA : 0 < A) (hab : a < b)
    (hbc : b < c) (hu : IsUnit (coupler F (φ a) (φ c)).det) (x : FieldVec n) :
    advance H a b c x = advance F (φ a) (φ b) (φ c) x := by
  let _ : Invertible A := invertibleOfNonzero hA.ne'
  rw [advance,advance,h a c (hab.trans hbc),h a b hab,Matrix.inv_smul _ A hu,
    Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,invOf_mul_self,one_smul]

theorem Rescaled.split_eq (h : Rescaled H F φ A) (hA : 0 < A) (hab : a < b)
    (hbc : b < c) (hu : IsUnit (coupler F (φ a) (φ c)).det) (i j : Fin n) :
    networkSplit H i j a b c = A * networkSplit F i j (φ a) (φ b) (φ c) := by
  rw [networkSplit,networkSplit,h.advance_eq hA hab hbc hu,
    h b c hbc,h a b hab,Matrix.smul_mulVec,Pi.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul]
  ring

theorem Rescaled.elapsed_eq (h : Rescaled H F φ A) (hp : Fine a b d P) (i : Fin n) :
    elapsed H i P = A⁻¹ * elapsed F i (relabel φ P) := by
  unfold elapsed
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  exact h.tick_eq (hp.2.2 k (Nat.le_of_lt_succ (mem_range.mp hk))).1 i

theorem Rescaled.network_eq (h : Rescaled H F φ A) (hA : 0 < A)
    (hs : StrictMono φ) (hu : ∀ a b, a < b → IsUnit (coupler F a b).det)
    (hp : Fine a b d P) (i j : Fin n) :
    network H i j P = A * network F i j (relabel φ P) := by
  unfold network
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have he := mem_range.mp hk
  have h₀ := (hp.2.2 k (by omega)).1
  have h₁ := (hp.2.2 (k+1) (by omega)).1
  exact h.split_eq hA h₀ h₁ (hu _ _ (hs (h₀.trans h₁))) i j

theorem Rescaled.readings (h : Rescaled H (flight (Reach (g D))) φ A)
    (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hc : Continuous φ) (ht : StrictMono φ)
    (hab : a < b) (i j : Fin n) :
    Tendsto (elapsed H i) (meshes a b) (𝓝 (A⁻¹ * (φ b - φ a))) ∧
    Tendsto (network H i j) (meshes a b) (𝓝 (A * tidalEntry D i j (φ a) (φ b))) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  have hu := fun a b hab => coupler_regular hd hs hb ha (a := a) (b := b) hab
  obtain ⟨h₀,h₁⟩ := network_limits hd hs ha (ht hab) i j
  have hp : ∀ᶠ P in meshes a b, Fine a b 1 P :=
    meshes_eventually.mpr ⟨1,one_pos,fun _ h => h⟩
  have he := meshes_relabel hc ht a b
  exact ⟨((h₀.comp he).const_mul A⁻¹).congr' (hp.mono fun _ hr => (h.elapsed_eq hr i).symm),
    ((h₁.comp he).const_mul A).congr' (hp.mono fun _ hr =>
      (h.network_eq hA ht hu hr i j).symm)⟩

end Gravity.Plane
