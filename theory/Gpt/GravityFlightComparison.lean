import Gpt.GravityFlightRigidity

/-!
Comparison uses only couplers with endpoints inside a fixed phase
interval. The auxiliary rescaled table outside that interval is
arbitrary and will not be identified with physical data there.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {a b d A : ℝ} {P : Grid}

def SameCoupling (F H : Times n) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → coupler F s t = coupler H s t

theorem SameCoupling.elapsed_eq (h : SameCoupling F H a b) (hp : Fine a b d P) (i : Fin n) :
    elapsed F i P = elapsed H i P := by
  apply sum_congr rfl
  intro k hk
  have he := Nat.le_of_lt_succ (mem_range.mp hk)
  have hc := h _ (hp.mem (i := k) (by omega)) _ (hp.mem (i := k+1) (by omega))
    (hp.2.2 k he).1
  change -((coupler F _ _ i i)⁻¹) = -((coupler H _ _ i i)⁻¹)
  rw [hc]

theorem SameCoupling.network_eq (h : SameCoupling F H a b) (hp : Fine a b d P) (i j : Fin n) :
    network F i j P = network H i j P := by
  apply sum_congr rfl
  intro k hk
  have he := mem_range.mp hk
  have h₀ := hp.mem (i := k) (by omega)
  have h₁ := hp.mem (i := k+1) (by omega)
  have h₂ := hp.mem (i := k+2) (by omega)
  have hu := (hp.2.2 k (by omega)).1
  have hv := (hp.2.2 (k+1) (by omega)).1
  rw [networkSplit,networkSplit,advance,advance,h _ h₀ _ h₁ hu,
    h _ h₁ _ h₂ hv,h _ h₀ _ h₂ (hu.trans hv)]

theorem SameCoupling.decode (h : SameCoupling F H a b) (i : Fin n) :
    spanRead F i a b = spanRead H i a b ∧ networkBlock F a b = networkBlock H a b := by
  have hp : ∀ᶠ P in meshes a b, Fine a b 1 P :=
    meshes_eventually.mpr ⟨1,one_pos,fun _ h => h⟩
  constructor
  · have hh : elapsed F i =ᶠ[meshes a b] elapsed H i := hp.mono fun _ hr => h.elapsed_eq hr i
    unfold spanRead limUnder
    rw [Filter.map_congr hh]
  · ext j k
    have hh : network F j k =ᶠ[meshes a b] network H j k := hp.mono fun _ hr => h.network_eq hr j k
    simp only [networkBlock,Matrix.of_apply,limUnder,Filter.map_congr hh]

def scaledTable (F : Times n) (φ : ℝ ≃o ℝ) (A : ℝ) : Times n :=
  fun a b x y => A * F (φ a) (φ b) x y

theorem scaledTable_rescaled (F : Times n) (φ : ℝ ≃o ℝ) (A : ℝ) :
    Rescaled (scaledTable F φ A) F φ A := by
  intro a b _
  ext i j
  simp only [coupler,scaledTable,Matrix.of_apply,Matrix.smul_apply,crossDelay,smul_eq_mul]
  ring

theorem local_comparison (i : Fin n) (hA : 0 < A)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : ∀ a b, ¬ Conjugate E a b)
    (hab : a < b)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
      coupler (flight (Reach (g D))) s t = A • coupler (flight (Reach (g E))) (φ s) (φ t)) :
    b - a = A⁻¹ * (φ b - φ a) ∧
    (∫ t in a..b, D t) = A • ∫ t in φ a..φ b, E t := by
  have hr := scaledTable_rescaled (flight (Reach (g E))) φ A
  have hu := Rescaled.refl (flight (Reach (g D)))
  have hh : SameCoupling (flight (Reach (g D))) (scaledTable (flight (Reach (g E))) φ A) a b :=
    fun s hs t ht hv => (h s hs t ht hv).trans (hr s t hv).symm
  obtain ⟨h₁,h₂⟩ := hh.decode i
  rw [hu.span_eq one_pos hd hs ha i hab,hr.span_eq hA he ht hf i hab] at h₁
  rw [hu.block_eq one_pos hd hs ha hab,hr.block_eq hA he ht hf hab] at h₂
  exact ⟨by simpa using h₁,by simpa using h₂⟩

end Gravity.Plane
