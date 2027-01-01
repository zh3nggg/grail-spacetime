import Gpt.GravityAuditOrigins

/-!
Sharpness for changes of affine origin. The same fixed cofinal
diagonal sequence works against every set of origins contained
in a countable union of closed null sets.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Γ : ℝ → ℝ → Prop} {S A B : Set ℝ}

namespace Origin

def grid (u v : ℝ) : Prop := ∃ j : ℕ, u = 2*(j:ℝ) ∧ v = 2*(j:ℝ)

theorem grid_cofinal : Cofinal grid := by
  intro r
  obtain ⟨j,hj⟩ := exists_nat_ge r
  have hh : r ≤ 2*(j:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  exact ⟨_,_,⟨j,rfl,rfl⟩,hh,hh⟩

def row (K : ℕ → Set ℝ) (j : ℕ) : Set ℝ :=
  (fun t => 2*(j:ℝ)-t) ⁻¹' ((⋃ i ∈ Iic j, K i) ∩ Icc (-(j:ℝ)) j)

theorem row_closed {K : ℕ → Set ℝ} (hc : ∀ i, IsClosed (K i)) (j : ℕ) :
    IsClosed (row K j) :=
  (((finite_Iic j).isClosed_biUnion (fun i _ => hc i)).inter isClosed_Icc).preimage
    (continuous_const.sub continuous_id')

theorem row_null {K : ℕ → Set ℝ} (hz : ∀ i, volume (K i) = 0) (j : ℕ) :
    volume (row K j) = 0 := by
  rw [row,reflected_volume]
  exact measure_mono_null inter_subset_left
    ((measure_biUnion_null_iff (finite_Iic j).countable).mpr fun i _ => hz i)

theorem rows_locallyFinite (K : ℕ → Set ℝ) : LocallyFinite (row K) := by
  intro x
  obtain ⟨j,hj⟩ := exists_nat_gt x
  refine ⟨Iio (j:ℝ),Iio_mem_nhds hj,(finite_Iio j).subset ?_⟩
  rintro i ⟨y,hy,hy'⟩
  have h : 2*(i:ℝ)-y ≤ i := hy.2.2
  exact Nat.cast_lt.mp (lt_of_le_of_lt (by linarith : (i:ℝ) ≤ y) hy')

theorem grid_capture (h : SmallOrigins S) :
    ∃ A : Set ℝ, IsClosed A ∧ volume A = 0 ∧ S ⊆ Captured grid A ∅ := by
  obtain ⟨K,hc,hz,hs⟩ := h
  refine ⟨⋃ j, row K j,(rows_locallyFinite K).isClosed_iUnion (row_closed hc),
    measure_iUnion_null (row_null hz),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  refine ⟨2 * max (i:ℝ) |x|,?_⟩
  rintro u v ⟨⟨j,rfl,rfl⟩,hu,_⟩
  have h₀ : max (i:ℝ) |x| ≤ j := by linarith
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₀
  left
  refine mem_iUnion.mpr ⟨j,?_⟩
  rw [row,mem_preimage,sub_sub_cancel]
  exact ⟨mem_iUnion₂.mpr ⟨i,Nat.cast_le.mp h₁,hi⟩,abs_le.mp h₂⟩

end Origin

theorem smallOrigins_iff_capture :
    SmallOrigins S ↔ ∃ Γ A B, Cofinal Γ ∧ IsClosed A ∧ IsClosed B ∧
      volume A ≠ ⊤ ∧ volume B ≠ ⊤ ∧ S ⊆ Captured Γ A B := by
  constructor
  · intro h
    obtain ⟨A,ha,hz,hc⟩ := Origin.grid_capture h
    exact ⟨_,A,∅,Origin.grid_cofinal,ha,isClosed_empty,by simp [hz],by simp,hc⟩
  · rintro ⟨Γ,A,B,hc,ha,hb,ma,mb,hh⟩
    exact (captured_small hc ha hb ma mb).mono hh

end Gravity
