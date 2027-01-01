import Gpt.GravityCausalOrder

/-!
For any two points on this null generator, every absolutely continuous
future causal connector has null or zero velocity almost everywhere.
This tests arbitrary connectors, including nongeodesic ones.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n}

def NullConnectors (D : ℝ → Mat n) : Prop :=
  ∀ s t a b : ℝ, ∀ P : ℝ → Point n, a ≤ b →
    P a = axis n s → P b = axis n t → AbsolutelyContinuousOnInterval P a b →
    (∀ᵐ r ∂volume.restrict (Icc a b), ∃ k, HasDerivAt P k r ∧ future (g D) (P r) k) →
    ∀ᵐ r ∂volume.restrict (Icc a b), ∀ k, HasDerivAt P k r → pair (g D) (P r) k k = 0

theorem height_rigidity (hd : Continuous D) (hb : WholeBeam B D) :
    NullConnectors D := by
  intro s t a b P hab ha hz hP ht
  have hm {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (h : x ≤ y) :
      height B (P x) ≤ height B (P y) := by
    have hh := Icc_subset_Icc hx hy
    apply Reach.height_le _ hd hb
    refine ⟨x,y,P,h,rfl,rfl,hP.mono ?_,ae_mono (Measure.restrict_mono_set _ hh) ht⟩
    rwa [uIcc_of_le h,uIcc_of_le hab]
  have he (r : ℝ) (hr : r ∈ Ioo a b) : height B (P r) = 0 := by
    have hl := hm le_rfl hr.2.le hr.1.le
    have hu := hm hr.1.le le_rfl hr.2.le
    rw [ha] at hl
    rw [hz] at hu
    have h₀ (z : ℝ) : height B (axis n z) = 0 := by simp [height,axis,co,trans_co]
    rw [h₀] at hl hu
    exact le_antisymm hu hl
  rw [← restrict_Ioo_eq_restrict_Icc] at ht ⊢
  filter_upwards [ht,ae_restrict_mem measurableSet_Ioo] with r hk hr
  intro k hp
  obtain ⟨l,hl,hf⟩ := hk
  rw [hp.unique hl]
  have hf' : height B ∘ P =ᶠ[𝓝 r] fun _ => (0:ℝ) :=
    by filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using he x hx
  have hs := (height_rate hb hl).unique
    ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq hf')
  have hh := slope_identity D (P r) l (B (P r u) *ᵥ trans (P r))
  rw [hs,mul_zero] at hh
  exact le_antisymm hf.2.1 (by rw [← sub_eq_zero.mp hh.symm]; exact self_nonneg _)

end Gravity.Tube
