import Gpt.GravityCausalFrame
import Gpt.GravityCausalLocal
import Gpt.GravityPlateau

/-!
Every continuous symmetric tidal tensor is locally identical to a
globally disconjugate one. Clamping the *Riccati* coordinate keeps
its first derivative under control and preserves the original
coefficient on a neighborhood. Clamping the tide need not do so.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Metric
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {a b : ℝ}

theorem phase_clamp {r : ℝ} {S : Set ℝ} (h : S ∈ 𝓝 r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ t, f t ∈ S) ∧ f =ᶠ[𝓝 r] id := by
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp h
  have hh : closedBall r (δ/2) ⊆ ball r δ := closedBall_subset_ball (by linarith)
  obtain ⟨χ,hχ,hr,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) isOpen_ball isClosed_closedBall hh
  let f (t : ℝ) := χ t * t + (1-χ t)*r
  refine ⟨f,(hχ.mul contDiff_id).add ((contDiff_const.sub hχ).mul contDiff_const),?_,?_⟩
  · intro t
    have hc : χ t ∈ Icc (0:ℝ) 1 := hr (mem_range_self t)
    apply hi
    by_cases ht : t ∈ ball r δ
    · exact (convex_ball r δ) ht (mem_ball_self hδ) hc.1
        (sub_nonneg.mpr hc.2) (by ring)
    · have h₀ : χ t = 0 := Function.notMem_support.mp (by rwa [hs])
      simpa [f,h₀] using mem_ball_self (x := r) hδ
  · filter_upwards [closedBall_mem_nhds r (show 0 < δ/2 by positivity)] with t ht
    simp [f,(ho t).mp ht]

theorem local_disconjugate (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ E : ℝ → Mat n, Continuous E ∧ (∀ t, (E t).IsSymm) ∧
      (∀ a b, ¬ Conjugate E a b) ∧ D =ᶠ[𝓝 r] E := by
  obtain ⟨B,hB⟩ := local_riccati hd hs r
  obtain ⟨f,hf,hfB,hid⟩ := phase_clamp hB
  let C := B ∘ f
  let E (t : ℝ) := deriv f t • (C t * C t + D (f t)) - C t * C t
  have hC : WholeBeam C E := by
    intro t
    have he : HasDerivAt B (-(C t * C t + D (f t))) (f t) := (hfB t).2
    refine ⟨(hfB t).1,?_⟩
    have hh := he.scomp t (hf.differentiable one_ne_zero t).hasDerivAt
    have heq : -(C t * C t + E t) = deriv f t • -(C t * C t + D (f t)) := by
      rw [smul_neg]
      unfold E
      abel
    rw [heq]
    exact hh
  have hE : Continuous E := by
    have hc := hC.cont
    exact ((hf.continuous_deriv le_rfl).smul ((hc.mul hc).add (hd.comp hf.continuous))).sub
      (hc.mul hc)
  have hsym (t : ℝ) : (E t).IsSymm := by
    change (E t)ᵀ = E t
    simp only [E,transpose_sub,transpose_smul,transpose_add,transpose_mul,
      show (C t)ᵀ = C t from (hC t).1,show (D (f t))ᵀ = D (f t) from hs _]
  refine ⟨E,hE,hsym,(whole_iff_disconjugate hE hsym).mp ⟨C,hC⟩,?_⟩
  filter_upwards [hid,hid.deriv] with t ht ht'
  simp only [E,ht,ht',id_eq,deriv_id,one_smul]
  abel

theorem flight_replace (he : EqOn D E (Icc a b)) :
    flight (Reach (g D)) a b = flight (Reach (g E)) a b := by
  funext x z
  have hr (v : ℝ) : Reach (g D) (co a 0 x) (co b v z) ↔
      Reach (g E) (co a 0 x) (co b v z) := reach_eq_on he
  simp only [flight,hr]

end Gravity.Plane
