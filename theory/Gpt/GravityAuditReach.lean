import Gpt.GravityAuditAC
import Gpt.GravityAuditFiberAll
import Mathlib.MeasureTheory.Group.Measure

/-!
Arbitrary causal curves concatenate. The joining point is exceptional
for the tangent condition. No regularity or focusing restriction on
the metric is needed for concatenation or for the resulting order.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter PathGlue
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {G : MetricField n} {D : ℝ → Mat n} {p q z : Point n}

theorem Reach.trans (hp : Reach G p q) (hq : Reach G q z) : Reach G p z := by
  obtain ⟨a,b,P,hab,rfl,rfl,hP,h₁⟩ := hp
  obtain ⟨c,d,Q,hcd,hqc,rfl,hQ,h₂⟩ := hq
  have he : b ≤ d-(c-b) := by linarith
  refine ⟨a,d-(c-b),splice P Q b c,hab.trans he,PathGlue.left hab,?_,ac hP hQ hab hcd,?_⟩
  · rw [PathGlue.right hqc.symm he,sub_add_cancel]
  rw [ae_restrict_iff' measurableSet_Icc] at h₁ h₂ ⊢
  have hr := (measurePreserving_add_right volume (c-b)).quasiMeasurePreserving.ae h₂
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ b := by rw [ae_iff]; simp
  filter_upwards [h₁,hr,hn] with t hp hq hne ht
  rcases hne.lt_or_gt with h|h
  · obtain ⟨k,hk,hf⟩ := hp ⟨ht.1,h.le⟩
    refine ⟨k,hk.congr_of_eventuallyEq ?_,by rwa [PathGlue.left h.le]⟩
    filter_upwards [gt_mem_nhds h] with r hr
    exact PathGlue.left (le_of_lt hr)
  · obtain ⟨k,hk,hf⟩ := hq ⟨by linarith,by linarith [ht.2]⟩
    have hh : HasDerivAt (fun r => Q (r + (c-b))) k t := by
      simpa only [one_smul,Function.comp_def] using! hk.scomp t ((hasDerivAt_id' t).add_const (c-b))
    refine ⟨k,hh.congr_of_eventuallyEq ?_,by rwa [PathGlue.right hqc.symm h.le]⟩
    filter_upwards [lt_mem_nhds h] with r hr
    exact PathGlue.right hqc.symm (le_of_lt hr)

theorem causal_order_all (D : ℝ → Mat n) : CausalOrder (g D) := by
  refine ⟨fun p => reach_vertical D rfl rfl le_rfl,fun _ _ _ hp hq => hp.trans hq,?_⟩
  intro p q hp hq
  have hu := le_antisymm hp.u_le hq.u_le
  obtain ⟨hx,hv⟩ := (reach_equal_u_all D hu).mp hp
  have hw := (reach_equal_u_all D hu.symm).mp hq
  exact (co_trans p).symm.trans (by rw [hu,hx,le_antisymm hv hw.2,co_trans])

end Gravity.Plane
