import Gpt.GravityCausalCompact
import Gpt.GravityObservation

/-!
Sharp causal condition for Brinkmann metrics with smooth symmetric
quadratic profiles in one full chart. Conjugate instants produce a
noncompact diamond. In the converse direction we use the global
Hamilton-Jacobi support functions and their compact-direction bound.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {G inv : MetricField n} {a b : ℝ}

theorem conjugate_noncompact (hd : Continuous D) (hc : Conjugate D a b) :
    ¬ IsCompact (diamond (g D) (axis n a) (axis n b)) := by
  obtain ⟨hab,Y,hY,h₀,h₁,i,t,ht,hne⟩ := hc
  obtain ⟨y,hy,he⟩ := hY.extend hd hab
  have hn : y t i ≠ 0 := by rw [he t ht i]; exact hne
  have ha : y a = 0 := funext fun j => (he a (left_mem_Icc.mpr hab.le) j).trans (h₀ j)
  have hb : y b = 0 := funext fun j => (he b (right_mem_Icc.mpr hab.le) j).trans (h₁ j)
  let Z (c : ℝ) := arc (fun s => c • y s) 0 0
  have hm (c : ℝ) : Z c t ∈ diamond (g D) (axis n a) (axis n b) := by
    have hu : Z c a = axis n a := by simp [Z,arc,axis,ha]
    have hv : Z c b = axis n b := by simp [Z,arc,axis,hb]
    rw [← hu,← hv]
    exact ⟨reach_arc (hy.smul c) 0 le_rfl ht.1,reach_arc (hy.smul c) 0 le_rfl ht.2⟩
  intro hk
  obtain ⟨z,_,hz⟩ := hk.exists_isMaxOn ⟨_,hm 0⟩ (continuous_apply (w i)).continuousOn
  have hl : (z (w i) + 1)/(y t i) * y t i ≤ z (w i) := hz (hm _)
  rw [div_mul_cancel₀ _ hn] at hl
  linarith

theorem compact_diamonds_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    CompactDiamonds (g D) ↔ ∀ a b, ¬ Conjugate D a b := by
  refine ⟨fun hk _ _ hc => conjugate_noncompact hd hc (hk _ _),fun ha => ?_⟩
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  exact compact_of_beam hd hb ha

theorem Brinkmann.causal_characterization (h : Brinkmann G inv) :
    (AllDisconjugate G inv ↔ CompactDiamonds G) ∧
      (CompactDiamonds G → CausalOrder G ∧
        IsClosed {z : Point n × Point n | Reach G z.1 z.2}) := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc := hd.continuous
  rw [all_disconjugate_iff (hd.differentiable (by simp)) hs,compact_diamonds_iff hc hs]
  refine ⟨Iff.rfl,fun ha => ?_⟩
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hc hs).mpr ha
  exact ⟨reach_order hc hb ha,reach_closed hc hb ha⟩

def CausalObserved (D : ℝ → Mat n) : Prop :=
  ∃ (G inv : MetricField n) (P V : ℝ → Point n), Brinkmann G inv ∧
    CausalOrder G ∧ CompactDiamonds G ∧ nullRay G inv P V ∧ rayTidal G inv P V = D

theorem causal_observed_iff (D : ℝ → Mat n) : CausalObserved D ↔ Observed D := by
  constructor
  · rintro ⟨G,inv,P,V,hm,_,hc,hr,he⟩
    exact ⟨G,inv,P,V,hm,hm.complete,hm.causal_characterization.1.mpr hc,hr,he⟩
  · rintro ⟨G,inv,P,V,hm,_,ha,hr,he⟩
    have hc := hm.causal_characterization.1.mp ha
    exact ⟨G,inv,P,V,hm,(hm.causal_characterization.2 hc).1,hc,hr,he⟩

end Gravity.Plane
