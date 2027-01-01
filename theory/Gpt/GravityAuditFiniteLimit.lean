import Gpt.GravitySampledOrder
import Gpt.GravityLevels

/-!
Right-end limits outside closed exceptional sets of finite length.
The two-coordinate filter is compatible with a sampling relation
exactly when no tail of the relation admits a closed strip cover.
-/
noncomputable section
namespace Gravity
open Filter Set MeasureTheory Parallel
open scoped Topology

def affineEnd : Filter ℝ where
  sets := {S | ∃ r : ℝ, ∃ A : Set ℝ, IsClosed A ∧ volume A ≠ ⊤ ∧
    ∀ t, r ≤ t → t ∉ A → t ∈ S}
  univ_sets := ⟨0, ∅, isClosed_empty, by simp, fun _ _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨r,A,hc,hm,hs⟩ h
    exact ⟨r,A,hc,hm,fun t ht ha => h (hs t ht ha)⟩
  inter_sets := by
    rintro S T ⟨r,A,hA,hm,hs⟩ ⟨s,B,hB,hn,ht⟩
    refine ⟨max r s,A ∪ B,hA.union hB,measure_union_ne_top hm hn,?_⟩
    intro t h h'
    obtain ⟨hr,hs'⟩ := max_le_iff.mp h
    exact ⟨hs t hr fun ha => h' (Or.inl ha), ht t hs' fun hb => h' (Or.inr hb)⟩

theorem eventually_affineEnd {P : ℝ → Prop} :
    (∀ᶠ t in affineEnd, P t) ↔
      ∃ r : ℝ, ∃ A : Set ℝ, IsClosed A ∧ volume A ≠ ⊤ ∧ ∀ t, r ≤ t → t ∉ A → P t :=
  Iff.rfl

instance affineEnd_neBot : NeBot affineEnd := by
  rw [← frequently_true_iff_neBot, Filter.Frequently, eventually_affineEnd]
  rintro ⟨r,A,_,hm,h⟩
  have he : Ici r ⊆ A := fun t ht => Classical.byContradiction fun ha => h t ht ha trivial
  exact hm (top_unique (Real.volume_Ici ▸ measure_mono he))

theorem affineEnd_le_atTop : affineEnd ≤ atTop := by
  intro S hs
  obtain ⟨r,hr⟩ := eventually_atTop (p := fun t => t ∈ S) |>.mp hs
  exact eventually_affineEnd (P := fun t => t ∈ S) |>.mpr
    ⟨r,∅,isClosed_empty,by simp,fun t ht _ => hr t ht⟩

/-- Synchronized relation but independent exceptional sets at the two ends. -/
theorem eventually_cut_affineEnd {Γ : ℝ → ℝ → Prop} {P : ℝ × ℝ → Prop} :
    (∀ᶠ p in cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd), P p) ↔
      ∃ r : ℝ, ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ volume A ≠ ⊤ ∧ volume B ≠ ⊤ ∧
        ∀ u v, Tail Γ r u v → u ∉ A → v ∉ B → P (u,v) := by
  rw [eventually_inf]
  constructor
  · rintro ⟨S,hS,T,hT,h⟩
    obtain ⟨r,hr⟩ := cut_eventually (P := fun p => p ∈ S) |>.mp hS
    obtain ⟨p,hp,q,hq,ht⟩ := eventually_prod_iff (p := fun p => p ∈ T) |>.mp hT
    obtain ⟨a,A,hA,hm,ha⟩ := eventually_affineEnd.mp hp
    obtain ⟨b,B,hB,hn,hb⟩ := eventually_affineEnd.mp hq
    refine ⟨max r (max a b), A, B, hA, hB, hm, hn, ?_⟩
    rintro u v ⟨huv,hu,hv⟩ hu' hv'
    obtain ⟨hr₁,ha'⟩ := max_le_iff.mp hu
    obtain ⟨hr₂,hb'⟩ := max_le_iff.mp hv
    exact h (u,v) ⟨hr u v ⟨huv,hr₁,hr₂⟩,
      ht (ha u ((le_max_left _ _).trans ha') hu') (hb v ((le_max_right _ _).trans hb') hv')⟩
  · rintro ⟨r,A,B,hA,hB,hm,hn,h⟩
    refine ⟨{p | Tail Γ r p.1 p.2}, ?_, {p | p.1 ∉ A ∧ p.2 ∉ B}, ?_,
      fun p hp => h p.1 p.2 hp.1 hp.2.1 hp.2.2⟩
    · exact cut_eventually (P := fun p => Tail Γ r p.1 p.2) |>.mpr ⟨r,fun _ _ h => h⟩
    · exact eventually_prod_iff (p := fun p => p.1 ∉ A ∧ p.2 ∉ B) |>.mpr
        ⟨fun t => t ∉ A,eventually_affineEnd.mpr ⟨0,A,hA,hm,fun _ _ h => h⟩,
          fun t => t ∉ B,eventually_affineEnd.mpr ⟨0,B,hB,hn,fun _ _ h => h⟩,
            fun {_} ha {_} hb => ⟨ha,hb⟩⟩

theorem cut_affineEnd_neBot_iff (Γ : ℝ → ℝ → Prop) :
    NeBot (cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd)) ↔ ∀ r, ¬ ClosedStrip (Tail Γ r) := by
  rw [← frequently_true_iff_neBot, Filter.Frequently, eventually_cut_affineEnd]
  constructor
  · rintro h r ⟨A,B,hA,hB,hm,hn,hc⟩
    exact h ⟨r,A,B,hA,hB,hm,hn,fun u v huv hu hv _ => (hc u v huv).elim hu hv⟩
  · rintro h ⟨r,A,B,hA,hB,hm,hn,hc⟩
    refine h r ⟨A,B,hA,hB,hm,hn,?_⟩
    intro u v huv
    exact or_iff_not_imp_left.mpr fun ha => Classical.byContradiction fun hb =>
      hc u v huv ha hb trivial

variable {m C ε : ℝ} {q f : ℝ → ℝ}

/-- The exceptional set is closed and its length costs at most m C / ε². -/
theorem affineEnd_level_bound (hm : 0 < m) (hq : Continuous q) (hf : Continuous f)
    (ht : ∀ t ≥ 0, f t ^ 2 ≤ m * q t) (hn : ∀ t ≥ 0, 0 ≤ q t)
    (hb : ∀ L ≥ 0, (∫ t in 0..L, q t) ≤ C) (he : 0 < ε) :
    volume (layer (fun t => |f t|) 0 ε) ≤ ENNReal.ofReal (m * C / ε^2) := by
  apply finite_layer
  rintro ⟨L,hL,h⟩
  let S := layer (fun t => |f t|) 0 ε ∩ Icc 0 L
  have sub : S ⊆ Icc 0 L := inter_subset_right
  have fin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono sub) measure_Icc_lt_top).ne
  have mes : MeasurableSet S :=
    ((isClosed_Ici.inter (isClosed_le continuous_const hf.abs)).inter isClosed_Icc).measurableSet
  have hg : IntegrableOn (fun t => m * q t) (Icc 0 L) volume :=
    (hq.const_mul m).continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 L)] (fun t => m * q t) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => mul_nonneg hm.le (hn t ht.1)
  have he' : (volume S).toReal ≤ m*C/ε^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
    calc
      _ = ∫ _ in S, ε^2 := by simp [measureReal_def]
      _ ≤ ∫ t in S, m * q t := by
        apply setIntegral_mono_on (integrableOn_const fin) (hg.mono_set sub) mes
        intro t h
        have hle : ε ≤ |f t| := h.1.2
        have hsq := pow_le_pow_left₀ he.le hle 2
        rw [sq_abs] at hsq
        exact hsq.trans (ht t h.2.1)
      _ ≤ ∫ t in Icc 0 L, m * q t := setIntegral_mono_set hg hnn (Eventually.of_forall sub)
      _ = m * ∫ t in 0..L, q t := by
        rw [integral_const_mul,intervalIntegral.integral_of_le hL,integral_Icc_eq_integral_Ioc]
      _ ≤ m*C := mul_le_mul_of_nonneg_left (hb L hL) hm.le
  exact h.not_ge ((ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal he'))

theorem tendsto_affineEnd (hm : 0 < m) (hq : Continuous q) (hf : Continuous f)
    (ht : ∀ t ≥ 0, f t ^ 2 ≤ m * q t) (hn : ∀ t ≥ 0, 0 ≤ q t)
    (hb : ∀ L ≥ 0, (∫ t in 0..L, q t) ≤ C) :
    Tendsto f affineEnd (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_affineEnd.mpr ?_
  refine ⟨0, layer (fun t => |f t|) 0 ε, isClosed_Ici.inter (isClosed_le continuous_const hf.abs),
    (lt_of_le_of_lt (affineEnd_level_bound hm hq hf ht hn hb he) ENNReal.ofReal_lt_top).ne, ?_⟩
  intro t ht' h
  rw [Real.dist_eq,sub_zero]
  exact lt_of_not_ge fun h' => h ⟨ht',h'⟩

end Gravity
