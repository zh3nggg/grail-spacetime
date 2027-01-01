import Gpt.GravityOriginPairTheorem
import Gpt.GravityAuditOriginObserved

/-!
Joint origin sets for one complete null observation in a plane wave.
The same model works at every rank. The compensating term gives a
negative Ricci integral on [0,2] and an open negative-energy slab inside it.
-/
noncomputable section
namespace Gravity.Plane

open Matrix Module Gravity.Parallel Axis Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {A B Z : Set ℝ} {a b : ℝ}

/-- The trace of the integrated tidal matrix is the integrated Ricci
contraction on the central null ray. -/
theorem axis_trace_cut (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) (l r : ℝ) :
    cut (alongRic (g D) (inverse D)) l r = (mCut D l r).trace := by
  have he : alongRic (g D) (inverse D) = ric D := funext (ray_ricci hd hs)
  rw [he]
  exact (traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := volume) (hd.continuous.intervalIntegrable (-l) r)

/-- A finite negative Ricci cut localizes the violation to an open slab
strictly inside the given segment, for each positive coupling. -/
theorem Brinkmann.source_of_negative_cut {G inv : MetricField n} (h : Brinkmann G inv)
    (hcut : cut (alongRic G inv) 0 2 < 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ T : MetricField n,
      (∀ i j, ContDiff ℝ ∞ (fun p => T p i j)) ∧
      T = radiation (fun t => alongRic G inv t / κ) ∧
      (∀ p i j, einstein G inv p i j = κ * T p i j) ∧
      (∀ p k, divergence G inv T p k = 0) ∧
      (∀ S : MetricField n, (∀ p i j, einstein G inv p i j = κ * S p i j) → S = T) ∧
      ∃ t r : ℝ, 0 < r ∧ Metric.ball t r ⊆ Ioo (0:ℝ) 2 ∧
        ∀ p : Point n, |p u - t| < r →
          ¬ NullNonnegative G T p ∧ ∀ x : Point n, x u ≠ 0 → pair T p x x < 0 := by
  have hc : Continuous (alongRic G inv) := by
    rw [h.facts.2.2.2.1]
    exact ric_cont h.facts.2.1.continuous
  have ht : ∃ t ∈ Ioo (0:ℝ) 2, alongRic G inv t < 0 := by
    by_contra! hnon
    have hh : closure (Ioo (0:ℝ) 2) ⊆ {t | 0 ≤ alongRic G inv t} :=
      closure_minimal (fun t hmem => hnon t hmem) (isClosed_le continuous_const hc)
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 2)] at hh
    unfold cut at hcut
    rw [neg_zero] at hcut
    exact not_le.mpr hcut (intervalIntegral.integral_nonneg (by norm_num)
      (fun _ hm => hh hm))
  obtain ⟨t,ht,ht'⟩ := ht
  have ho : IsOpen (Ioo (0:ℝ) 2 ∩ {s | alongRic G inv s < 0}) :=
    isOpen_Ioo.inter (isOpen_lt hc continuous_const)
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho t ⟨ht,ht'⟩
  obtain ⟨T,hd,he,hg,hs,hn,hu⟩ := h.signed_source hκ
  refine ⟨T,hd,he,hg,hs,hu,t,r,hr,hb.trans inter_subset_left,?_⟩
  intro p hp
  have hl : alongRic G inv (p u) < 0 :=
    (hb (show p u ∈ Metric.ball t r by simpa [Metric.mem_ball,Real.dist_eq] using hp)).2
  refine ⟨mt (hn p).mp (not_le.mpr hl),?_⟩
  intro x hx
  rw [he,radiation_pair,mul_assoc]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hl hκ) (mul_self_pos.mpr hx)

/-- Both level sets of a single observed, unpruned ordered spectrum. -/
theorem observed_origin_pair_iff (j : Fin (Fintype.card (Fin n))) (A B : Set ℝ) :
    (∃ (Γ : ℝ → ℝ → Prop) (D : ℝ → Mat n) (h : Observed D),
      Cofinal Γ ∧ finrank ℝ (common D) ≤ j.val ∧
      A = {x | 0 < liminf (h.read j) (cutFilter (translated Γ x))} ∧
      B = {x | 0 ≤ liminf (h.read j) (cutFilter (translated Γ x))}) ↔
      PairClass A B := by
  constructor
  · rintro ⟨Γ,D,h,hc,hk,rfl,rfl⟩
    exact pair_necessary hc h.smooth.continuous h.symm
      (fun r s => mt (conjugate_iff_global h.smooth.continuous).mpr (h.no_pair r s)) j hk
  · intro h
    have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
    obtain ⟨Z,hz,hbz⟩ := h.2.2.2.has_cover
    obtain ⟨D,hd,hs,hk,hc,_,ht⟩ := paired_profiles hn h hz hbz zero_lt_one neg_one_lt_zero
    have ho : Observed D := (observed_iff D).mpr ⟨hd,hs,
      fun r s => mt (conjugate_iff_global hd.continuous).mp (hc r s)⟩
    refine ⟨Origin.schedule,D,ho,Origin.schedule_cofinal,?_,(ht j).2.loci h.1 zero_lt_one⟩
    rw [hk,finrank_bot]
    exact Nat.zero_le _

/-- All orders on the specified generic central null ray. Completeness
and absence of conjugate pairs apply to every geodesic of this metric. -/
theorem paired_wave (hn : 0 < n) (h : PairClass A B) (hz : NullFsigma Z)
    (hbz : B ⊆ Z) (ha : 0 < a) (hb : b < 0) :
    ∃ (D : ℝ → Mat n) (ho : Observed D),
      Brinkmann (g D) (inverse D) ∧ Complete (g D) (inverse D) ∧
      AllDisconjugate (g D) (inverse D) ∧ Nonflat (g D) (inverse D) ∧
      nullRay (g D) (inverse D) (axis n) (fun _ => tangent n) ∧
      rayGeneric (g D) (inverse D) (axis n) (fun _ => tangent n) ∧
      rayTidal (g D) (inverse D) (axis n) (fun _ => tangent n) = D ∧
      cut (alongRic (g D) (inverse D)) 0 2 < 0 ∧
      common D = ⊥ ∧ IsotropicProfile D ∧
      ∀ j, ho.level j = (b:EReal) ∧ OriginTable A B Z a b (ho.read j) := by
  obtain ⟨D,hd,hs,hk,hc,hi,hneg,hh⟩ := paired_profiles_with_cut hn h hz hbz ha hb
  have ho : Observed D := (observed_iff D).mpr ⟨hd,hs,
    fun r s => mt (conjugate_iff_global hd.continuous).mp (hc r s)⟩
  have hm : Brinkmann (g D) (inverse D) := ⟨D,hd,hs,rfl,rfl⟩
  have he := hd.differentiable (by simp)
  have hnz : ∃ t, D t ≠ 0 := by
    by_contra! hz₀
    have hv : (fun _ : Fin n => (1:ℝ)) ∈ common D := fun t => by simp [hz₀]
    rw [hk,Submodule.mem_bot] at hv
    exact one_ne_zero (show (1:ℝ) = 0 from congrFun hv ⟨0,hn⟩)
  have hu := (all_disconjugate_iff he hs).mpr ho.no_pair
  have hf := hm.nonflat_iff.mpr ((generic_iff he hs).mpr hnz)
  have hr := axis_ray he hs
  have hg := (ray_generic_iff he hs hr).mpr (by rw [axis_tidal he hs]; exact hnz)
  exact ⟨D,ho,hm,hm.complete,hu,hf,hr,hg,axis_tidal he hs,
    (axis_trace_cut he hs 0 2).trans_lt hneg,hk,hi,hh⟩

end Gravity.Plane
