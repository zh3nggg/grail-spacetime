import Gpt.GravityOriginPairTable
import Gpt.GravityOriginPairSync
import Gpt.GravityAuditOriginBlend

/-!
Joint classification of strictly positive and nonnegative lower-limit
sets for translated cuts of a disconjugate matrix equation.
-/
noncomputable section
namespace Gravity

open Filter MeasureTheory Set Matrix Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {A B Z : Set ℝ} {a b : ℝ} {n : ℕ}

theorem SmallOrigins.has_cover (hs : SmallOrigins B) :
    ∃ Z : Set ℝ, NullFsigma Z ∧ B ⊆ Z := by
  obtain ⟨K,hc,hz,hb⟩ := hs
  exact ⟨⋃ i, K i,⟨K,hc,hz,rfl⟩,hb⟩

namespace Origin

theorem gate_of_fsigma (h : IsFσ A) : ∃ f : ℝ → ℝ, Gate A f := by
  obtain ⟨K,hc,rfl⟩ := h
  obtain ⟨q,hq⟩ := gauge_exists hc
  obtain ⟨f,hf,_⟩ := gate_of_gauge hc hq
  exact ⟨f,hf⟩

/-- Only the outer selector needs a measure bound. The countably many
intermediate upper sets may have positive or infinite measure. -/
theorem pair_selector (h : PairClass A B) (hz : NullFsigma Z) (hbz : B ⊆ Z)
    (ha : 0 < a) (hb : b < 0) : ∃ f, PairSelector A B Z a b f := by
  obtain ⟨hab,hA,⟨E,hE,hB⟩,_⟩ := h
  obtain ⟨fA,ga⟩ := gate_of_fsigma hA
  have hh : ∀ j, A ⊆ E j := fun j x hx =>
    mem_iInter.mp (show x ∈ ⋂ j, E j by rw [← hB]; exact hab hx) j
  obtain ⟨f,g,sync⟩ := synchronized_gates (A := A) (E := E) hA hE hh
  have hd := sub_pos.mpr (hb.trans ha)
  have he : 0 < -b/(a-b)^2 := div_pos (neg_pos.mpr hb) (pow_pos hd _)
  obtain ⟨fZ,fd,fi,ft,fr,fz,fo,fw⟩ := selective_plateau hz he
  have gz : Gate Z fZ :=
    ⟨fd,fr,fo,fun x => (fw x).1,fun x => (fw x).2⟩
  obtain ⟨p,hp,hr,h₁,hw⟩ := blend hB hab hbz ga gz g sync ha (neg_pos.mpr hb)
  have hl (t : ℝ) : p t ^ 2 ≤ fZ t ^ 2 :=
    pow_le_pow_left₀ (hr t).1 (hr t).2 2
  have hi : Integrable (fun t => p t ^ 2) := by
    refine fi.mono' (hp.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hl _
  refine ⟨p,hp,hi,(integral_mono hi fi hl).trans_lt ft,
    fun t => ⟨(hr t).1,(hr t).2.trans (fr t).2⟩,?_,h₁,?_⟩
  · intro t ht
    exact le_antisymm ((hr t).2.trans_eq (fz t ht)) (hr t).1
  · simpa only [sub_eq_add_neg] using hw

end Origin

namespace Parallel

/-- Fixed schedule and both levels, with a strictly negative finite cut. -/
theorem paired_profiles_with_cut (hn : 0 < n) (h : PairClass A B)
    (hz : NullFsigma Z) (hbz : B ⊆ Z) (ha : 0 < a) (hb : b < 0) :
    ∃ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      common D = ⊥ ∧ (∀ r s, ¬ GlobalConjugate D r s) ∧ IsotropicProfile D ∧
      (mCut D 0 2).trace < 0 ∧
      ∀ j, canonicalLevel hd.continuous hs j = (b:EReal) ∧
        OriginTable A B Z a b (spectralCut hd.continuous hs j) := by
  obtain ⟨f,g⟩ := Origin.pair_selector h hz hbz ha hb
  obtain ⟨θ,ht,h₁,h₀,h₂,hh⟩ := g.table ha hb
  let R := isoR 1 θ
  let D : ℝ → Mat n := fun t => R t • (1 : Mat n)
  have heq : prescribedSource (1 : Mat n) 0 θ = D := by
    funext t
    simp [prescribedSource,prescribedShape,D,R,isoR,isoQ,
      smul_smul,sq,add_smul]
  obtain ⟨hd,hs,hb'⟩ := prescribed_regular (P := (1 : Mat n)) (Q := 0)
    (by simp [Matrix.IsSymm]) (by simp [Matrix.IsSymm]) ht
  rw [heq] at hd hs hb'
  have hnc := (whole_iff_disconjugate hd.continuous hs).mp ⟨_,hb'⟩
  have hm (u v : ℝ) : mCut D u v = cut R u v • (1 : Mat n) := by
    unfold mCut cut D
    rw [intervalIntegral.integral_smul_const]
  have hker : common D = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hw := common_action hd.continuous hx 1 2
    rw [hm,Matrix.smul_mulVec,Matrix.one_mulVec] at hw
    exact (smul_eq_zero.mp hw).resolve_left (ha.trans_le h₁).ne'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hneg : (mCut D 0 2).trace < 0 := by
    rw [hm,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
    exact mul_neg_of_neg_of_pos h₀ hn'
  refine ⟨D,hd,hs,hker,fun u v => mt (conjugate_iff_global hd.continuous).mpr (hnc u v),
    ⟨R,isoR_smooth ht 1,fun _ => rfl,hm⟩,hneg,fun j => ?_⟩
  have hf : spectralCut hd.continuous hs j = fun p => (cut R p.1 p.2 : EReal) := by
    funext p
    exact congrArg (fun x : ℝ => (x : EReal))
      (scalar_eigen (mCut_hermitian hd.continuous hs p.1 p.2) j (hm p.1 p.2))
  constructor
  · have hw : Tendsto (spectralCut hd.continuous hs j) (affineEnd ×ˢ affineEnd)
        (𝓝 (deficit (isoQ 1 θ))) := by
      rw [hf]
      exact (shear_free zero_lt_one ht).affine_limit
    exact hw.liminf_eq.trans h₂
  · rw [hf]
    exact hh

theorem paired_profiles (hn : 0 < n) (h : PairClass A B)
    (hz : NullFsigma Z) (hbz : B ⊆ Z) (ha : 0 < a) (hb : b < 0) :
    ∃ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      common D = ⊥ ∧ (∀ r s, ¬ GlobalConjugate D r s) ∧ IsotropicProfile D ∧
      ∀ j, canonicalLevel hd.continuous hs j = (b:EReal) ∧
        OriginTable A B Z a b (spectralCut hd.continuous hs j) := by
  obtain ⟨D,hd,hs,hk,hc,hi,_,ht⟩ := paired_profiles_with_cut hn h hz hbz ha hb
  exact ⟨D,hd,hs,hk,hc,hi,ht⟩

def PairedOrigins (j : Fin (Fintype.card (Fin n))) (A B : Set ℝ) : Prop :=
  ∃ (Γ : ℝ → ℝ → Prop) (D : ℝ → Mat n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm),
    Cofinal Γ ∧ (∀ r s, ¬ GlobalConjugate D r s) ∧ finrank ℝ (common D) ≤ j.val ∧
    A = {x | 0 < sampledLimit (translated Γ x) j hd hs} ∧
    B = {x | 0 ≤ sampledLimit (translated Γ x) j hd hs}

/-- The exact joint classification. Both signs refer to the same rank,
profile, schedule and translated unpruned samples. -/
theorem origin_pair_classification (j : Fin (Fintype.card (Fin n))) (A B : Set ℝ) :
    PairedOrigins j A B ↔ PairClass A B := by
  constructor
  · rintro ⟨Γ,D,hd,hs,hc,ha,hk,rfl,rfl⟩
    exact pair_necessary hc hd hs ha j hk
  · intro h
    have hn : 0 < n := by simpa using Nat.zero_lt_of_lt j.isLt
    obtain ⟨Z,hz,hbz⟩ := h.2.2.2.has_cover
    obtain ⟨D,hd,hs,hk,hc,_,ht⟩ := paired_profiles hn h hz hbz zero_lt_one neg_one_lt_zero
    refine ⟨Origin.schedule,D,hd.continuous,hs,Origin.schedule_cofinal,hc,?_,
      ((ht j).2.loci h.1 zero_lt_one)⟩
    rw [hk,finrank_bot]
    exact Nat.zero_le _

end Parallel
end Gravity
