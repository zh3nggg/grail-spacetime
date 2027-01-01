import Gpt.GravityAuditOriginPulse
import Gpt.GravityAuditOriginIntegral
import Gpt.GravityOscillationRank

/-! Any prescribed pair of finite levels with opposite signs at all
orders at once, with a fixed schedule independent of either level,
the set of origins and the screen dimension. -/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter Parallel Matrix
open scoped Matrix.Norms.Operator ContDiff Topology

variable {S : Set ℝ} {a b : ℝ} {n : ℕ}

namespace Origin

theorem schedule_eventually {P : ℝ × ℝ → Prop} (x : ℝ) :
    (∀ᶠ p in cutFilter (translated schedule x), P p) ↔
      ∀ᶠ i in atTop, P (center i - x, center i + x) := by
  rw [cut_eventually,translated_tail (P := fun u v => P (u,v))]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨k,hk⟩ := exists_nat_ge r
    filter_upwards [eventually_ge_atTop k] with i hi
    have hh := hk.trans ((by exact_mod_cast hi : (k:ℝ) ≤ i).trans (center_large i))
    exact hr _ _ ⟨⟨i,rfl,rfl⟩,hh,hh⟩
  · intro h
    obtain ⟨k,hk⟩ := eventually_atTop.1 h
    refine ⟨center k,?_⟩
    rintro u v ⟨⟨i,rfl,rfl⟩,hu,_⟩
    exact hk i (center_strict.le_iff_le.mp hu)

theorem schedule_frequently {P : ℝ × ℝ → Prop} (x : ℝ) :
    (∃ᶠ p in cutFilter (translated schedule x), P p) ↔
      ∃ᶠ i in atTop, P (center i - x, center i + x) := by
  rw [Filter.Frequently,Filter.Frequently,schedule_eventually]

theorem calibrated_limits (hS : NullFsigma S) (ha : 0 < a) (hb : b < 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ a ≤ cut (isoR 1 θ) 1 2 ∧
      deficit (isoQ 1 θ) = (b:EReal) ∧ ∀ x : ℝ,
      (x ∈ S → Tendsto (fun p : ℝ × ℝ => (cut (isoR 1 θ) p.1 p.2 : EReal))
        (cutFilter (translated schedule x)) (𝓝 (a:EReal))) ∧
      (x ∉ S → liminf (fun p : ℝ × ℝ => (cut (isoR 1 θ) p.1 p.2 : EReal))
        (cutFilter (translated schedule x)) = (b:EReal)) := by
  obtain ⟨θ,ht,hi,he,h₁,hz,hn,hh⟩ := calibrated hS ha hb
  have ho := shear_free zero_lt_one ht
  refine ⟨θ,ht,?_,?_,?_⟩
  · have hu := cut_bound hi ho.nonneg (u := 1) (v := 2) (by norm_num) (by norm_num)
    rw [ho.cut_formula,h₁,hz 2 le_rfl]
    linarith
  · rw [deficit_integrable hi ho.nonneg,he,neg_neg]
  · intro x
    constructor
    · intro hx
      exact hit_limit ho hi he hz ((schedule_eventually x).mpr ((hh x).1 hx))
    · intro hx
      exact miss_limit ho hi he hz hn ((schedule_frequently x).mpr ((hh x).2 hx))

end Origin

namespace Parallel

def IsotropicProfile (D : ℝ → Mat n) : Prop :=
  ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ t, D t = R t • (1 : Mat n)) ∧
    ∀ u v, mCut D u v = cut R u v • (1 : Mat n)

theorem exact_origins (_hn : 0 < n) (hS : NullFsigma S) (ha : 0 < a) (hb : b < 0) :
    ∃ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      common D = ⊥ ∧ (∀ r s, ¬ Conjugate D r s) ∧ IsotropicProfile D ∧
      ∀ j, canonicalLevel hd.continuous hs j = (b:EReal) ∧ ∀ x : ℝ,
        (x ∈ S → Tendsto (spectralCut hd.continuous hs j)
          (cutFilter (translated Origin.schedule x)) (𝓝 (a:EReal))) ∧
        (x ∉ S → sampledLimit (translated Origin.schedule x) j hd.continuous hs = (b:EReal)) := by
  obtain ⟨θ,ht,h₁,h₂,hh⟩ := Origin.calibrated_limits hS ha hb
  let R := isoR 1 θ
  let D : ℝ → Mat n := fun t => R t • (1 : Mat n)
  have heq : prescribedSource (1 : Mat n) 0 θ = D := by
    funext t
    simp [prescribedSource,prescribedShape,D,R,isoR,isoQ,
      smul_smul,sq,add_smul]
  obtain ⟨hd,hs,hb'⟩ := prescribed_regular (P := (1 : Mat n)) (Q := 0)
    (by simp [Matrix.IsSymm]) (by simp [Matrix.IsSymm]) ht
  rw [heq] at hd hs hb'
  have hn := (whole_iff_disconjugate hd.continuous hs).mp ⟨_,hb'⟩
  have hm (u v : ℝ) : mCut D u v = cut R u v • (1 : Mat n) := by
    unfold mCut cut D
    rw [intervalIntegral.integral_smul_const]
  have hz : common D = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hw := common_action hd.continuous hx 1 2
    rw [hm,Matrix.smul_mulVec,Matrix.one_mulVec] at hw
    exact (smul_eq_zero.mp hw).resolve_left (ha.trans_le h₁).ne'
  refine ⟨D,hd,hs,hz,hn,⟨R,isoR_smooth ht 1,fun _ => rfl,hm⟩,fun j => ?_⟩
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
  · intro x
    change (_ → Tendsto (spectralCut hd.continuous hs j) _ _) ∧
      (_ → liminf (spectralCut hd.continuous hs j) _ = _)
    rw [hf]
    exact hh x

end Parallel
end Gravity
