import Gpt.GravityAuditOriginClock
import Gpt.GravityAuditOriginSpectrum
import Gpt.GravityBand

/-!
For any cofinal schedule and any symmetric continuous disconjugate
system, the exact set of origins with strictly positive lower limit
at any fixed rank is a countable union of closed null sets.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

theorem order_perturbation {M A : Mat n} (hM : M.IsHermitian) (hA : A.IsHermitian)
    (j : Fin (Fintype.card (Fin n))) :
    hM.eigenvalues₀ j ≤ hA.eigenvalues₀ j + amplitude (M-A) := by
  apply sub_le_iff_le_add.mp
  obtain ⟨S,hs,hh⟩ := (kHigh_iff_eigenvalue hM j).mpr (le_refl _)
  refine (kHigh_iff_eigenvalue hA j).mp ⟨S,hs,fun x hx => ?_⟩
  have he := form_bound (M-A) x
  rw [sub_mulVec,dotProduct_sub,abs_le] at he
  rw [sub_mul]
  linarith [hh x hx,he.2]

theorem closed_order_level {F : ℝ → Mat n} (hf : Continuous F)
    (hs : ∀ t, (F t).IsHermitian) (j : Fin (Fintype.card (Fin n))) (c : ℝ) :
    IsClosed {t | c ≤ (hs t).eigenvalues₀ j} := by
  have he : {t | c ≤ (hs t).eigenvalues₀ j} =
      ⋂ s : ℝ, {t | c ≤ (hs s).eigenvalues₀ j + amplitude (F t - F s)} := by
    ext t
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h s => h.trans (order_perturbation (hs t) (hs s) j),
      fun h => by simpa [amplitude] using h t⟩
  rw [he]
  exact isClosed_iInter fun _ => isClosed_le continuous_const
    (continuous_const.add (amplitude_cont (hf.sub continuous_const)))

def good_origins (Γ : ℝ → ℝ → Prop) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) (m : ℕ) : Set ℝ :=
  ⋂ u : ℝ, ⋂ v : ℝ, ⋂ _ : Tail Γ m u v,
    {x | 1/((m:ℝ)+1) ≤ (mCut_hermitian hd hs (u-x) (v+x)).eigenvalues₀ j}

theorem good_origins_closed (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) (m : ℕ) :
    IsClosed (good_origins Γ hd hs j m) := by
  apply isClosed_iInter
  intro u
  apply isClosed_iInter
  intro v
  apply isClosed_iInter
  intro _
  have ht : Continuous (fun x => mCut D (u-x) (v+x)) := by
    simp_rw [mSplit hd]
    exact ((mLeft_cont hd).comp (continuous_const.sub continuous_id')).add
      ((mRight_cont hd).comp (continuous_const.add continuous_id'))
  exact closed_order_level ht (fun x => mCut_hermitian hd hs (u-x) (v+x)) j _

theorem positive_origins_eq (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) :
    {x | 0 < sampledLimit (translated Γ x) j hd hs} = ⋃ m, good_origins Γ hd hs j m := by
  ext x
  simp only [good_origins,mem_ofPred_eq,mem_iUnion,mem_iInter]
  have hev (c : ℝ) :
      (∀ᶠ p in cutFilter (translated Γ x),
        (c:EReal) ≤ ((mCut_hermitian hd hs p.1 p.2).eigenvalues₀ j : EReal)) ↔
      ∃ r : ℝ, ∀ u v, Tail Γ r u v →
        c ≤ (mCut_hermitian hd hs (u-x) (v+x)).eigenvalues₀ j := by
    simp only [cut_eventually,EReal.coe_le_coe_iff]
    exact translated_tail x
  constructor
  · intro h
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
    obtain ⟨r,hr⟩ := (hev c).mp ((eventually_lt_of_lt_liminf hc').mono fun _ ht => ht.le)
    obtain ⟨i,hi⟩ := exists_nat_ge r
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt (EReal.coe_pos.mp hc)
    let m := max i l
    have hu : r ≤ m := hi.trans (by exact_mod_cast (show i ≤ m from le_max_left _ _))
    have hv : (l:ℝ)+1 ≤ m+1 := by exact_mod_cast Nat.add_le_add_right (show l ≤ m from le_max_right _ _) 1
    refine ⟨m,fun u v hp => ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) hv).trans
      (hl.le.trans (hr u v ⟨hp.1,hu.trans hp.2.1,hu.trans hp.2.2⟩))
  · rintro ⟨m,hm⟩
    exact (EReal.coe_pos.mpr (by positivity : 0 < 1 / ((m:ℝ)+1))).trans_le
      (le_liminf_of_le (h := (hev _).mpr ⟨m,hm⟩))

theorem positive_origins_nullFsigma (hc : Cofinal Γ) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (ha : ∀ t s, ¬ Conjugate D t s)
    (j : Fin (Fintype.card (Fin n))) :
    NullFsigma {x | 0 < sampledLimit (translated Γ x) j hd hs} := by
  have hz : SmallOrigins {x | 0 < sampledLimit (translated Γ x) j hd hs} := by
    apply (small_spectral_misses hc hd hs ha).mono
    intro x hx hcl
    have hh : MapClusterPt (canonicalLevel hd hs j)
        (cutFilter (translated Γ x)) (spectralCut hd hs j) :=
      MapClusterPt.continuousAt_comp (continuous_apply j).continuousAt hcl
    exact (not_lt.mpr (hh.liminf_le.trans (canonicalLevel_limit hd hs ha j).2.1)) hx
  have he := positive_origins_eq (Γ := Γ) hd hs j
  refine ⟨_,good_origins_closed hd hs j,fun m => ?_,he⟩
  rw [he] at hz
  exact measure_mono_null (subset_iUnion (good_origins Γ hd hs j) m) hz.null

end Gravity.Parallel
