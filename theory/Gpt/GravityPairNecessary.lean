import Gpt.GravityAuditOriginTheorem

/-! The two cuts of a single lower limit. The strict superlevel argument
also detects the obstruction to a uniform negative margin. -/
noncomputable section
namespace Gravity
open Matrix Module MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology

def IsFσ (A : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ i, IsClosed (K i)) ∧ A = ⋃ i, K i

def PairClass (A B : Set ℝ) : Prop :=
  A ⊆ B ∧ IsFσ A ∧ (∃ E : ℕ → Set ℝ, (∀ j, IsFσ (E j)) ∧ B = ⋂ j, E j) ∧ SmallOrigins B

namespace Parallel
variable {n : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop}

def level_origins (t : ℝ) (Γ : ℝ → ℝ → Prop) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) (m : ℕ) : Set ℝ :=
  ⋂ u : ℝ, ⋂ v : ℝ, ⋂ _ : Tail Γ m u v,
    {x | t + 1/((m:ℝ)+1) ≤ (mCut_hermitian hd hs (u-x) (v+x)).eigenvalues₀ j}

theorem level_origins_closed (t : ℝ) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) (m : ℕ) :
    IsClosed (level_origins t Γ hd hs j m) := by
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

theorem level_origins_eq (t : ℝ) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (j : Fin (Fintype.card (Fin n))) :
    {x | (t:EReal) < sampledLimit (translated Γ x) j hd hs} = ⋃ m, level_origins t Γ hd hs j m := by
  ext x
  simp only [level_origins,mem_ofPred_eq,mem_iUnion,mem_iInter]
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
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc))
    let m := max i l
    have hu : r ≤ m := hi.trans (by exact_mod_cast (show i ≤ m from le_max_left _ _))
    have hv : (l:ℝ)+1 ≤ m+1 := by exact_mod_cast Nat.add_le_add_right (show l ≤ m from le_max_right _ _) 1
    refine ⟨m,fun u v hp => ?_⟩
    exact (add_le_of_le_sub_left ((one_div_le_one_div_of_le (by positivity) hv).trans hl.le)).trans
      (hr u v ⟨hp.1,hu.trans hp.2.1,hu.trans hp.2.2⟩)
  · rintro ⟨m,hm⟩
    exact (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t (by positivity : 0 < 1 / ((m:ℝ)+1)))).trans_le
      (le_liminf_of_le (h := (hev _).mpr ⟨m,hm⟩))

theorem strict_level_fsigma (Γ : ℝ → ℝ → Prop) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (j : Fin (Fintype.card (Fin n))) (t : ℝ) :
    IsFσ {x | (t:EReal) < sampledLimit (translated Γ x) j hd hs} :=
  ⟨_, level_origins_closed t hd hs j, level_origins_eq t hd hs j⟩

theorem weak_level_fsigmadelta (Γ : ℝ → ℝ → Prop) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (j : Fin (Fintype.card (Fin n))) :
    ∃ E : ℕ → Set ℝ, (∀ i, IsFσ (E i)) ∧
      {x | 0 ≤ sampledLimit (translated Γ x) j hd hs} = ⋂ i, E i := by
  refine ⟨_,fun i => strict_level_fsigma Γ hd hs j (-(1/((i:ℝ)+1))),?_⟩
  ext x
  simp only [mem_ofPred_eq,mem_iInter]
  constructor
  · intro h i
    have hp : -(1/((i:ℝ)+1)) < 0 := neg_neg_of_pos (by positivity)
    exact lt_of_lt_of_le (by exact_mod_cast hp : ((-(1/((i:ℝ)+1)):ℝ):EReal) < 0) h
  · intro h
    by_contra! hneg
    obtain ⟨t,ht,ht'⟩ := EReal.exists_between_coe_real hneg
    have ht0 : t < 0 := by exact_mod_cast ht'
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt (neg_pos.mpr ht0)
    exact (not_lt_of_ge (EReal.coe_le_coe_iff.mpr (by linarith : t ≤ -(1/((i:ℝ)+1))))) ((h i).trans ht)

theorem weak_margin_fsigma (Γ : ℝ → ℝ → Prop) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (j : Fin (Fintype.card (Fin n)))
    {t : ℝ} (ht : t < 0)
    (h : ∀ x, sampledLimit (translated Γ x) j hd hs < 0 →
      sampledLimit (translated Γ x) j hd hs ≤ (t:EReal)) :
    IsFσ {x | 0 ≤ sampledLimit (translated Γ x) j hd hs} := by
  have he : {x | 0 ≤ sampledLimit (translated Γ x) j hd hs} =
      {x | (t:EReal) < sampledLimit (translated Γ x) j hd hs} := by
    ext x
    exact ⟨fun hx => lt_of_lt_of_le (by exact_mod_cast ht : (t:EReal) < 0) hx,
      fun hx => le_of_not_gt fun hneg => not_lt_of_ge (h x hneg) hx⟩
  rw [he]
  exact strict_level_fsigma Γ hd hs j t

theorem pair_necessary (hc : Cofinal Γ) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ r s, ¬ GlobalConjugate D r s) (j : Fin (Fintype.card (Fin n)))
    (hk : finrank ℝ (common D) ≤ j.val) :
    PairClass {x | 0 < sampledLimit (translated Γ x) j hd hs}
      {x | 0 ≤ sampledLimit (translated Γ x) j hd hs} := by
  refine ⟨fun x hx => (show (0:EReal) < sampledLimit (translated Γ x) j hd hs from hx).le, ?_,weak_level_fsigmadelta Γ hd hs j,?_⟩
  · simpa only [EReal.coe_zero] using strict_level_fsigma Γ hd hs j 0
  · apply (small_false_signs hc hd hs (fun r s => mt (conjugate_iff_global hd).mp (ha r s))).mono
    exact fun _ hx => ⟨j,hk,hx⟩

end Parallel
end Gravity

