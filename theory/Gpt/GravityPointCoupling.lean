import Gpt.GravityPointJacobiBlind
import Gpt.GravityPointMirror

/-!
Sharp past observability for one missing transverse direction.
A coupling at any earlier phase is sufficient without a size
threshold. If no such coupling occurred, a reflection preserves
the entire earlier waveform and exchanges invisible targets.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {a b : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {M : Mat n}

theorem Preserved.commutes (h : Preserved M e) (hs : M.IsSymm) (x : FieldVec n) :
    M *ᵥ (mirror e *ᵥ x) = mirror e *ᵥ (M *ᵥ x) := by
  obtain ⟨c,hc⟩ := h
  rw [mirror_apply,mirror_apply,mulVec_sub,mulVec_smul,symm_dot hs e,hc,smul_dotProduct,
    smul_eq_mul,smul_smul]
  congr 2
  ring

theorem Preserved.invariant (h : Preserved M e) (hs : M.IsSymm) (he : e ≠ 0) :
    (mirror e)ᵀ * M * mirror e = M := by
  have hc : M * mirror e = mirror e * M := by
    ext i j
    have hh := h.commutes hs (basis j)
    rw [mulVec_mulVec,mulVec_mulVec] at hh
    simpa [basis,Matrix.mulVec_single] using congrFun hh i
  rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc,mirror_orthogonal he,one_mul]

theorem past_mirror (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : e ≠ 0)
    (hp : ∀ t < b, Preserved (D t) e) :
    EqOn D (inFrame (mirror e) D) (Iic b) := by
  have hc : IsClosed {t | D t = inFrame (mirror e) D t} :=
    isClosed_eq hd (inFrame_cont hd _)
  have hi : Iio b ⊆ {t | D t = inFrame (mirror e) D t} :=
    fun t ht => ((hp t ht).invariant (hs t) he).symm
  have hh := closure_minimal hi hc
  rw [closure_Iio] at hh
  exact fun _ ht => hh ht

theorem identical_before (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hp : ∀ t < b, Preserved (D t) e) (v₀ : ℝ) :
    pastSample D S (co b v₀ e) = pastSample D S (co b v₀ (-e)) := by
  have hi := past_mirror hd hs hf.2.1 hp
  ext r
  let p := event r
  let q := co b v₀ e
  have hu : EqOn D (inFrame (mirror e) D) (Icc (p u) (q u)) := hi.mono (fun _ h => h.2)
  have hh := (reach_eq_on (p := p) (q := q) hu).trans
    (spatial_reach hs (mirror_orthogonal hf.2.1) (a := 0) (by simp) p q)
  have hx : spatial (mirror e) 0 p = p := by
    have ht : trans p ⬝ᵥ e = 0 := hf.perp r.1.property
    rw [spatial_eq,add_zero,mirror_fixed ht]
    exact co_trans p
  have hy : spatial (mirror e) 0 q = co b v₀ (-e) := by
    rw [spatial_eq,add_zero]
    change co b v₀ (mirror e *ᵥ e) = _
    rw [mirror_reversed hf.2.1]
  rw [hx,hy] at hh
  exact hh

theorem coupled_of_resolves (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : ResolvesAt D S b) : ∃ t < b, ¬ Preserved (D t) e := by
  by_contra! hp
  have hh := (h e (-e) 0 0 (identical_before hf hd hs hp 0)).1
  have h₂ : (2 : ℝ) • e = 0 := by rw [two_smul,← sub_neg_eq_add,← hh,sub_self]
  exact hf.2.1 ((smul_eq_zero.mp h₂).resolve_left two_ne_zero)

theorem hyperplane_resolves_iff (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (b : ℝ) :
    ResolvesAt D S b ↔ ∃ t < b, ¬ Preserved (D t) e := by
  refine ⟨coupled_of_resolves hf hd hs,?_⟩
  rintro ⟨t,ht,hn⟩
  apply (resolvesAt_iff hf.1 hd hs ha b).mpr
  intro z hz
  by_contra h₀
  exact hn ((hz.normal hf hd hs ha h₀).preserved hf hd hs ha t ht)

theorem hyperplane_all_iff (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b) :
    Function.Injective (pastSample D S) ↔ ∀ b, ∃ t < b, ¬ Preserved (D t) e := by
  rw [injective_iff_all_phases ⟨_,hf.1⟩ hd]
  exact forall_congr' (hyperplane_resolves_iff hf hd hs ha)

end Gravity.Plane
