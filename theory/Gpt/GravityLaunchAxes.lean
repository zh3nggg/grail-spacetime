import Gpt.GravityLaunchOscillation
import Mathlib.Analysis.Convex.Radon

/-!
For a fixed finite launch table the short-window problem reduces to
its four-element subsets.  The receiver has three affine coordinates.
We apply Helly to closed and open half-spaces together, including the
boundary convention that equality gives a positive answer.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}

def AnswersIn (U : Set Shot) (A B : Mat 2) : Prop :=
  ∀ s : Level, ∃ y : Level, ∀ i ∈ U,
    (i.2 ≤ level A s i.1 ↔ i.2 ≤ level B y i.1)

theorem answerMatch.incl (h : answerMatch U A B) : AnswersIn U A B := by
  obtain ⟨P,hP⟩ := h
  exact fun s => ⟨P s,fun i hi => Set.ext_iff.mp (hP s) ⟨i,hi⟩⟩

theorem AnswersIn.restrict (h : AnswersIn U A B) (hw : W ⊆ U) : AnswersIn W A B := by
  intro s
  obtain ⟨y,hy⟩ := h s
  exact ⟨y,fun i hi => hy i (hw hi)⟩

theorem AnswersIn.strict (h : AnswersIn U A B) (hf : U.Finite)
    {K : Set (↥U)} (he : ∃ s, strictAnswers U A s K) : ∃ s, strictAnswers U B s K := by
  obtain ⟨s,hs⟩ := he
  obtain ⟨y,hy⟩ := h s
  have heq : answers U B y = K := by
    ext i
    change i.val.2 ≤ level B y i.val.1 ↔ _
    rw [← hy i.val i.property]
    exact ⟨fun h₀ => Classical.byContradiction fun hn => (not_lt.mpr h₀) ((hs i).2 hn),
      fun hi => ((hs i).1 hi).le⟩
  rw [← heq]
  exact answers_strict hf B y

theorem answerMatch_iff (hf : U.Finite) :
    answerMatch U A B ↔ AnswersIn U A B ∧ AnswersIn U B A := by
  refine ⟨fun h => ⟨h.incl,h.symm.incl⟩,fun h => answer_equiv hf ?_⟩
  exact fun _ => ⟨h.1.strict hf,h.2.strict hf⟩

theorem BinaryBook.incl (h : BinaryBook D E U a b) (hg : Signal D a b A)
    (hh : Signal E a b B) : AnswersIn U A B := by
  obtain ⟨P,hP⟩ := record hg
  obtain ⟨Q,hQ⟩ := record hh
  obtain ⟨V,hV⟩ := h
  intro s
  refine ⟨Q (V (P.symm s)),?_⟩
  rintro ⟨z,r⟩ hi
  have he := hV (P.symm s) z r hi
  rwa [hP,hQ,P.apply_symm_apply] at he

theorem convex_code (A B : Mat 2) (s : Level) (i : Shot) :
    Convex ℝ {y : Level | i.2 ≤ level A s i.1 ↔ i.2 ≤ level B y i.1} := by
  intro x hx y hy d e hd he hde
  simp only [Set.mem_ofPred_eq,level,dotProduct_add,dotProduct_smul,smul_eq_mul] at hx hy ⊢
  by_cases hp : i.2 ≤ bary i.1 ⬝ᵥ s + residue A i.1
  · have hm := add_le_add (mul_le_mul_of_nonneg_left (hx.mp hp) hd)
      (mul_le_mul_of_nonneg_left (hy.mp hp) he)
    exact iff_of_true hp (by linear_combination hm - (i.2 - residue B i.1)*hde)
  have h₁ := lt_of_not_ge (mt hx.mpr hp)
  have h₂ := lt_of_not_ge (mt hy.mpr hp)
  refine iff_of_false hp (not_le_of_gt ?_)
  rcases hd.eq_or_lt with h|h
  · have he' : e = 1 := by linarith
    simpa [← h,he'] using h₂
  have hm := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ h)
    (mul_le_mul_of_nonneg_left h₂.le he)
  linear_combination hm + (i.2 - residue B i.1)*hde

theorem helly_codes (hf : U.Finite)
    (h : ∀ W ⊆ U, W.encard ≤ 4 → AnswersIn W A B) : AnswersIn U A B := by
  classical
  intro s
  let F (i : Shot) := {y : Level | i.2 ≤ level A s i.1 ↔ i.2 ≤ level B y i.1}
  have hi (I : Finset Shot) (hu : I ⊆ hf.toFinset)
      (hc : I.card ≤ finrank ℝ Level + 1) : (⋂ i ∈ I, F i).Nonempty := by
    have hs : (I : Set Shot) ⊆ U := fun i hi => hf.mem_toFinset.mp (hu hi)
    have h₀ : I.card ≤ 4 := by simpa [Level,finrank_pi] using hc
    obtain ⟨y,hy⟩ := h _ hs (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h₀) s
    exact ⟨y,mem_iInter₂.mpr fun i hi => hy i hi⟩
  obtain ⟨y,hy⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := F)
    (fun i _ => convex_code A B s i) hi
  exact ⟨y,fun i hu => mem_iInter₂.mp hy i (hf.mem_toFinset.mpr hu)⟩

theorem answerMatch_helly (hf : U.Finite)
    (h : ∀ W ⊆ U, W.encard ≤ 4 → answerMatch W A B) :
    answerMatch U A B :=
  (answerMatch_iff hf).mpr ⟨helly_codes hf (fun W hu hc => (h W hu hc).incl),
    helly_codes hf (fun W hu hc => (h W hu hc).symm.incl)⟩

theorem book_helly (hg : Signal D a b A) (hh : Signal E a b B) (hf : U.Finite) :
    BinaryBook D E U a b ↔ (∀ W ⊆ U, W.encard ≤ 4 → BinaryBook D E W a b) := by
  constructor
  · rintro ⟨P,hP⟩ W hw _
    exact ⟨P,fun p z r hi => hP p z r (hw hi)⟩
  intro h
  apply book_from_match hg hh
  apply answerMatch_helly hf
  intro W hw hc
  exact (answerMatch_iff (hf.subset hw)).mpr
    ⟨(h W hw hc).incl hg hh,(h W hw hc).symm.incl hh hg⟩

end Gravity.Plane.Grid
end

/-!
Each subset of at most four shots either has only a single transverse
quadratic degree of freedom on a line, or the affine displacement space
has codimension at most one. A remaining dual sign can be observed
directly by choosing the corresponding complementary answers.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}

def affineTable (U : Set Shot) : Level →ₗ[ℝ] (↥U → ℝ) where
  toFun s i := bary i.val.1 ⬝ᵥ s
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => dotProduct_smul _ _ _

def offsetTable (U : Set Shot) : Mat 2 →ₗ[ℝ] (↥U → ℝ) :=
  LinearMap.pi fun i => residueLinear i.val.1

def heights (U : Set Shot) : ↥U → ℝ := fun i => i.val.2

def biasTable (U : Set Shot) (A : Mat 2) := offsetTable U A - heights U

theorem biasTable_apply (i : ↥U) (s : Level) :
    (affineTable U s + biasTable U A) i = level A s i.val.1 - i.val.2 := by
  change bary i.val.1 ⬝ᵥ s + (residue A i.val.1 - i.val.2) = _
  rw [level,add_sub_assoc]

abbrev Coeff (U : Set Shot) := (↥U → ℝ) →ₗ[ℝ] ℝ
variable {φ : Coeff U}

def Tests (U : Set Shot) (L : Mat 2 →ₗ[ℝ] ℝ) : Prop :=
  ∃ W ⊆ U, W.encard ≤ 4 ∧ ∃ φ : Coeff W,
    LinearMap.range (affineTable W) = LinearMap.ker φ ∧
    φ (heights W) = 0 ∧ L 1 = 0 ∧ L = φ.comp (offsetTable W)

theorem Tests.one (h : Tests U L) : L 1 = 0 := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := h
  exact h

theorem Tests.smul (h : Tests U L) (hd : d ≠ 0) : Tests U (d • L) := by
  obtain ⟨W,hw,hc,φ,hφ,hp,hl,rfl⟩ := h
  refine ⟨W,hw,hc,d • φ,?_,by simp [hp],by simp [hl],rfl⟩
  rw [hφ]
  ext v
  simp [hd]

theorem nullspace (hc : U.encard ≤ 4) (hi : Function.Injective (affineTable U)) :
    ∃ φ : Coeff U, LinearMap.range (affineTable U) = LinearMap.ker φ := by
  classical
  have hf : U.Finite := finite_of_encard_le_coe (k := 4) (by exact_mod_cast hc)
  let := hf.fintype
  by_cases hh : LinearMap.range (affineTable U) = ⊤
  · exact ⟨0,by simp [hh]⟩
  obtain ⟨φ,hφ,hp⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hh)
  have hc' : Fintype.card (↥U) ≤ 4 := by
    rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card] at hc
    exact_mod_cast hc
  have hm := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  rw [finrank_pi] at hm
  refine ⟨φ,Submodule.eq_of_le_of_finrank_le hp ?_⟩
  rw [LinearMap.finrank_range_of_inj hi]
  simp only [Level,finrank_pi,Fintype.card_fin]
  omega

theorem affine_lift (hφ : LinearMap.range (affineTable U) = LinearMap.ker φ)
    {x : ↥U → ℝ} (he : φ x = φ (biasTable U A)) :
    ∃ s, affineTable U s + biasTable U A = x := by
  have hi : x - biasTable U A ∈ LinearMap.range (affineTable U) := by
    rw [hφ,LinearMap.mem_ker,map_sub,he,sub_self]
  obtain ⟨s,hs⟩ := hi
  exact ⟨s,by rw [hs,sub_add_cancel]⟩

theorem coeff_sum [Fintype (↥U)] (φ : Coeff U) (x : ↥U → ℝ) :
    φ x = ∑ i, x i * φ ((Pi.basisFun ℝ (↥U)) i) := by
  have he := congrArg φ ((Pi.basisFun ℝ (↥U)).sum_repr x)
  simpa only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] using he.symm

theorem AnswersIn.coeff (h : AnswersIn U A B) (hf : U.Finite)
    (hφ : LinearMap.range (affineTable U) = LinearMap.ker φ)
    (hp : 0 < φ (biasTable U A)) : 0 < φ (biasTable U B) := by
  classical
  let := hf.fintype
  let r : ↥U → ℝ := fun i => φ ((Pi.basisFun ℝ (↥U)) i)
  have hn : ∃ i, r i ≠ 0 := by
    by_contra! hh
    rw [coeff_sum] at hp
    change 0 < ∑ i, biasTable U A i * r i at hp
    simp [hh] at hp
  have hr : 0 < φ r := by
    rw [coeff_sum]
    change 0 < ∑ i, r i * r i
    obtain ⟨i,hi⟩ := hn
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (r j))
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  let c := φ (biasTable U A) / φ r
  have hc : 0 < c := div_pos hp hr
  obtain ⟨s,hs⟩ := affine_lift hφ (A := A) (x := c • r)
    (by rw [map_smul,smul_eq_mul,show c = φ (biasTable U A) / φ r from rfl,div_mul_cancel₀ _ hr.ne'])
  obtain ⟨y,hy⟩ := h.strict hf (answers_strict hf A s)
  have he : φ (affineTable U y + biasTable U B) = φ (biasTable U B) := by
    have hu : affineTable U y ∈ LinearMap.ker φ := hφ ▸ LinearMap.mem_range_self _ _
    rw [map_add,LinearMap.mem_ker.mp hu,zero_add]
  rw [← he,coeff_sum]
  have hi (i : ↥U) (hn' : r i ≠ 0) : 0 < (affineTable U y + biasTable U B) i * r i := by
    have hh := congrFun hs i
    rw [biasTable_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [biasTable_apply]
    rcases hn'.lt_or_gt with h₁|h₁
    · have h₂ : i ∉ answers U A s := not_le.mpr (sub_neg.mp
        (hh.symm ▸ mul_neg_of_pos_of_neg hc h₁ : level A s i.val.1 - i.val.2 < 0))
      exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hy i).2 h₂)) h₁
    have h₂ : i ∈ answers U A s := (sub_pos.mp
      (hh.symm ▸ mul_pos hc h₁ : 0 < level A s i.val.1 - i.val.2)).le
    exact mul_pos (sub_pos.mpr ((hy i).1 h₂)) h₁
  change 0 < ∑ i, (affineTable U y + biasTable U B) i * r i
  obtain ⟨i,hh⟩ := hn
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,hi i hh⟩
  by_cases hz : r j = 0
  · simp [hz]
  exact (hi j hz).le

theorem BinaryBook.test (h : BinaryBook D E U a b) (hg : Signal D a b A)
    (hh : Signal E a b B) (hp : Tests U L) : 0 < L A ↔ 0 < L B := by
  obtain ⟨W,hw,hc,φ,hφ,hr,_,rfl⟩ := hp
  have hf : W.Finite := finite_of_encard_le_coe (k := 4) (by exact_mod_cast hc)
  have hu : 0 < φ (biasTable W A) ↔ 0 < φ (biasTable W B) := by
    exact ⟨((h.incl hg hh).restrict hw).coeff hf hφ,
      ((h.symm.incl hh hg).restrict hw).coeff hf hφ⟩
  simpa [biasTable,hr] using hu

theorem coeff_suffices (hφ : LinearMap.range (affineTable U) = LinearMap.ker φ)
    (hp : ∃ d > (0:ℝ), φ (biasTable U B) = d * φ (biasTable U A)) :
    AnswersIn U A B := by
  intro s
  obtain ⟨d,hd,he⟩ := hp
  have hu : affineTable U s ∈ LinearMap.ker φ := by rw [← hφ]; exact LinearMap.mem_range_self _ _
  obtain ⟨y,hy⟩ := affine_lift hφ (A := B) (x := d • (affineTable U s + biasTable U A))
    (by rw [map_smul,map_add,LinearMap.mem_ker.mp hu,zero_add,smul_eq_mul,he])
  refine ⟨y,fun i hi => ?_⟩
  have hh := congrFun hy ⟨i,hi⟩
  rw [Pi.smul_apply,smul_eq_mul,biasTable_apply,biasTable_apply] at hh
  rw [← sub_nonneg,← sub_nonneg (b := i.2) (a := level B y i.1),hh]
  exact (mul_nonneg_iff_of_pos_left hd).symm


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}

theorem line_reduction (hi : ¬ Function.Injective (affineTable U))
    (hne : U.Nonempty) :
    ∃ L : Mat 2 →ₗ[ℝ] ℝ, L 1 = 1 ∧
      ∀ A : Mat 2, VanishesModuloAffine (Prod.fst '' U) (A - L A • (1:Mat 2)) := by
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨s,hs,hn⟩ := hi
  let r : StationPoint := ![s 1 - s 0,s 2 - s 0]
  have h (z : StationPoint) (hz : z ∈ Prod.fst '' U) : s 0 + z ⬝ᵥ r = 0 := by
    obtain ⟨i,hi,rfl⟩ := hz
    have hh := congrFun hs ⟨i,hi⟩
    change bary i.1 ⬝ᵥ s = 0 at hh
    simp [bary,r,dotProduct,Fin.sum_univ_succ] at hh ⊢
    linarith
  have hr : r ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := hne
    have h₀ : s 0 = 0 := by simpa [he] using h _ (mem_image_of_mem Prod.fst hi)
    have h₁ := congrFun he 0
    have h₂ := congrFun he 1
    simp [r,h₀] at h₁ h₂
    exact hn (by ext j; fin_cases j <;> simp [h₀,h₁,h₂])
  have hu : axial r ≠ 0 := by
    intro he
    have h₁ := congrFun he 0
    have h₂ := congrFun he 1
    simp [axial] at h₁ h₂
    exact hr (by ext j; fin_cases j <;> simp [h₁,h₂])
  refine ⟨radialAt (axial r),radial_one hu,fun A => ?_⟩
  let v : StationPoint := (A+Aᵀ-A.trace • (1:Mat 2)) *ᵥ r
  let d := axial r ⬝ᵥ axial r
  have hd : d ≠ 0 := dotProduct_self_eq_zero.ne.mpr hu
  have hv : VanishesModuloAffine (Prod.fst '' U)
      (d • A - (axial r ⬝ᵥ (A *ᵥ axial r)) • (1:Mat 2)) := by
    refine ⟨0,(-s 0) • v,?_⟩
    intro z hz
    have hh := h z hz
    simp [v,d,axial,trace_fin_two,dotProduct,mulVec,Fin.sum_univ_two] at hh ⊢
    linear_combination
      ((z 0 * (A 0 0 - A 1 1) + z 1 * (A 1 0 + A 0 1)) * r 0 +
       (z 0 * (A 1 0 + A 0 1) + z 1 * (A 1 1 - A 0 0)) * r 1) * hh
  have hx := hv.smul d⁻¹
  rw [smul_sub,inv_smul_smul₀ hd,smul_smul,← div_eq_inv_mul] at hx
  exact hx

theorem collinear_short (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hf : U.Finite)
    (hi : ¬ Function.Injective (affineTable U)) : ∀ᶠ b in 𝓝[>] a, answerMatch U (G b) (H b) := by
  rcases U.eq_empty_or_nonempty with rfl | hu
  · exact Eventually.of_forall fun _ => answer_shift ⟨0,0,by simp⟩
  obtain ⟨L,hl,h⟩ := line_reduction hi hu
  filter_upwards [(scalar_tests hg hh hl).faces hf] with b hb
  exact (answer_shift (h _)).trans (hb.trans (answer_shift (h _)).symm)


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}

def Stencil (U : Set Shot) (A B : Mat 2) := ∀ L, Tests U L → (0 < L A ↔ 0 < L B)

theorem signs_scale {x y : ℝ} (h : 0 < x ↔ 0 < y)
    (h' : 0 < -x ↔ 0 < -y) : ∃ d > (0:ℝ), y = d * x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have hy : y < 0 := neg_pos.mp (h'.mp (neg_pos.mpr hx))
    exact ⟨y/x,div_pos_of_neg_of_neg hy hx,(div_mul_cancel₀ _ hx.ne).symm⟩
  · rw [hx] at h h' ⊢
    exact ⟨1,one_pos,by simp at h h'; linarith⟩
  exact ⟨y/x,div_pos (h.mp hx) hx,(div_mul_cancel₀ _ hx.ne').symm⟩

theorem scalar_comparison (hg : SignalCurve D a G) (hh : SignalCurve E a H) (L : Mat 2 →ₗ[ℝ] ℝ)
    (c : ℝ) (hf : L 1 = 0 → c = 0 → Tests U L) :
    ∀ᶠ b in 𝓝[>] a, Stencil U (G b) (H b) →
      (0 < L (G b)+c ↔ 0 < L (H b)+c) := by
  by_cases hl : L 1 = 0
  · by_cases hc : c = 0
    · exact Eventually.of_forall fun _ h => by simpa [hc] using h L (hf hl hc)
    exact (same_sign_limit (centered_test hg hl c) (centered_test hh hl c) hc).mono
      fun _ h _ => h
  filter_upwards [same_sign_limit (scaled_test hg L c) (scaled_test hh L c) hl,
    self_mem_nhdsWithin] with b hb hc
  exact fun _ => by simpa only [mul_pos_iff_of_pos_left (sub_pos.mpr (show a < b from hc))] using hb

theorem short_subset (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hw : W ⊆ U) (hc : W.encard ≤ 4) :
    ∀ᶠ b in 𝓝[>] a, Stencil U (G b) (H b) → answerMatch W (G b) (H b) := by
  have hf : W.Finite := finite_of_encard_le_coe (k := 4) (by exact_mod_cast hc)
  by_cases hi : Function.Injective (affineTable W)
  · obtain ⟨φ,hφ⟩ := nullspace hc hi
    let L := φ.comp (offsetTable W)
    let c := -φ (heights W)
    have hL : L 1 = 0 → c = 0 → Tests U L := fun hl h =>
      ⟨W,hw,hc,φ,hφ,neg_eq_zero.mp h,hl,rfl⟩
    have hN : (-L) 1 = 0 → -c = 0 → Tests U (-L) := by
      intro hl h
      rw [← neg_one_smul ℝ L]
      exact (hL (neg_eq_zero.mp hl) (neg_eq_zero.mp h)).smul
        (show (-1:ℝ) ≠ 0 by norm_num)
    have hcalc (A : Mat 2) : φ (biasTable W A) = L A + c := by
      rw [biasTable,map_sub,sub_eq_add_neg]; rfl
    filter_upwards [scalar_comparison hg hh L c hL,scalar_comparison hg hh (-L) (-c) hN]
      with b hp hn
    intro hs
    have hp' : 0 < φ (biasTable W (G b)) ↔ 0 < φ (biasTable W (H b)) := by
      rw [hcalc,hcalc]
      exact hp hs
    have hn' : 0 < -φ (biasTable W (G b)) ↔ 0 < -φ (biasTable W (H b)) := by
      rw [hcalc,hcalc]
      simpa only [LinearMap.neg_apply,neg_add] using hn hs
    exact (answerMatch_iff hf).mpr ⟨coeff_suffices hφ (signs_scale hp' hn'),
      coeff_suffices hφ (signs_scale hp'.symm hn'.symm)⟩
  exact (collinear_short hg hh hf hi).mono fun _ hb _ => hb

theorem finite_stencil (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hf : U.Finite) :
    ∀ᶠ b in 𝓝[>] a, BinaryBook D E U a b ↔ Stencil U (G b) (H b) := by
  have h : ∀ᶠ b in 𝓝[>] a, ∀ W ∈ 𝒫 U, W.encard ≤ 4 →
      Stencil U (G b) (H b) → answerMatch W (G b) (H b) := by
    refine hf.powerset.eventually_all.mpr fun W hw => ?_
    by_cases hc : W.encard ≤ 4
    · exact (short_subset hg hh hw hc).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hn => (hc hn).elim
  filter_upwards [hg.2.2,hh.2.2,h] with b hb hc hi
  exact ⟨fun h₀ _ hl => h₀.test hb hc hl,fun h₀ => book_from_match hb hc
    (answerMatch_helly hf (fun W hw hm => hi W hw hm h₀))⟩


theorem signal_mean_all (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hg : SignalCurve D a G) :
    ∀ᶠ b in 𝓝[>] a, ∀ L : Mat 2 →ₗ[ℝ] ℝ, L 1 = 0 → ∃ t ∈ Ioo a b, ∃ d > (0:ℝ), L (G b) = -d * L (D t) := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd hs a
  obtain ⟨J,V,C,W,h⟩ := vertex_pair he a
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩,hg.2.2]
    with b hb hf
  obtain ⟨h₁,h₂⟩ := h.source he hu ha hb.1
  have heq := hi.mono (Icc_subset_Ioo ht.1 hb.2)
  have hv : G b = sourceMatrix J C b := by
    apply symmetric_ext hf.1 h₁
    intro z
    have hh := hf.2.1 z
    rw [flight_replace heq,h₂] at hh
    linarith
  intro L hL
  obtain ⟨t,hs',d,hp,hd'⟩ := vertex_mean h he ha hb.1 hL
  exact ⟨t,hs',d,hp,by rw [hv,heq (Ioo_subset_Icc_self hs'),hd']⟩

end Gravity.Plane.Grid
end

/-!
A finite plan carries signed directions in the dual of the two-dimensional
space of trace-free symmetric matrices. Tests and their scalar multiples
are determined by the emitted shots, independently of any metric.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

def plusWave : Mat 2 := !![1,0;0,-1]
def crossWave : Mat 2 := !![0,1;1,0]
def axisOf (L : Mat 2 →ₗ[ℝ] ℝ) : ℝ × ℝ := (L plusWave,L crossWave)

def readAxis (p : ℝ × ℝ) (M : Mat 2) : ℝ := p.1 * ((M 0 0 - M 1 1)/2) + p.2 * M 0 1

def marked (V : Plan) : Set (ℝ × ℝ × ℝ) :=
  {u | ∃ L, Tests (V u.1) L ∧ u.2 = axisOf L}

def Rich (V : Plan) : Prop := Dense (marked V)

def AxisCompatible (D E : Tide) (a : ℝ) (p : ℝ × ℝ) : Prop :=
  (readAxis p (D a) < 0 → ¬ ∀ᶠ t in 𝓝[>] a, 0 ≤ readAxis p (E t)) ∧
  (readAxis p (E a) < 0 → ¬ ∀ᶠ t in 𝓝[>] a, 0 ≤ readAxis p (D t))

def feasibleAxes (D E : Tide) := {u : ℝ × ℝ × ℝ | AxisCompatible D E u.1 u.2}

theorem axis_apply (hl : L 1 = 0) (hs : M.IsSymm) :
    readAxis (axisOf L) M = L M := by
  have hh : M 1 0 = M 0 1 := hs.apply 0 1
  have he : M = ((M 0 0+M 1 1)/2) • (1:Mat 2) +
      ((M 0 0-M 1 1)/2) • plusWave + M 0 1 • crossWave := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [plusWave,crossWave,hh] <;> ring
  conv_rhs => rw [he,map_add,map_add,map_smul,map_smul,map_smul,hl]
  simp only [axisOf,readAxis,smul_eq_mul]
  ring

theorem axis_project (ℓ : Mat 2 →ₗ[ℝ] ℝ) (hs : M.IsSymm) :
    readAxis (axisOf (ℓ.comp freePart)) M = ℓ (freePart M) :=
  axis_apply (by simp) hs

theorem axis_cont (hd : Continuous D) :
    Continuous (fun u : ℝ × ℝ × ℝ => readAxis u.2 (D u.1)) := by
  have hh (i j : Fin 2) : Continuous (fun u : ℝ × ℝ × ℝ => D u.1 i j) :=
    (hd.comp continuous_fst).matrix_elem i j
  unfold readAxis
  exact ((continuous_fst.comp continuous_snd).mul
    (((hh 0 0).sub (hh 1 1)).div_const _)).add ((continuous_snd.comp continuous_snd).mul (hh 0 1))

theorem agrees_of_sign (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hl : L 1 = 0)
    (h : ∃ᶠ b in 𝓝[>] a, 0 < L (G b) ↔ 0 < L (H b)) :
    AxisCompatible D E a (axisOf L) := by
  unfold AxisCompatible
  simp only [axis_apply hl (hs _),axis_apply hl (ht _)]
  constructor
  · intro hd' he'
    have h₁ := sign_negative hd hs hg hl (mem_nhdsWithin_of_mem_nhds
      ((L.continuous_of_finiteDimensional.comp hd).continuousAt.eventually (gt_mem_nhds hd')))
    have h₂ := sign_nonneg he ht hh hl he'
    obtain ⟨b,hb,hp,hn⟩ := (h.and_eventually (h₁.and h₂)).exists
    exact hn (hb.mp hp)
  intro he' hd'
  have h₁ := sign_negative he ht hh hl (mem_nhdsWithin_of_mem_nhds
    ((L.continuous_of_finiteDimensional.comp he).continuousAt.eventually (gt_mem_nhds he')))
  have h₂ := sign_nonneg hd hs hg hl hd'
  obtain ⟨b,hb,hp,hn⟩ := (h.and_eventually (h₁.and h₂)).exists
  exact hn (hb.mpr hp)

theorem marked_subset (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hv : trial V D E) :
    marked V ⊆ feasibleAxes D E := by
  rintro ⟨a,p⟩ ⟨L,hL,hp⟩
  change p = axisOf L at hp
  subst p
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  refine agrees_of_sign hd hs he ht hG hH hL.one ?_
  exact ((hv a).and_eventually (hG.2.2.and hH.2.2)).mono
    fun _ h => h.1.test h.2.1 h.2.2 hL

theorem feasibleAxes.symm (h : Dense (feasibleAxes D E)) : Dense (feasibleAxes E D) :=
  Dense.mono (show feasibleAxes D E ⊆ feasibleAxes E D from fun _ hh => ⟨hh.2,hh.1⟩) h

theorem feasible_split (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hv : Dense (feasibleAxes D E))
    (ℓ : Mat 2 →ₗ[ℝ] ℝ) (h : ℓ (freePart (D a)) < 0) (k : 0 < ℓ (freePart (E a))) : False := by
  let p := axisOf (ℓ.comp freePart)
  have h₁ : ∀ᶠ u in 𝓝 (a,p), readAxis u.2 (D u.1) < 0 :=
    (axis_cont hd).continuousAt.eventually (gt_mem_nhds ((axis_project ℓ (hs _)).trans_lt h))
  have h₂ : ∀ᶠ u in 𝓝 (a,p), 0 < readAxis u.2 (E u.1) :=
    (axis_cont he).continuousAt.eventually (lt_mem_nhds (k.trans_eq (axis_project ℓ (ht _)).symm))
  obtain ⟨⟨b,q⟩,⟨hd',he'⟩,hb⟩ :=
    mem_closure_iff_nhds.mp (hv (a,p)) _ (h₁.and h₂)
  apply hb.1 hd'
  have hc : Continuous (fun t => readAxis q (E t)) :=
    (axis_cont he).comp (continuous_id.prodMk continuous_const)
  exact mem_nhdsWithin_of_mem_nhds ((hc.continuousAt.eventually (lt_mem_nhds he')).mono fun _ ht' => ht'.le)

theorem feasible_local (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hv : Dense (feasibleAxes D E))
    (ha : freePart (D a) ≠ 0)
    (u : ∀ᶠ t in 𝓝 a, ¬ SameRay (freePart (D t)) (freePart (E t))) : False := by
  have hc := freePart.continuous_of_finiteDimensional.comp hd
  have hz : ∀ᶠ t in 𝓝 a, freePart (E t) = 0 := by
    filter_upwards [u,hc.continuousAt.eventually_ne ha] with t hu hn
    by_contra ht'
    obtain ⟨ℓ,hl,hr⟩ := separate_rays hn ht' hu
    exact feasible_split hd hs he ht hv ℓ hl hr
  obtain ⟨ℓ,hl⟩ := Module.Projective.exists_dual_eq_one ℝ ha
  let p := axisOf ((-ℓ).comp freePart)
  have h : readAxis p (D a) < 0 := by rw [axis_project _ (hs _),LinearMap.neg_apply,hl]; norm_num
  have h₁ : ∀ᶠ v in 𝓝 (a,p), readAxis v.2 (D v.1) < 0 :=
    (axis_cont hd).continuousAt.eventually (gt_mem_nhds h)
  have h₂ : ∀ᶠ v in 𝓝 (a,p), (∀ᶠ t in 𝓝 v.1, freePart (E t) = 0) :=
    (show Tendsto (@Prod.fst ℝ (ℝ × ℝ)) (𝓝 (a,p)) (𝓝 a) from
      continuous_fst.continuousAt).eventually hz.eventually_nhds
  obtain ⟨⟨b,q⟩,⟨hd',he'⟩,hb⟩ :=
    mem_closure_iff_nhds.mp (hv (a,p)) _ (h₁.and h₂)
  apply hb.1 hd'
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [he'] with t hh
  have heq := (free_split (E t)).symm
  rw [hh,zero_add] at heq
  change 0 ≤ readAxis q (E t)
  rw [heq]
  simp [readAxis]

theorem feasible_oriented (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hv : Dense (feasibleAxes D E)) : Oriented D E := by
  apply dense_of_exists_between
  intro l r hl
  obtain ⟨a,hal,har⟩ := exists_between hl
  by_contra hn
  have hu : ∀ᶠ t in 𝓝 a, ¬ SameRay (freePart (D t)) (freePart (E t)) := by
    filter_upwards [Ioo_mem_nhds hal har] with t ht'
    exact fun h' => hn ⟨t,h',ht'⟩
  by_cases h₁ : freePart (D a) = 0
  · have h₂ : freePart (E a) ≠ 0 := by
      intro hx
      exact hu.self_of_nhds ⟨1,one_pos,by rw [hx,h₁,one_smul]⟩
    exact feasible_local he ht hd hs (feasibleAxes.symm hv) h₂ (hu.mono fun _ hn' hh => hn' hh.symm)
  exact feasible_local hd hs he ht hv h₁ hu

theorem Rich.oriented (h : Rich V) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hv : trial V D E) :
    Oriented D E := feasible_oriented hd hs he ht (Dense.mono (marked_subset hd hs he ht hv) h)

end Gravity.Plane.Grid
end

/-!
Sharpness. An open gap in launch phase and projective direction admits
a smooth compactly supported rotation of polarization which is invisible
to all tests of the selected finite tables, on every short window.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

theorem missing_axis (h : ¬ Rich V) :
    ∃ (s x y r : ℝ), x ≠ 0 ∧ 0 < r ∧
      ∀ a, dist a s < r → ∀ L, Tests (V a) L →
        r * |L plusWave| ≤ |x * L crossWave - y * L plusWave| := by
  rw [Rich,Metric.dense_iff] at h
  push Not at h
  obtain ⟨⟨s,x₀,y⟩,r,hr,hg⟩ := h
  obtain ⟨x,hx,hd⟩ : ∃ x : ℝ, x ≠ 0 ∧ dist x x₀ < r := by
    by_cases h₀ : x₀ = 0
    · exact ⟨r/2,by positivity,by rw [Real.dist_eq,h₀,sub_zero,abs_of_pos (by positivity)]; linarith⟩
    exact ⟨x₀,h₀,by simpa using hr⟩
  refine ⟨s,x,y,r,hx,hr,fun a ha L hL => ?_⟩
  by_cases hn : L plusWave = 0
  · rw [hn,abs_zero,mul_zero]
    exact abs_nonneg _
  by_contra! hh
  let d := x / L plusWave
  have he : d * L plusWave = x := div_mul_cancel₀ _ hn
  have hf : dist (d * L crossWave) y < r := by
    rw [Real.dist_eq,show d * L crossWave - y =
        (x * L crossWave - y * L plusWave)/L plusWave by unfold d; field_simp]
    rw [abs_div,div_lt_iff₀ (abs_pos.mpr hn)]
    exact hh
  apply Set.not_nonempty_empty (α := ℝ × ℝ × ℝ)
  rw [← hg]
  refine ⟨(a,axisOf (d • L)),?_,⟨_,hL.smul (div_ne_zero hx hn),rfl⟩⟩
  simp only [Metric.mem_ball,Prod.dist_eq,axisOf,LinearMap.smul_apply,smul_eq_mul,max_lt_iff]
  exact ⟨ha,he.symm ▸ hd,hf⟩

theorem pulse_near (s : ℝ) (hr : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ 0 < f s ∧ f (s+ε) = 0 ∧
      (∀ a, |f a| < ε) ∧ ∀ a, ε ≤ dist a s → ∀ᶠ t in 𝓝 a, f t = 0 := by
  let g : ContDiffBump s := ⟨ε/4,ε/2,by positivity,by linarith⟩
  have hg : g s = 1 := g.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_self]; exact g.rIn_pos.le)
  refine ⟨fun t => ε/2 * g t,contDiff_const.mul g.contDiff,by simp [hg,hr],?_,?_,?_⟩
  · have hh : g (s+ε) = 0 := by
      apply g.zero_of_le_dist
      change ε/2 ≤ _
      rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hr]
      linarith
    simp [hh]
  · intro a
    have hu : 0 ≤ g a := g.nonneg
    rw [abs_of_nonneg (mul_nonneg (by positivity) hu)]
    have hi := mul_le_of_le_one_right (show 0 ≤ ε/2 by positivity) (show g a ≤ 1 from g.le_one)
    linarith
  intro a ha
  have hv : ε/2 < dist a s := by linarith
  filter_upwards [(continuous_id.dist (continuous_const (y := s))).continuousAt.eventually
    (lt_mem_nhds hv)] with t ht
  change ε/2 < dist t s at ht
  rw [g.zero_of_le_dist ht.le,mul_zero]

theorem signed_shift {x y r q : ℝ} (h : r * |y| ≤ |x|) (h' : |q| < r) :
    x < 0 ↔ x + q * y < 0 := by
  by_cases hy : y = 0
  · simp [hy]
  have hi : |q*y| < |x| := (abs_mul q y).trans_lt ((mul_lt_mul_of_pos_right h'
    (abs_pos.mpr hy)).trans_le h)
  rcases le_or_gt 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_lt] at hi
    exact iff_of_false (not_lt.mpr hx) (by linarith)
  rw [abs_of_neg hx,abs_lt] at hi
  exact iff_of_true hx (by linarith)

theorem constant_comparison (hf : U.Finite) (hs : M.IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (h : ∀ L, Tests U L → ∀ t, L M < 0 ↔ L (E t) < 0) :
    ∀ᶠ b in 𝓝[>] a, BinaryBook (fun _ => M) E U a b := by
  obtain ⟨G,hG⟩ := signal_curve (D := fun _ => M) continuous_const (fun _ => hs) a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  filter_upwards [finite_stencil hG hH hf,signal_mean_all continuous_const (fun _ => hs) hG,
    signal_mean_all he ht hH] with b hb hg hh
  apply hb.mpr
  intro L hL
  obtain ⟨t,_,p,hp,hp'⟩ := hg L hL.one
  obtain ⟨u,_,q,hq,hq'⟩ := hh L hL.one
  rw [hp',hq',neg_mul,neg_mul,neg_pos,neg_pos]
  simpa only [← not_le,mul_nonneg_iff_of_pos_left hp,mul_nonneg_iff_of_pos_left hq] using
    (show L M < 0 ↔ L (E u) < 0 from h L hL u)


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

theorem twist {s x y r : ℝ} (hx : x ≠ 0) (hr : 0 < r)
    (hu : ∀ a, dist a s < r → (V a).encard ≤ 3 ∨
      ((V a).Finite ∧ ∀ L, Tests (V a) L →
        r * |L plusWave| ≤ |x * L crossWave - y * L plusWave|)) :
    ∃ (M : Mat 2) (E : Tide) (s r : ℝ), 0 < r ∧ M ≠ 0 ∧ VacuumProfile (fun _ => M) ∧
      VacuumProfile E ∧ (∀ t, E t ≠ 0) ∧ (∀ t, r ≤ dist t s → E t = M) ∧
      ¬ Oriented (fun _ => M) E ∧ ¬ Invariant.MapsOnto (fun _ => M) E ∧
      ∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook (fun _ => M) E (V a) a b := by
  obtain ⟨f,hf',hp,hz,hlow,hhigh⟩ := pulse_near s hr
  let M := x • crossWave - y • plusWave
  let E : Tide := fun t => M + f t • plusWave
  have hc : M 0 1 = x := by simp [M,crossWave,plusWave]
  have hm : M 0 0 = -y := by simp [M,crossWave,plusWave]
  have hc' (t : ℝ) : E t 0 1 = x := by simp [E,hc,plusWave]
  have hm' (t : ℝ) : E t 0 0 = -y+f t := by simp [E,hm,plusWave]
  have hn : M ≠ 0 := by
    intro he
    exact hx (by rw [← hc,he]; rfl)
  have he' (t : ℝ) : E t ≠ 0 := by
    intro he
    exact hx (by rw [← hc' t,he]; rfl)
  have h₁ : plusWave.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h₂ : crossWave.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs : M.IsSymm := (h₂.smul x).sub (h₁.smul y)
  have ht (t : ℝ) : (E t).IsSymm := hs.add (h₁.smul _)
  have hu₀ : M.trace = 0 := by simp [M,trace_fin_two,plusWave,crossWave]
  have hv₀ (t : ℝ) : (E t).trace = 0 := by simp [E,trace_add,hu₀,plusWave,trace_fin_two]
  have hd : VacuumProfile (fun _ => M) :=
    (vacuum_profile_iff _).mpr ⟨contDiff_const,fun _ => hs,fun _ => hu₀⟩
  have he : VacuumProfile E := (vacuum_profile_iff _).mpr
    ⟨contDiff_const.add (hf'.smul contDiff_const),ht,hv₀⟩
  refine ⟨M,E,s,r,hr,hn,hd,he,he',?_,?_,?_,?_⟩
  · intro t h'
    simp [E,(hhigh t h').self_of_nhds]
  · intro h'
    obtain ⟨t,hp',d,_,heq⟩ :=
      mem_closure_iff_nhds.mp (h' s) _ (hf'.continuous.continuousAt.eventually (lt_mem_nhds hp))
    simp only [freePart_apply,halfTrace_apply,hv₀,hu₀,zero_div,zero_smul,sub_zero] at heq
    have hh := congrArg (fun A : Mat 2 => A 0 1) heq
    simp only [hc',Matrix.smul_apply,smul_eq_mul,hc] at hh
    have hd' : d = 1 := mul_right_cancel₀ hx (by rw [one_mul]; exact hh.symm)
    have h₀ := congrArg (fun A : Mat 2 => A 0 0) heq
    simp only [hm',hd',one_smul,hm] at h₀
    change 0 < f t at hp'
    linarith
  · intro hi
    obtain ⟨U,L,hL⟩ := hi.linear hd.1 hd.2.1 he.1 he.2.1
    have hh : E s = E (s+r) := (hL s).trans (hL _).symm
    have hm₀ := congrArg (fun A : Mat 2 => A 0 0) hh
    simp only [hm',hz] at hm₀
    linarith
  intro a
  rcases lt_or_ge (dist a s) r with ha | ha
  · rcases hu a ha with hv|⟨hf,hu'⟩
    · exact three_stations hd.1.continuous hd.2.1 he.1.continuous he.2.1 a
        (finite_of_encard_le_coe (k := 3) (by exact_mod_cast hv))
        ((Set.encard_image_le _ _).trans hv)
    apply constant_comparison hf hs he.1.continuous ht
    intro L hL t
    unfold E
    rw [map_add,map_smul,smul_eq_mul]
    apply signed_shift _ (hlow t)
    simpa [M] using hu' L hL
  obtain ⟨l,u,ha',hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hhigh a ha)
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u,ha'.2,Subset.rfl⟩] with b hb
  refine ⟨Equiv.refl _,fun p z v _ => ?_⟩
  apply reach_eq_on (p := co a v z) (q := co b p.2 p.1)
  change EqOn _ _ (Icc a b)
  intro t ht'
  simp [E,show f t = 0 from hh (Icc_subset_Ioo ha'.1 hb.2 ht')]

theorem invisible_twist (h : ¬ Rich V) (hf : ∀ a, (V a).Finite) :
    ∃ (M : Mat 2) (E : Tide) (s r : ℝ), 0 < r ∧ M ≠ 0 ∧ VacuumProfile (fun _ => M) ∧
      VacuumProfile E ∧ (∀ t, E t ≠ 0) ∧ (∀ t, r ≤ dist t s → E t = M) ∧
      ¬ Oriented (fun _ => M) E ∧ ¬ Invariant.MapsOnto (fun _ => M) E ∧
      ∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook (fun _ => M) E (V a) a b := by
  obtain ⟨s,x,y,r,hx,hr,hu⟩ := missing_axis h
  exact twist (s := s) (y := y) hx hr fun a ha => Or.inr ⟨hf a,hu a ha⟩

def ReadsDirection (V : Plan) : Prop :=
  ∀ D E : Tide, Continuous D → (∀ t, (D t).IsSymm) →
    Continuous E → (∀ t, (E t).IsSymm) → trial V D E → Oriented D E

def ReadsRotation (V : Plan) : Prop :=
  ∀ (M : Mat 2) (E : Tide), M ≠ 0 → VacuumProfile (fun _ => M) →
    VacuumProfile E → (∀ t, E t ≠ 0) →
    (∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook (fun _ => M) E (V a) a b) → Oriented (fun _ => M) E

theorem finite_design (hf : ∀ a, (V a).Finite) :
    (ReadsDirection V ↔ Rich V) ∧ (ReadsRotation V ↔ Rich V) := by
  have hs : ReadsDirection V → ReadsRotation V := by
    intro h M E _ hd he _ hv
    exact h _ _ hd.1.continuous hd.2.1 he.1.continuous he.2.1 (fun t => (hv t).frequently)
  have hn : ReadsRotation V → Rich V := by
    intro h
    by_contra hv
    obtain ⟨M,E,_,_,_,hm,hd,he,h₀,_,h₁,_,h₂⟩ := invisible_twist hv hf
    exact h₁ (h M E hm hd he h₀ h₂)
  have h := fun h : Rich V => (show ReadsDirection V from fun _ _ => h.oriented)
  exact ⟨⟨hn ∘ hs,h⟩,⟨hn,hs ∘ h⟩⟩

theorem Rich.analytic_iff (h : Rich V) (hf : ∀ a, (V a).Finite)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (ha : ∀ a, (V a).Nonempty → AnalyticAt ℝ (fun t => freePart (D t)) a) :
    (trial V D E ↔ Oriented D E) ∧
    ((∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook D E (V a) a b) ↔ Oriented D E) := by
  have hh : Oriented D E → ∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook D E (V a) a b := by
    intro hh a
    rcases (V a).eq_empty_or_nonempty with hv|hv
    · rw [hv]
      exact Eventually.of_forall fun _ => ⟨Equiv.refl _,fun _ _ _ hi => hi.elim⟩
    exact hh.one_sided hd hs he ht (oneSide_analytic (ha a hv)) _ (hf a)
  exact ⟨⟨h.oriented hd hs he ht,fun ho a => (hh ho a).frequently⟩,
    ⟨fun hv => h.oriented hd hs he ht (fun a => (hv a).frequently),hh⟩⟩


end Gravity.Plane.Grid
end

/-!
One prescribed square at each active phase. The schedule can be fixed
before the two models are selected. Its phases form a countable subset
of any given dense set of available phases.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

def detector (p : ℝ × ℝ) : Mat 2 →ₗ[ℝ] ℝ where
  toFun := readAxis p
  map_add' x y := by simp only [readAxis,Matrix.add_apply]; ring
  map_smul' t x := by simp only [readAxis,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

@[simp] theorem detector_one (p : ℝ × ℝ) : detector p 1 = 0 := by
  change readAxis p 1 = 0
  simp [readAxis]

@[simp] theorem detector_axis (p : ℝ × ℝ) : axisOf (detector p) = p := by
  change (readAxis p plusWave,readAxis p crossWave) = p
  ext <;> norm_num [readAxis,plusWave,crossWave]

def launchPoint (p : ℝ × ℝ) := Classical.choose (contrast_linear (detector_one p))

theorem launch_contrast (p : ℝ × ℝ) (hg : Signal D a b A) :
    contrast D a b (launchPoint p) ↔ 0 < detector p A := by
  rw [contrast_iff hg,← sub_pos]
  exact iff_of_eq (congrArg (fun x : ℝ => 0 < x)
    (Classical.choose_spec (contrast_linear (detector_one p)) A hg.1))

def atSquare (p : ℝ × ℝ) := four (launchPoint p)

def squares (T : Set ℝ) (P : ℝ → ℝ × ℝ) : Plan := by
  classical
  exact fun a => if a ∈ T then atSquare (P a) else ∅

def active (T : Set ℝ) (P : ℝ → ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {u | u.1 ∈ T ∧ u.2 = P u.1}

variable {P : ℝ → ℝ × ℝ}

theorem square_shots (p : ℝ × ℝ) : (atSquare p).encard ≤ 4 := by
  unfold atSquare four
  calc
    _ ≤ _ := encard_insert_le _ _
    _ ≤ _ := add_le_add_left (encard_insert_le _ _) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1
    _ = (4:ENat) := by rw [encard_singleton]; norm_num

theorem squares_finite (T : Set ℝ) (P : ℝ → ℝ × ℝ) (a : ℝ) : (squares T P a).Finite := by
  classical
  by_cases ha : a ∈ T <;> simp [squares,ha,atSquare,four]

theorem squares_countable (ht : T.Countable) (P : ℝ → ℝ × ℝ) :
    {u : ℝ × Shot | u.2 ∈ squares T P u.1}.Countable := by
  classical
  apply (ht.biUnion (fun a _ => ((squares_finite T P a).countable.image (Prod.mk a)))).mono
  rintro ⟨a,i⟩ hi
  have ha : a ∈ T := by
    by_contra ha
    simp [squares,ha] at hi
  exact Set.mem_biUnion ha ⟨i,hi,rfl⟩

open TopologicalSpace in
theorem active_dense_in (h : Dense T) {S : Set (ℝ × ℝ)} (hs : Dense S) :
    ∃ (R : Set ℝ) (P : ℝ → ℝ × ℝ), R ⊆ T ∧ R.Countable ∧ Dense (active R P) ∧
      ∀ a ∈ R, P a ∈ S := by
  classical
  have hb := isBasis_countableBasis (ℝ × ℝ × ℝ)
  obtain ⟨W,hW,_,_⟩ := hb.exists_subset_of_mem_open (mem_univ ((0,0,0) : ℝ × ℝ × ℝ)) isOpen_univ
  let : Nonempty (↥(countableBasis (ℝ × ℝ × ℝ))) := ⟨⟨W,hW⟩⟩
  obtain ⟨q,hq⟩ := exists_surjective_nat (↥(countableBasis (ℝ × ℝ × ℝ)))
  have pick (n : ℕ) (u : ∀ m : ℕ, m < n → ℝ × ℝ × ℝ) :
      ∃ x ∈ (q n).val, x.1 ∈ T ∧ x.2 ∈ S ∧ ∀ m (h : m < n), x.1 ≠ (u m h).1 := by
    let f := fun i : Fin n => (u i.val i.isLt).1
    have hu := (h.sdiff_finite (finite_range f)).prod hs
    obtain ⟨x,hx,⟨hy,hz⟩,hS⟩ := hu.inter_open_nonempty _
      (isOpen_of_mem_countableBasis (q n).property)
      (nonempty_of_mem_countableBasis (q n).property)
    exact ⟨x,hx,hy,hS,fun m h he => hz ⟨⟨m,h⟩,he.symm⟩⟩
  choose sel hsel using pick
  let seq := fun n => Nat.strongRecOn (motive := fun _ => ℝ × ℝ × ℝ) n sel
  have he (n : ℕ) : seq n = sel n (fun m _ => seq m) := Nat.strongRecOn_eq sel n
  have hi (n : ℕ) : seq n ∈ (q n).val ∧ (seq n).1 ∈ T ∧ (seq n).2 ∈ S ∧
      ∀ m < n, (seq n).1 ≠ (seq m).1 := by
    rw [he n]
    exact hsel n (fun m _ => seq m)
  let f := fun n => (seq n).1
  have hj : Function.Injective f := by
    intro m n e
    rcases lt_trichotomy m n with hl|hl|hl
    · exact ((hi n).2.2.2 m hl e.symm).elim
    · exact hl
    exact ((hi m).2.2.2 n hl e).elim
  let P := fun t => (seq (Function.invFun f t)).2
  refine ⟨Set.range f,P,Set.range_subset_iff.mpr (fun n => (hi n).2.1),countable_range _,?_,?_⟩
  case refine_2 =>
    rintro _ ⟨n,rfl⟩
    change (seq (Function.invFun f (f n))).2 ∈ S
    rw [Function.leftInverse_invFun hj n]
    exact (hi n).2.2.1
  rw [hb.dense_iff]
  intro Z hZ _
  obtain ⟨n,hn⟩ := hq ⟨Z,hZ⟩
  have hx := (hi n).1
  rw [hn] at hx
  refine ⟨seq n,hx,⟨n,rfl⟩,?_⟩
  change (seq n).2 = (seq (Function.invFun f (f n))).2
  rw [Function.leftInverse_invFun hj n]

theorem active_dense (h : Dense T) :
    ∃ (R : Set ℝ) (P : ℝ → ℝ × ℝ), R ⊆ T ∧ R.Countable ∧ Dense (active R P) := by
  obtain ⟨R,P,hs,hc,hd,_⟩ := active_dense_in h (dense_univ (X := ℝ × ℝ))
  exact ⟨R,P,hs,hc,hd⟩

theorem compatible_contrast (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hv : ∃ᶠ b in 𝓝[>] a,
      contrast D a b (launchPoint p) ↔ contrast E a b (launchPoint p)) :
    AxisCompatible D E a p := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  rw [← detector_axis p]
  refine agrees_of_sign hd hs he ht hG hH (detector_one p) ?_
  refine (hv.and_eventually (hG.2.2.and hH.2.2)).mono ?_
  intro b hb
  rw [← launch_contrast p hb.2.1,← launch_contrast p hb.2.2]
  exact hb.1

theorem square_reads (h : Dense (active T P)) : ReadsDirection (squares T P) := by
  intro D E hd hs he ht hv
  apply feasible_oriented hd hs he ht
  apply Dense.mono _ h
  rintro ⟨a,p⟩ ⟨ha,hp⟩
  change p = P a at hp
  subst p
  apply compatible_contrast hd hs he ht
  have h₀ := hv a
  simp only [squares,show a ∈ T from ha,ite_true,atSquare] at h₀
  exact h₀.mono fun _ hh => ⟨hh.contrast,hh.symm.contrast⟩


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

theorem missing_phase {n : ℝ → ENat} (hc : counts V n)
    (h : ¬ Dense {a | 4 ≤ n a}) :
    ∃ (M : Mat 2) (E : Tide) (s r : ℝ), 0 < r ∧ M ≠ 0 ∧ VacuumProfile (fun _ => M) ∧
      VacuumProfile E ∧ (∀ t, E t ≠ 0) ∧ (∀ t, r ≤ dist t s → E t = M) ∧
      ¬ Oriented (fun _ => M) E ∧ ¬ Invariant.MapsOnto (fun _ => M) E ∧
      ∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook (fun _ => M) E (V a) a b := by
  rw [Metric.dense_iff] at h
  push Not at h
  obtain ⟨s,r,hr,h⟩ := h
  refine twist (V := V) (x := 1) (y := 0) (s := s) one_ne_zero hr ?_
  intro a ha
  have hn : n a < 4 := lt_of_not_ge (fun hv =>
    Set.notMem_empty a (h ▸ (show a ∈ Metric.ball s r ∩ {t | 4 ≤ n t} from ⟨ha,hv⟩)))
  left
  exact (hc a).trans ((ENat.lt_add_one_iff (n := 3) (by simp)).mp (by norm_num; exact hn))

theorem direction_budget (n : ℝ → ENat) :
    ((∃ V : Plan, counts V n ∧ ReadsRotation V) ↔ Dense {a | 4 ≤ n a}) ∧
    ((∃ V : Plan, counts V n ∧ ReadsDirection V ∧ (∀ a, (V a).encard ≤ 4) ∧
      {u : ℝ × Shot | u.2 ∈ V u.1}.Countable) ↔ Dense {a | 4 ≤ n a}) := by
  have hn : (∃ V : Plan, counts V n ∧ ReadsRotation V) → Dense {a | 4 ≤ n a} := by
    rintro ⟨V,hc,hv⟩
    by_contra h
    obtain ⟨M,E,_,_,_,hm,hd,he,h₀,_,h₁,_,h₂⟩ := missing_phase hc h
    exact h₁ (hv M E hm hd he h₀ h₂)
  have hy : Dense {a | 4 ≤ n a} →
      ∃ V : Plan, counts V n ∧ ReadsDirection V ∧ (∀ a, (V a).encard ≤ 4) ∧
        {u : ℝ × Shot | u.2 ∈ V u.1}.Countable := by
    intro h
    obtain ⟨T,P,ht,hu,hv⟩ := active_dense h
    refine ⟨squares T P,?_,square_reads hv,?_,squares_countable hu P⟩
    · intro a
      by_cases ha : a ∈ T
      · simpa only [squares,ha,ite_true] using (square_shots (P a)).trans (ht ha)
      simp [squares,ha]
    intro a
    by_cases ha : a ∈ T
    · simpa only [squares,ha,ite_true] using square_shots (P a)
    simp [squares,ha]
  have hw (V : Plan) (hv : ReadsDirection V) : ReadsRotation V := by
    intro M E _ hd he _ h
    exact hv _ _ hd.1.continuous hd.2.1 he.1.continuous he.2.1 (fun t => (h t).frequently)
  constructor
  · refine ⟨hn,fun h => ?_⟩
    obtain ⟨V,hc,hv,_⟩ := hy h
    exact ⟨V,hc,hw V hv⟩
  exact ⟨fun ⟨V,hc,hv,_⟩ => hn ⟨V,hc,hw V hv⟩,hy⟩


end Gravity.Plane.Grid
end

/-!
For merely continuous profiles isolated unstable samples cannot be
read as pointwise polarization tests. We therefore ask whether the
directions with short-window matches remain dense among all time and
angle pairs. No analyticity is needed in this version.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

def Stable (D E : Tide) (a : ℝ) (p : ℝ × ℝ) : Prop :=
  (readAxis p (D a) < 0 ∧ readAxis p (E a) < 0) ∨
  (0 < readAxis p (D a) ∧ 0 < readAxis p (E a)) ∨
  (∀ᶠ t in 𝓝 a, readAxis p (D t) = 0 ∧ readAxis p (E t) = 0)

def stableAxes (D E : Tide) : Set (ℝ × ℝ × ℝ) := {u | Stable D E u.1 u.2}

theorem axis_scale (p : ℝ × ℝ)
    (h : SameRay (freePart M) (freePart N)) :
    ∃ c > (0:ℝ), readAxis p N = c * readAxis p M := by
  obtain ⟨c,hc,he⟩ := h
  have hh := congrArg (detector p) he
  simp only [freePart_apply,map_sub,map_smul,detector_one,mul_zero,sub_zero,smul_eq_mul] at hh
  exact ⟨c,hc,hh⟩

theorem stable_dense (hd : Continuous D) (he : Continuous E) (h : Oriented D E)
    {R : Set (ℝ × ℝ × ℝ)} (hr : Dense R) : Dense (R ∩ stableAxes D E) := by
  have hi := Dense.prod h (dense_univ (X := ℝ × ℝ))
  rw [dense_iff_inter_open]
  intro O ho hne
  by_cases hu : ∀ u ∈ O, readAxis u.2 (D u.1) = 0 ∧ readAxis u.2 (E u.1) = 0
  · obtain ⟨⟨a,p⟩,ha,hp⟩ := hr.inter_open_nonempty _ ho hne
    refine ⟨(a,p),ha,hp,Or.inr (Or.inr ?_)⟩
    have hc : Continuous (fun t : ℝ => (t,p)) := continuous_id.prodMk continuous_const
    filter_upwards [hc.continuousAt.eventually (ho.mem_nhds ha)] with t ht'
    exact hu _ ht'
  let X := {u : ℝ × ℝ × ℝ | readAxis u.2 (D u.1) = 0 ∧ readAxis u.2 (E u.1) = 0}
  have hX : IsClosed X := (isClosed_eq (axis_cont hd) continuous_const).inter
    (isClosed_eq (axis_cont he) continuous_const)
  push Not at hu
  obtain ⟨u,hu,h'⟩ := hu
  obtain ⟨⟨a,p⟩,⟨ha,hp⟩,h₀,_⟩ := hi.inter_open_nonempty _ (ho.inter hX.isOpen_compl)
    ⟨u,hu,fun h => h' h.1 h.2⟩
  obtain ⟨c,hc,hc'⟩ := axis_scale p h₀
  have hn : readAxis p (D a) ≠ 0 := fun h' => hp ⟨h',by rw [hc',h',mul_zero]⟩
  rcases hn.lt_or_gt with hh|hh
  · obtain ⟨u,⟨hu,hu',hv⟩,hw⟩ := hr.inter_open_nonempty _
      (ho.inter ((isOpen_lt (axis_cont hd) continuous_const).inter
        (isOpen_lt (axis_cont he) continuous_const)))
      ⟨(a,p),ha,hh,hc'.trans_lt (mul_neg_of_pos_of_neg hc hh)⟩
    exact ⟨u,hu,hw,Or.inl ⟨hu',hv⟩⟩
  obtain ⟨u,⟨hu,hu',hv⟩,hw⟩ := hr.inter_open_nonempty _
    (ho.inter ((isOpen_lt (continuous_const (y := (0:ℝ))) (axis_cont hd)).inter
      (isOpen_lt (continuous_const (y := (0:ℝ))) (axis_cont he))))
    ⟨(a,p),ha,hh,(mul_pos hc hh).trans_eq hc'.symm⟩
  exact ⟨u,hu,hw,Or.inr (Or.inl ⟨hu',hv⟩)⟩

theorem Stable.scale (h : Stable D E a (axisOf L)) (hl : L 1 = 0)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hg : SignalCurve D a G) (hh : SignalCurve E a H) :
    ∀ᶠ b in 𝓝[>] a, ∃ d > (0:ℝ), L (H b) = d * L (G b) := by
  unfold Stable at h
  simp only [axis_apply hl (hs _),axis_apply hl (ht _)] at h
  have hc : Continuous (fun t => L (D t)) := L.continuous_of_finiteDimensional.comp hd
  have hu : Continuous (fun t => L (E t)) := L.continuous_of_finiteDimensional.comp he
  rcases h with h|h|h
  · have h₁ := sign_negative hd hs hg hl (mem_nhdsWithin_of_mem_nhds
      (hc.continuousAt.eventually (gt_mem_nhds h.1)))
    have h₂ := sign_negative he ht hh hl (mem_nhdsWithin_of_mem_nhds
      (hu.continuousAt.eventually (gt_mem_nhds h.2)))
    filter_upwards [h₁,h₂] with b hp hq
    exact ⟨_,div_pos hq hp,(div_mul_cancel₀ _ hp.ne').symm⟩
  · have hn : (-L) 1 = 0 := by simp [hl]
    have h₁ := sign_negative hd hs hg hn (mem_nhdsWithin_of_mem_nhds
      ((hc.continuousAt.eventually (lt_mem_nhds h.1)).mono fun _ ht' => neg_lt_zero.mpr ht'))
    have h₂ := sign_negative he ht hh hn (mem_nhdsWithin_of_mem_nhds
      ((hu.continuousAt.eventually (lt_mem_nhds h.2)).mono fun _ ht' => neg_lt_zero.mpr ht'))
    filter_upwards [h₁,h₂] with b hp hq
    simp only [LinearMap.neg_apply,neg_pos] at hp hq
    exact ⟨_,div_pos_of_neg_of_neg hq hp,(div_mul_cancel₀ _ hp.ne).symm⟩
  obtain ⟨l,r,ha,h₀⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ha.2,Subset.rfl⟩,
    signal_mean hd hs hg hl,signal_mean he ht hh hl] with b hb hu hv
  obtain ⟨t,ht',_,_,he'⟩ := hu
  obtain ⟨s,hs',_,_,hf'⟩ := hv
  refine ⟨1,one_pos,?_⟩
  rw [he',hf',(h₀ (Ioo_subset_Ioo ha.1.le hb.2.le ht')).1,
    (h₀ (Ioo_subset_Ioo ha.1.le hb.2.le hs')).2]
  ring

theorem Stable.contrast (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (h : Stable D E a p) :
    ∀ᶠ b in 𝓝[>] a, Grid.contrast D a b (launchPoint p) ↔ Grid.contrast E a b (launchPoint p) := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  have hh : Stable D E a (axisOf (detector p)) := by simpa using h
  filter_upwards [hG.2.2,hH.2.2,hh.scale (detector_one p) hd hs he ht hG hH] with b hb hc hv
  obtain ⟨d,hp,hq⟩ := hv
  rw [launch_contrast p hb,launch_contrast p hc,hq,mul_pos_iff_of_pos_left hp]

theorem bit_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    {R : Set (ℝ × ℝ × ℝ)} (hr : Dense R) :
    (Dense {u ∈ R | ∀ᶠ b in 𝓝[>] u.1, contrast D u.1 b (launchPoint u.2) ↔
      contrast E u.1 b (launchPoint u.2)} ↔ Oriented D E) ∧
    (Dense {u ∈ R | ∃ᶠ b in 𝓝[>] u.1, contrast D u.1 b (launchPoint u.2) ↔
      contrast E u.1 b (launchPoint u.2)} ↔ Oriented D E) := by
  have h₁ : Oriented D E → Dense {u ∈ R | ∀ᶠ b in 𝓝[>] u.1,
      contrast D u.1 b (launchPoint u.2) ↔ contrast E u.1 b (launchPoint u.2)} := by
    intro h
    apply Dense.mono _ (stable_dense hd he h hr)
    exact fun _ hh => ⟨hh.1,Stable.contrast hd hs he ht hh.2⟩
  have h₂ : Dense {u ∈ R | ∃ᶠ b in 𝓝[>] u.1, contrast D u.1 b (launchPoint u.2) ↔
      contrast E u.1 b (launchPoint u.2)} → Oriented D E := by
    intro h
    apply feasible_oriented hd hs he ht
    apply Dense.mono _ h
    exact fun _ hh => compatible_contrast hd hs he ht hh.2
  refine ⟨⟨fun h => h₂ ?_,h₁⟩,⟨h₂,fun h => ?_⟩⟩
  · apply Dense.mono _ h
    exact fun _ hh => ⟨hh.1,hh.2.frequently⟩
  apply Dense.mono _ (h₁ h)
  exact fun _ hh => ⟨hh.1,hh.2.frequently⟩


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

def retained (V : Plan) (D E : Tide) : Set (ℝ × ℝ × ℝ) :=
  {u | ∃ W ⊆ V u.1, W.encard ≤ 4 ∧ ∃ L, Tests W L ∧ u.2 = axisOf L ∧
    ∀ᶠ b in 𝓝[>] u.1, BinaryBook D E W u.1 b}

def recurring (V : Plan) (D E : Tide) : Set (ℝ × ℝ × ℝ) :=
  {u | ∃ W ⊆ V u.1, W.encard ≤ 4 ∧ ∃ L, Tests W L ∧ u.2 = axisOf L ∧
    ∃ᶠ b in 𝓝[>] u.1, BinaryBook D E W u.1 b}

theorem stable_retained (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    marked V ∩ stableAxes D E ⊆ retained V D E := by
  rintro ⟨a,p⟩ ⟨⟨L,hL,hp⟩,h⟩
  change p = axisOf L at hp
  subst p
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  obtain ⟨W,hw,hc,φ,hφ,hr,hl,rfl⟩ := hL
  have hf : W.Finite := finite_of_encard_le_coe (k := 4) (by exact_mod_cast hc)
  refine ⟨W,hw,hc,_,⟨W,Subset.rfl,hc,φ,hφ,hr,hl,rfl⟩,rfl,?_⟩
  change Stable D E a (axisOf (φ.comp (offsetTable W))) at h
  filter_upwards [hG.2.2,hH.2.2,h.scale hl hd hs he ht hG hH] with b hb hh hi
  obtain ⟨d,hp,hq⟩ := hi
  have hu : φ (biasTable W (H b)) = d * φ (biasTable W (G b)) := by
    simpa [biasTable,hr] using hq
  apply book_from_match hb hh
  apply (answerMatch_iff hf).mpr
  refine ⟨coeff_suffices hφ ⟨d,hp,hu⟩,coeff_suffices hφ ⟨d⁻¹,inv_pos.mpr hp,?_⟩⟩
  rw [hu,inv_mul_cancel_left₀ hp.ne']

theorem retained_recurring : retained V D E ⊆ recurring V D E := by
  rintro u ⟨W,hw,hc,L,hL,hp,h⟩
  exact ⟨W,hw,hc,L,hL,hp,h.frequently⟩

theorem recurring_feasible (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    recurring V D E ⊆ feasibleAxes D E := by
  rintro ⟨a,p⟩ ⟨W,_,_,L,hL,hp,h⟩
  change p = axisOf L at hp
  subst p
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  apply agrees_of_sign hd hs he ht hG hH hL.one
  exact (h.and_eventually (hG.2.2.and hH.2.2)).mono
    fun _ hb => hb.1.test hb.2.1 hb.2.2 hL

theorem recurring_marked : recurring V D E ⊆ marked V := by
  rintro u ⟨W,hw,_,L,⟨W',hw',h⟩,hp,_⟩
  exact ⟨L,⟨W',hw'.trans hw,h⟩,hp⟩

theorem direction_records (V : Plan) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    (Dense (retained V D E) ↔ Rich V ∧ Oriented D E) ∧
    (Dense (recurring V D E) ↔ Rich V ∧ Oriented D E) := by
  have h₁ : Rich V ∧ Oriented D E → Dense (retained V D E) := fun h =>
    Dense.mono (stable_retained hd hs he ht) (stable_dense hd he h.2 h.1)
  have h₂ : Dense (recurring V D E) → Rich V ∧ Oriented D E := fun h =>
    ⟨Dense.mono recurring_marked h,feasible_oriented hd hs he ht
      (Dense.mono (recurring_feasible hd hs he ht) h)⟩
  exact ⟨⟨fun h => h₂ (Dense.mono retained_recurring h),h₁⟩,
    ⟨h₂,fun h => Dense.mono retained_recurring (h₁ h)⟩⟩


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

def lit (D : Tide) := {a | freePart (D a) ≠ 0}

theorem lit_open (hd : Continuous D) : IsOpen (lit D) :=
  isOpen_ne_fun (freePart.continuous_of_finiteDimensional.comp hd) continuous_const

theorem Oriented.lit_subset (h : Oriented D E) (hd : Continuous D) :
    lit D ⊆ closure (lit E) := by
  intro t ht
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨a,⟨ha,hd'⟩,d,hp,hq⟩ :=
    mem_closure_iff_nhds.mp (h t) _ (inter_mem hu ((lit_open hd).mem_nhds ht))
  refine ⟨a,ha,?_⟩
  change freePart (E a) ≠ 0
  rw [hq]
  exact smul_ne_zero hp.ne' hd'

theorem orientation_support (hd : Continuous D) (he : Continuous E) :
    Oriented D E ↔ closure (lit D) = closure (lit E) ∧
      ∀ a ∈ lit D ∩ lit E, SameRay (freePart (D a)) (freePart (E a)) := by
  constructor
  · intro h
    refine ⟨Subset.antisymm (closure_minimal (h.lit_subset hd) isClosed_closure)
      (closure_minimal (h.symm.lit_subset he) isClosed_closure),?_⟩
    rintro a ⟨hu,hv⟩
    by_contra hn
    obtain ⟨ℓ,hl,hr⟩ := separate_rays hu hv hn
    have hc := (ℓ.comp freePart).continuous_of_finiteDimensional
    have hm : ∀ᶠ t in 𝓝 a, ℓ (freePart (D t)) < 0 ∧ 0 < ℓ (freePart (E t)) :=
      ((hc.comp hd).continuousAt.eventually (gt_mem_nhds hl)).and
      ((hc.comp he).continuousAt.eventually (lt_mem_nhds hr))
    obtain ⟨t,⟨ht,ht'⟩,d,hp,hq⟩ := mem_closure_iff_nhds.mp (h a) _ hm
    rw [hq,map_smul,smul_eq_mul] at ht'
    exact (not_lt.mpr ht'.le) (mul_neg_of_pos_of_neg hp ht)
  rintro ⟨hc,hm⟩
  rw [Oriented,dense_iff_inter_open]
  intro U hu hn
  by_cases hh : (U ∩ lit D).Nonempty
  · obtain ⟨a,ha,hd'⟩ := hh
    have hx : a ∈ closure (lit E) := by rw [← hc]; exact subset_closure hd'
    obtain ⟨t,⟨ht,ht'⟩,he'⟩ := mem_closure_iff_nhds.mp hx _
      ((hu.inter (lit_open hd)).mem_nhds ⟨ha,hd'⟩)
    exact ⟨t,ht,hm t ⟨ht',he'⟩⟩
  obtain ⟨a,ha⟩ := hn
  have hd' : freePart (D a) = 0 := Classical.byContradiction fun h => hh ⟨a,ha,h⟩
  have he' : freePart (E a) = 0 := by
    by_contra h'
    have hx : a ∈ closure (lit D) := by rw [hc]; exact subset_closure h'
    exact hh (mem_closure_iff_nhds.mp hx _ (hu.mem_nhds ha))
  exact ⟨a,ha,1,one_pos,by rw [hd',he',one_smul]⟩


end Gravity.Plane.Grid
end
