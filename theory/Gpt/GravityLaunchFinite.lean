import Gpt.GravityLaunchGridAlias
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.NumberTheory.Real.Irrational

/-!
For fixed finite lists of firing events the complete short-window
catalogue reduces to signs of trace-free linear observations. All the
reduction uses after affine receiver coordinates are introduced is
strict Fourier–Motzkin elimination.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def Simple (g : Mat 2 → ℝ) : Prop :=
  ∃ (L : Mat 2 →ₗ[ℝ] ℝ) (c : ℝ), ∀ A, g A = L A + c

def Settled (a : ℝ) (G H : Tide) (q : Mat 2 → Prop) : Prop :=
  ∀ᶠ b in 𝓝[>] a, q (G b) ↔ q (H b)

def SameSigns (a : ℝ) (G H : Tide) : Prop :=
  ∀ L : Mat 2 →ₗ[ℝ] ℝ, L 1 = 0 → Settled a G H (fun A => 0 < L A)

def SameTests (a : ℝ) (G H : Tide) : Prop :=
  ∀ g, Simple g → Settled a G H (fun A => 0 < g A)

theorem Simple.combine {g f : Mat 2 → ℝ} (hg : Simple g) (hf : Simple f)
    (r s : ℝ) : Simple (fun A => r*g A - s*f A) := by
  obtain ⟨L,c,hg⟩ := hg
  obtain ⟨K,d,hf⟩ := hf
  refine ⟨r • L - s • K,r*c-s*d,fun p => ?_⟩
  simp only [hg,hf,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem scaled_test (h : SignalCurve D a G) (L : Mat 2 →ₗ[ℝ] ℝ) (c : ℝ) :
    Tendsto (fun b => (b-a)*(L (G b)+c)) (𝓝[>] a) (𝓝 (L 1)) := by
  have ht := time_right a
  have hi := ((L.continuous_of_finiteDimensional.tendsto _).comp h.2.1)
  have he := (((ht.pow 2).mul hi).const_add (L 1)).add (ht.mul_const c)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hx := (sub_pos.mpr (show a < b from hb)).ne'
  change L 1 + (b-a)^2 * L (regularPart a G b) + (b-a)*c = (b-a)*(L (G b)+c)
  conv_rhs => rw [regular_decomposition G hb]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp

theorem centered_test (h : SignalCurve D a G) (hL : L 1 = 0) (c : ℝ) :
    Tendsto (fun b => L (G b)+c) (𝓝[>] a) (𝓝 c) := by
  have hi := ((L.continuous_of_finiteDimensional.tendsto _).comp h.2.1)
  have he := ((time_right a).mul hi).add_const c
  rw [zero_mul,zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  change (b-a)*L (regularPart a G b)+c = L (G b)+c
  conv_rhs => rw [regular_decomposition G hb]
  rw [map_add,map_smul,map_smul,hL,smul_zero,zero_add,smul_eq_mul]

theorem same_sign_limit {f g : ℝ → ℝ} (hf : Tendsto f (𝓝[>] a) (𝓝 d))
    (hg : Tendsto g (𝓝[>] a) (𝓝 d)) (hd : d ≠ 0) :
    ∀ᶠ b in 𝓝[>] a, 0 < f b ↔ 0 < g b := by
  rcases hd.lt_or_gt with h|h
  · filter_upwards [hf.eventually (gt_mem_nhds h),hg.eventually (gt_mem_nhds h)] with b hb hc
    exact iff_of_false (not_lt.mpr hb.le) (not_lt.mpr hc.le)
  filter_upwards [hf.eventually (lt_mem_nhds h),hg.eventually (lt_mem_nhds h)] with b hb hc
  exact iff_of_true hb hc

theorem SameSigns.tests (h : SameSigns a G H) (hg : SignalCurve D a G)
    (hh : SignalCurve E a H) : SameTests a G H := by
  rintro f ⟨L,c,hf⟩
  unfold Settled
  simp only [hf]
  by_cases hL : L 1 = 0
  · by_cases hc : c = 0
    · simpa only [hc,add_zero] using (show ∀ᶠ b in 𝓝[>] a, 0 < L (G b) ↔ 0 < L (H b) from h L hL)
    exact same_sign_limit (centered_test hg hL c) (centered_test hh hL c) hc
  filter_upwards [same_sign_limit (scaled_test hg L c) (scaled_test hh L c) hL,
    self_mem_nhdsWithin] with b hb hc
  simpa only [mul_pos_iff_of_pos_left (sub_pos.mpr (show a < b from hc))] using hb

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem scalar_step {I : Type} [Finite I] (x v : I → ℝ) :
    (∃ t : ℝ, ∀ i, x i * t < v i) ↔
      (∀ i, x i = 0 → 0 < v i) ∧
      (∀ i, x i < 0 → ∀ j, 0 < x j → x i * v j < x j * v i) := by
  classical
  have cmp (i j : I) (hi : x i < 0) (hj : 0 < x j) :
      v i / x i < v j / x j ↔ x i * v j < x j * v i := by
    rw [div_lt_iff_of_neg' hi,← mul_div_assoc,div_lt_iff₀' hj]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨fun i hi => by simpa [hi] using ht i,
      fun i hi j hj => (cmp i j hi hj).mp
        (((div_lt_iff_of_neg' hi).mpr (ht i)).trans ((lt_div_iff₀' hj).mpr (ht j)))⟩
  rintro ⟨h₀,h₁⟩
  let lo (i : {i // x i < 0}) := v i / x i
  let hi (i : {i // 0 < x i}) := v i / x i
  have hcmp : ∀ l ∈ (finite_range lo).toFinset, ∀ r ∈ (finite_range hi).toFinset, l < r := by
    simp only [Set.Finite.mem_toFinset,mem_range]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (cmp i j i.property j.property).mpr (h₁ i i.property j j.property)
  obtain ⟨t,ht,hv⟩ := Order.exists_between_finsets _ _ hcmp
  refine ⟨t,fun i => ?_⟩
  rcases lt_trichotomy (x i) 0 with h|h|h
  · exact (div_lt_iff_of_neg' h).mp (ht _ (by rw [Set.Finite.mem_toFinset]; exact ⟨⟨i,h⟩,rfl⟩))
  · simpa [h] using h₀ i h
  exact (lt_div_iff₀' h).mp (hv _ (by rw [Set.Finite.mem_toFinset]; exact ⟨⟨i,h⟩,rfl⟩))

theorem SameTests.elimination (h : SameTests a G H) (n : ℕ) {I : Type} [Finite I] (A : I → Fin n → ℝ)
    (g : I → Mat 2 → ℝ) (hg : ∀ i, Simple (g i)) :
    Settled a G H (fun p => ∃ y : Fin n → ℝ, ∀ i, A i ⬝ᵥ y < g i p) := by
  classical
  induction n generalizing I with
  | zero =>
    have hu (i : I) := h _ (hg i)
    unfold Settled at hu ⊢
    filter_upwards [eventually_all.mpr hu] with p hp
    simpa [dotProduct] using forall_congr' hp
  | succ n ih =>
    let x := fun i => vecHead (A i)
    let v := fun i => vecTail (A i)
    let J := {i // x i = 0} ⊕ ({i // x i < 0} × {j // 0 < x j})
    let B : J → Fin n → ℝ := Sum.elim (fun i => v i)
      (fun z => x z.2 • v z.1 - x z.1 • v z.2)
    let r : J → Mat 2 → ℝ := Sum.elim (fun i => g i)
      (fun z p => x z.2*g z.1 p - x z.1*g z.2 p)
    have hr : ∀ j, Simple (r j) := by
      rintro (i|⟨i,j⟩)
      · exact hg i
      exact (hg i).combine (hg j) _ _
    have he (p : Mat 2) : (∃ y, ∀ i, A i ⬝ᵥ y < g i p) ↔ ∃ z, ∀ j, B j ⬝ᵥ z < r j p := by
      have aux (y : Fin n → ℝ) :
          (∃ t, ∀ i, A i ⬝ᵥ vecCons t y < g i p) ↔ ∀ j, B j ⬝ᵥ y < r j p := by
        simp only [dotProduct_cons,← lt_sub_iff_add_lt]
        change (∃ t, ∀ i, x i*t < g i p - v i ⬝ᵥ y) ↔ _
        rw [scalar_step x (fun i => g i p - v i ⬝ᵥ y)]
        constructor
        · rintro ⟨h₀,h₁⟩ (i|⟨i,j⟩)
          · exact sub_pos.mp (h₀ i i.property)
          change (x j • v i - x i • v j) ⬝ᵥ y < x j*g i p - x i*g j p
          rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
          linarith only [h₁ i i.property j j.property]
        intro h
        refine ⟨fun i hi => sub_pos.mpr (h (.inl ⟨i,hi⟩)),?_⟩
        intro i hi j hj
        have hh := h (.inr (⟨i,hi⟩,⟨j,hj⟩))
        change (x j • v i - x i • v j) ⬝ᵥ y < x j*g i p - x i*g j p at hh
        rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hh
        linarith only [hh]
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨vecTail y,(aux _).mp ⟨vecHead y,by rwa [Matrix.cons_head_tail]⟩⟩
      rintro ⟨y,hy⟩
      obtain ⟨t,ht⟩ := (aux _).mpr hy
      exact ⟨_,ht⟩
    unfold Settled
    simp only [he]
    exact ih B r hr

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

abbrev Shot := StationPoint × ℝ
variable {U : Set Shot}

def answers (U : Set Shot) (A : Mat 2) (s : Level) : Set (↥U) :=
  {i | i.val.2 ≤ level A s i.val.1}

def strictAnswers (U : Set Shot) (A : Mat 2) (s : Level) (K : Set (↥U)) :=
  ∀ i : ↥U, (i ∈ K → i.val.2 < level A s i.val.1) ∧
    (i ∉ K → level A s i.val.1 < i.val.2)

theorem answers_strict (hf : U.Finite) (A : Mat 2) (s : Level) :
    ∃ y, strictAnswers U A y (answers U A s) := by
  let := hf.fintype
  have h (i : ↥U) : ∀ᶠ d in 𝓝[>] (0:ℝ),
      i ∉ answers U A s → level A s i.val.1 + d < i.val.2 := by
    by_cases hi : i ∈ answers U A s
    · exact Eventually.of_forall (fun _ hn => False.elim (hn hi))
    have hj : level A s i.val.1 < i.val.2 := lt_of_not_ge hi
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hj))] with d hd
    exact fun _ => lt_sub_iff_add_lt'.mp hd
  obtain ⟨d,hd,h₀⟩ := ((eventually_all.mpr h).and self_mem_nhdsWithin).exists
  refine ⟨s + fun _ => d,fun i => ?_⟩
  rw [level_translate]
  exact ⟨fun hi => lt_of_le_of_lt hi (lt_add_of_pos_right _ h₀),hd i⟩

theorem strict_open (hf : U.Finite) {K : Set (↥U)} (h : strictAnswers U A s K) :
    ∀ᶠ y in 𝓝 s, answers U A y = K := by
  let := hf.fintype
  have hi (i : ↥U) : ∀ᶠ y in 𝓝 s, i ∈ answers U A y ↔ i ∈ K := by
    have hc : Continuous (fun x => level A x i.val.1) :=
      (continuous_const.dotProduct continuous_id).add continuous_const
    by_cases hh : i ∈ K
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ((h i).1 hh))] with y hy
      exact iff_of_true hy.le hh
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ((h i).2 hh))] with y hy
    exact iff_of_false (not_le_of_gt hy) hh
  filter_upwards [eventually_all.mpr hi] with y hy
  exact Set.ext hy

def residueLinear (z : StationPoint) : Mat 2 →ₗ[ℝ] ℝ where
  toFun A := residue A z
  map_add' A B := by
    simp only [residue,Matrix.add_apply,add_mulVec,dotProduct_add]
    ring
  map_smul' t A := by
    simp only [residue,Matrix.smul_apply,smul_mulVec,dotProduct_smul,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem SameTests.pattern (h : SameTests a G H) (hf : U.Finite) (K : Set (↥U)) :
    Settled a G H (fun p => ∃ s, strictAnswers U p s K) := by
  classical
  let := hf.fintype
  let A (i : ↥U) := if i ∈ K then -bary i.val.1 else bary i.val.1
  let g (i : ↥U) (p : Mat 2) :=
    if i ∈ K then residue p i.val.1 - i.val.2 else i.val.2 - residue p i.val.1
  have hg (i : ↥U) : Simple (g i) := by
    by_cases hi : i ∈ K
    · refine ⟨residueLinear i.val.1,-i.val.2,fun p => ?_⟩
      simp only [g,hi,ite_true,sub_eq_add_neg]
      rfl
    refine ⟨-residueLinear i.val.1,i.val.2,fun p => ?_⟩
    simp only [g,hi,ite_false,LinearMap.neg_apply,sub_eq_add_neg,add_comm]
    rfl
  have he (p : Mat 2) : (∃ s, strictAnswers U p s K) ↔ ∃ y, ∀ i, A i ⬝ᵥ y < g i p := by
    apply exists_congr
    intro s
    apply forall_congr'
    intro i
    by_cases hi : i ∈ K
    · simp only [A,g,hi,ite_true,neg_dotProduct,level,not_true_eq_false,IsEmpty.forall_iff,
        and_true,true_implies]
      constructor <;> intro hh <;> linarith
    simp only [A,g,hi,ite_false,level,IsEmpty.forall_iff,true_and,not_false_eq_true,
      true_implies,lt_sub_iff_add_lt]
  unfold Settled
  simp only [he]
  exact h.elimination _ A g hg

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

variable {U : Set Shot}

def answerMatch (U : Set Shot) (A B : Mat 2) : Prop :=
  ∃ F : Level ≃ Level, ∀ s, answers U A s = answers U B (F s)

theorem answer_equiv (hf : U.Finite)
    (h : ∀ K, (∃ s, strictAnswers U A s K) ↔ (∃ s, strictAnswers U B s K)) :
    answerMatch U A B := by
  obtain ⟨F,hF,hf'⟩ := pack (f := answers U A) (g := answers U B) (fun s => by
    obtain ⟨y,hy⟩ := (h _).mp (answers_strict hf A s)
    exact ⟨_,strict_open hf hy⟩)
  obtain ⟨G,hG,hg'⟩ := pack (f := answers U B) (g := answers U A) (fun s => by
    obtain ⟨y,hy⟩ := (h _).mpr (answers_strict hf B s)
    exact ⟨_,strict_open hf hy⟩)
  obtain ⟨H,hH,hh⟩ := Function.Embedding.schroeder_bernstein_of_rel hF hG
    (fun s y => answers U A s = answers U B y) hf' (fun y => (hg' y).symm)
  exact ⟨Equiv.ofBijective H hH,hh⟩

theorem SameTests.faces (h : SameTests a G H) (hf : U.Finite) :
    ∀ᶠ b in 𝓝[>] a, answerMatch U (G b) (H b) := by
  classical
  let := hf.fintype
  have he := h.pattern hf
  unfold Settled at he
  filter_upwards [eventually_all.mpr he] with b hb
  exact answer_equiv hf hb

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

variable {U : Set Shot}

def BinaryBook (D E : Tide) (U : Set Shot) (a b : ℝ) : Prop :=
  ∃ V : Receiver 2 ≃ Receiver 2, ∀ (p : Receiver 2) (z : StationPoint) (r : ℝ), (z,r) ∈ U →
    (Reach (g D) (co a r z) (co b p.2 p.1) ↔
      Reach (g E) (co a r z) (co b (V p).2 (V p).1))

def EveryFinite (D E : Tide) (a : ℝ) : Prop :=
  ∀ U : Set Shot, U.Finite → ∀ᶠ b in 𝓝[>] a, BinaryBook D E U a b

theorem BinaryBook.symm (h : BinaryBook D E U a b) : BinaryBook E D U a b := by
  obtain ⟨V,hV⟩ := h
  refine ⟨V.symm,fun p z r hr => ?_⟩
  have hh := hV (V.symm p) z r hr
  rwa [V.apply_symm_apply,iff_comm] at hh

theorem book_from_match (hg : Signal D a b A) (hh : Signal E a b B)
    (h : answerMatch U A B) : BinaryBook D E U a b := by
  obtain ⟨P,hP⟩ := record hg
  obtain ⟨Q,hQ⟩ := record hh
  obtain ⟨F,hF⟩ := h
  refine ⟨(P.trans F).trans Q.symm,fun p z r hr => ?_⟩
  simp only [hP,hQ,Equiv.trans_apply,Q.apply_symm_apply]
  exact Set.ext_iff.mp (hF _) ⟨(z,r),hr⟩

theorem SameSigns.finite (h : SameSigns a G H) (hg : SignalCurve D a G)
    (hh : SignalCurve E a H) : EveryFinite D E a := by
  intro U hf
  filter_upwards [hg.2.2,hh.2.2,(h.tests hg hh).faces hf] with b hb hc he
  exact book_from_match hb hc he

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def axial (z : StationPoint) : StationPoint := ![-z 1,z 0]

def four (z : StationPoint) : Set Shot :=
  {(z,0),(-z,0),(axial z,0),(-axial z,0)}

def hit (D : Tide) (a b : ℝ) (p : Receiver 2) (z : StationPoint) :=
  Reach (g D) (co a 0 z) (co b p.2 p.1)

def contrast (D : Tide) (a b : ℝ) (z : StationPoint) : Prop :=
  ∃ p, hit D a b p (axial z) ∧ hit D a b p (-axial z) ∧
       ¬ hit D a b p z ∧ ¬ hit D a b p (-z)

theorem contrast_iff (hg : Signal D a b A) (z : StationPoint) :
    contrast D a b z ↔ axial z ⬝ᵥ (A *ᵥ axial z) < z ⬝ᵥ (A *ᵥ z) := by
  obtain ⟨P,hP⟩ := hg.2.2
  simp only [contrast,hit,hP,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,not_le]
  constructor
  · rintro ⟨p,h₁,h₂,h₃,h₄⟩
    linarith
  intro h
  let q : Receiver 2 := (0,(axial z ⬝ᵥ (A *ᵥ axial z))/2)
  refine ⟨P.symm q,?_⟩
  simp only [P.apply_symm_apply,q,dotProduct_zero,add_zero,neg_zero]
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem BinaryBook.contrast (h : BinaryBook D E (four z) a b)
    (hu : Grid.contrast D a b z) : Grid.contrast E a b z := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨p,h₁,h₂,h₃,h₄⟩ := hu
  exact ⟨P p,(hP p (axial z) 0 (by simp [four])).mp h₁,(hP p (-axial z) 0 (by simp [four])).mp h₂,
    fun he => h₃ ((hP p z 0 (by simp [four])).mpr he),
    fun he => h₄ ((hP p (-z) 0 (by simp [four])).mpr he)⟩

theorem contrast_linear (hl : L 1 = 0) :
    ∃ z, ∀ A : Mat 2, A.IsSymm →
      z ⬝ᵥ (A *ᵥ z) - axial z ⬝ᵥ (A *ᵥ axial z) = L A := by
  let P : Mat 2 := !![1,0;0,-1]
  let Q : Mat 2 := !![0,1;1,0]
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (⟨L P/2,L Q/2⟩ : ℂ) (n := 2) (by decide)
  have he := congrArg Complex.re hw
  have hf := congrArg Complex.im hw
  simp only [pow_two,Complex.mul_re,Complex.mul_im] at he hf
  refine ⟨![w.re,w.im],fun A hA => ?_⟩
  have h₀ : A 1 0 = A 0 1 := hA.apply 0 1
  have ha : A = ((A 0 0+A 1 1)/2) • (1:Mat 2) + ((A 0 0-A 1 1)/2) • P + A 0 1 • Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Q,h₀] <;> ring
  conv_rhs => rw [ha,map_add,map_add,map_smul,map_smul,map_smul,hl]
  simp [axial,dotProduct,mulVec,Fin.sum_univ_two,h₀]
  linear_combination (A 0 0 - A 1 1) * he + 2*A 0 1 * hf

theorem finite_signs (hg : SignalCurve D a G) (hh : SignalCurve E a H) :
    EveryFinite D E a ↔ SameSigns a G H := by
  refine ⟨?_,fun h => h.finite hg hh⟩
  intro h L hl
  obtain ⟨z,hz⟩ := contrast_linear hl
  unfold Settled
  filter_upwards [h (four z) (by simp [four]),hg.2.2,hh.2.2] with b hb hc hd
  have he : contrast D a b z ↔ contrast E a b z := ⟨hb.contrast,hb.symm.contrast⟩
  rw [contrast_iff hc,contrast_iff hd] at he
  rw [← hz _ hc.1,← hz _ hd.1,sub_pos,sub_pos]
  exact he

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem four_iff (hg : SignalCurve D a G) (hh : SignalCurve E a H) :
    EveryFinite D E a ↔ ∀ z, ∀ᶠ b in 𝓝[>] a,
      contrast D a b z ↔ contrast E a b z := by
  constructor
  · intro h z
    filter_upwards [h (four z) (by simp [four])] with b hb
    exact ⟨hb.contrast,hb.symm.contrast⟩
  intro h
  apply (finite_signs hg hh).mpr
  intro L hl
  obtain ⟨z,hz⟩ := contrast_linear hl
  unfold Settled
  filter_upwards [h z,hg.2.2,hh.2.2] with b hb hc hd
  rw [contrast_iff hc,contrast_iff hd] at hb
  rw [← hz _ hc.1,← hz _ hd.1,sub_pos,sub_pos]
  exact hb

theorem biased_sign {f q : ℝ → ℝ} (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    (hg : SignalCurve (biased M f q) a G) (hp : 0 < f a) (hL : L 1 = 0) :
    ∀ᶠ b in 𝓝[>] a, 0 < L (G b) ↔ L M < 0 := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  let K : Mat 2 →ₗ[ℝ] ℝ := -(u.comp freePart)
  have he : freePart M = M := by simp [freePart_apply,halfTrace_apply,hz]
  have hl : K 1 = 0 := by simp [K]
  have hl' : K M = -1 := by simp [K,he,hu]
  have hi := hg.lag_biased (Or.inr ⟨hl,hl'⟩) (Or.inr hp)
  filter_upwards [hg.2.2,hi.2] with b hb ht
  obtain ⟨k,hk⟩ := hb.aligned_biased hs hz hn
  have hh := (free_split (G b)).symm
  rw [hk] at hh
  have hc : 0 < K (G b) := by simpa [scaledLag,hl] using ht.1
  rw [hh,map_add,map_smul,map_smul,hl,hl',smul_zero,add_zero,smul_eq_mul] at hc
  rw [hh,map_add,map_smul,map_smul,hL,smul_zero,add_zero,smul_eq_mul]
  have hq : k < 0 := by linarith
  rw [← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.mpr hq),neg_pos]

theorem polarized_alias (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    {f q g r : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hq : Continuous q) (hr : Continuous r) (ha : 0 < f a) (hb : 0 < g a) :
    EveryFinite (biased M f q) (biased M g r) a := by
  obtain ⟨G,hG⟩ := signal_curve (biased_cont M hf hq) (biased_symm hs f q) a
  obtain ⟨H,hH⟩ := signal_curve (biased_cont M hg hr) (biased_symm hs g r) a
  apply (finite_signs hG hH).mpr
  intro L hL
  unfold Settled
  filter_upwards [biased_sign hs hz hn hG ha hL,biased_sign hs hz hn hH hb hL]
    with b hd he
  exact hd.trans he.symm

end Gravity.Plane.Grid
end

/-!
For a two-dimensional screen the classical adjugate is linear.
This yields a scalar mean value formula for every trace-free
observation of the source matrix on a short interval.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
variable {X Y J V C W : Tide}

def adjLinear : Mat 2 →ₗ[ℝ] Mat 2 where
  toFun := Matrix.adjugate
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,Matrix.add_apply,add_comm]
  map_smul' t A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem adj_deriv (h : MatrixField D X Y) (hL : L 1 = 0) (t : ℝ) :
    HasDerivAt (fun s => L (Y s * (X s).adjugate)) (-(X t).det * L (D t)) t := by
  have ha : HasDerivAt (fun s => (X s).adjugate) (Y t).adjugate t :=
    adjLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h t).1
  have hh := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((h t).2.fun_mul ha)
  apply hh.congr_deriv
  change L (-(D t * X t) * (X t).adjugate + Y t * (Y t).adjugate) = _
  simp only [neg_mul,mul_assoc,Matrix.mul_adjugate,
    mul_smul_comm,mul_one,map_add,map_neg,map_smul,hL,mul_zero,add_zero,smul_eq_mul]

theorem det_positive (h : MatrixField D X Y) (hd : Continuous D)
    (ha : ∀ s t, ¬ Conjugate D s t) (h₀ : X a = 1) (h₁ : X b = 0)
    (ht : t ∈ Ico a b) : 0 < (X t).det := by
  have hc : Continuous X := continuous_iff_continuousAt.mpr fun s => (h s).1.continuousAt
  by_contra! hh
  have he : 0 ∈ Icc (X t).det (X a).det := ⟨hh,by rw [h₀,det_one]; norm_num⟩
  obtain ⟨r,hr,hz⟩ := intermediate_value_Icc' ht.1 hc.matrix_det.continuousOn he
  obtain ⟨x,hx,hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨hy,_⟩ := h.applied hd x
  apply ha r b
  apply (conjugate_iff_global hd).mpr
  refine ⟨lt_of_le_of_lt hr.2 ht.2,_,hy,hx',by rw [h₁,zero_mulVec],?_⟩
  intro hi
  have hu := congrFun hi a
  exact (show (X a) *ᵥ x ≠ 0 from by rw [h₀,one_mulVec]; exact hx) hu

theorem vertex_mean (h : VertexPair D a J V C W) (hd : Continuous D)
    (ha : ∀ s t, ¬ Conjugate D s t) (hb : a < b) (hL : L 1 = 0) :
    ∃ t ∈ Ioo a b, ∃ d > (0:ℝ), L (sourceMatrix J C b) = -d * L (D t) := by
  let A := sourceMatrix J C b
  let X (s : ℝ) := C s - J s * A
  let Y (s : ℝ) := W s - V s * A
  have hX : MatrixField D X Y := h.2.2.2.1.minus h.1 A
  have h₀ : X a = 1 := by unfold X; rw [h.2.1,h.2.2.2.2.1,zero_mul,sub_zero]
  have h₁ : Y a = -A := by unfold Y; rw [h.2.2.1,h.2.2.2.2.2,one_mul,zero_sub]
  have h₂ : X b = 0 := by
    unfold X A sourceMatrix
    rw [mul_nonsing_inv_cancel_left _ _ (h.regular ha hb),sub_self]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => L (Y s * (X s).adjugate))
    (fun s => -(X s).det * L (D s)) hb
    (fun s _ => (adj_deriv hX hL s).continuousAt.continuousWithinAt)
    (fun s _ => adj_deriv hX hL s)
  have hc := det_positive hX hd ha h₀ h₂ (Ioo_subset_Ico_self ht)
  have hz : (0 : Mat 2).adjugate = 0 := adjLinear.map_zero
  rw [h₂,h₀,h₁,hz,mul_zero,map_zero,adjugate_one,mul_one,map_neg,zero_sub,neg_neg,
    eq_div_iff (sub_pos.mpr hb).ne'] at he
  refine ⟨t,ht,(X t).det*(b-a),mul_pos hc (sub_pos.mpr hb),?_⟩
  change L A = _
  rw [← he]
  ring

theorem signal_mean (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hg : SignalCurve D a G) (hL : L 1 = 0) :
    ∀ᶠ b in 𝓝[>] a, ∃ t ∈ Ioo a b, ∃ d > (0:ℝ), L (G b) = -d * L (D t) := by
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
  obtain ⟨t,hs',d,hp,hd'⟩ := vertex_mean h he ha hb.1 hL
  exact ⟨t,hs',d,hp,by rw [hv,heq (Ioo_subset_Icc_self hs'),hd']⟩

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def OneSide (D : Tide) (a : ℝ) : Prop :=
  ∀ L : Mat 2 →ₗ[ℝ] ℝ, L 1 = 0 →
    (∀ᶠ t in 𝓝[>] a, L (D t) < 0) ∨ ∀ᶠ t in 𝓝[>] a, 0 ≤ L (D t)

theorem oneSide_analytic (hd : AnalyticAt ℝ (fun t => freePart (D t)) a) :
    OneSide D a := by
  intro L hl
  have ha : AnalyticAt ℝ (fun t => L (D t)) a := by
    have hh := (L.toContinuousLinearMap.analyticAt _).comp hd
    apply hh.congr
    filter_upwards with t
    change L (freePart (D t)) = L (D t)
    simp [freePart_apply,hl]
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with hz|hz
  · exact Or.inr (Eventually.mono (hz.filter_mono nhdsWithin_le_nhds) fun _ hh => hh.ge)
  have he : ∀ᶠ t in 𝓝[>] a, L (D t) ≠ 0 := hz.filter_mono
    (nhdsWithin_mono _ (show Ioi a ⊆ {a}ᶜ from fun _ ht => ne_of_gt ht))
  have hc := ha.eventually_analyticAt
  have hf : ∀ᶠ t in 𝓝[>] a, L (D t) ≠ 0 ∧ ContinuousAt (fun t => L (D t)) t :=
    he.and ((hc.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.continuousAt)
  obtain ⟨r,hr,hf'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf
  have hi : ContinuousOn (fun t => L (D t)) (Ioo a r) :=
    fun t ht => (hf' ht).2.continuousWithinAt
  have hn := (convex_Ioo a r).isPreconnected.image _ hi
  by_cases hk : ∃ t ∈ Ioo a r, L (D t) < 0
  · obtain ⟨t,ht,hu⟩ := hk
    left
    filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,Subset.rfl⟩] with b hb
    by_contra! h
    obtain ⟨s,hs,hz'⟩ := hn.ordConnected.out ⟨t,ht,rfl⟩ ⟨b,hb,rfl⟩ (show (0:ℝ) ∈ Icc _ _ from ⟨hu.le,h⟩)
    exact (hf' hs).1 hz'
  right
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,Subset.rfl⟩] with b hb
  exact le_of_not_gt (fun h => hk ⟨b,hb,h⟩)

theorem sign_negative (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hg : SignalCurve D a G) (hL : L 1 = 0) (h : ∀ᶠ t in 𝓝[>] a, L (D t) < 0) :
    ∀ᶠ b in 𝓝[>] a, 0 < L (G b) := by
  obtain ⟨r,hr,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,Subset.rfl⟩,signal_mean hd hs hg hL]
    with b hb he
  obtain ⟨t,ht,d,hp,hq⟩ := he
  rw [hq]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp) (h' ⟨ht.1,ht.2.trans hb.2⟩)

theorem sign_nonneg (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hg : SignalCurve D a G) (hL : L 1 = 0) (h : ∀ᶠ t in 𝓝[>] a, 0 ≤ L (D t)) :
    ∀ᶠ b in 𝓝[>] a, ¬ 0 < L (G b) := by
  obtain ⟨r,hr,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,Subset.rfl⟩,signal_mean hd hs hg hL]
    with b hb he
  obtain ⟨t,ht,d,hp,hq⟩ := he
  rw [hq]
  exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (h' ⟨ht.1,ht.2.trans hb.2⟩))

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def SameRay (A B : Mat 2) : Prop := ∃ d > (0:ℝ), B = d • A
def Oriented (D E : Tide) : Prop := Dense {t | SameRay (freePart (D t)) (freePart (E t))}

theorem SameRay.symm (h : SameRay A B) : SameRay B A := by
  obtain ⟨d,hp,he⟩ := h
  exact ⟨d⁻¹,inv_pos.mpr hp,by rw [he,inv_smul_smul₀ hp.ne']⟩

theorem separate_rays (ha : A ≠ 0) (hb : B ≠ 0) (h : ¬ SameRay A B) :
    ∃ ℓ : Mat 2 →ₗ[ℝ] ℝ, ℓ A < 0 ∧ 0 < ℓ B := by
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℝ ha
  by_cases he : B - p B • A = 0
  · have hh := sub_eq_zero.mp he
    have hu : p B ≠ 0 := fun hv => hb (by rw [hh,hv,zero_smul])
    have hn : p B < 0 := lt_of_le_of_ne (le_of_not_gt (fun hl => h ⟨_,hl,hh⟩)) hu
    exact ⟨-p,by simp [hp],by simp [hn]⟩
  obtain ⟨q,hq⟩ := Module.Projective.exists_dual_eq_one ℝ he
  rw [map_sub,map_smul,smul_eq_mul] at hq
  let k := q-q A • p
  have hh : k A = 0 := by simp [k,hp]
  have hi : k B = 1 := by
    simp only [k,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith
  refine ⟨(p B+1) • k-p,?_,?_⟩
  · simp [hh,hp]
  simp [hi]

theorem no_open_split (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (htm : Dense T)
    (h : ∀ t ∈ T, EveryFinite D E t)
    (ℓ : Mat 2 →ₗ[ℝ] ℝ) (u : ∀ᶠ t in 𝓝 a, ℓ (freePart (D t)) < 0 ∧
       0 ≤ ℓ (freePart (E t))) : False := by
  obtain ⟨l,r,hm,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp u
  obtain ⟨b,hb,hb'⟩ := htm.exists_between (hm.1.trans hm.2)
  have hv : ∀ᶠ t in 𝓝[>] b,
      ℓ (freePart (D t)) < 0 ∧ 0 ≤ ℓ (freePart (E t)) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hb'.2,fun _ h' => hu ⟨hb'.1.trans h'.1,h'.2⟩⟩
  let L := ℓ.comp freePart
  have hL : L 1 = 0 := by simp [L]
  obtain ⟨G,hG⟩ := signal_curve hd hs b
  obtain ⟨H,hH⟩ := signal_curve he ht b
  have hi := (finite_signs hG hH).mp (h b hb) L hL
  have hj := sign_negative hd hs hG hL (hv.mono fun _ h' => h'.1)
  have hk := sign_nonneg he ht hH hL (hv.mono fun _ h' => h'.2)
  unfold Settled at hi
  obtain ⟨_,hh,h₁,h₂⟩ := (hi.and (hj.and hk)).exists
  exact h₂ (hh.mp h₁)

theorem oriented_local (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (htm : Dense T)
    (h : ∀ t ∈ T, EveryFinite D E t) (ha : freePart (D a) ≠ 0)
    (u : ∀ᶠ t in 𝓝 a, ¬ SameRay (freePart (D t)) (freePart (E t))) : False := by
  have cu := freePart.continuous_of_finiteDimensional.comp hd
  have cv := freePart.continuous_of_finiteDimensional.comp he
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℝ ha
  have hc : ∀ᶠ t in 𝓝 a, (-p) (freePart (D t)) < 0 :=
    ((-p).continuous_of_finiteDimensional.comp cu).continuousAt.eventually
      (gt_mem_nhds (by simpa using (show -p (freePart (D a)) < 0 by rw [hp]; norm_num)))
  apply no_open_split hd hs he ht htm h (-p) (a := a)
  filter_upwards [hc,u,cu.continuousAt.eventually_ne ha] with t hp' ht' hn
  refine ⟨hp',?_⟩
  by_cases hz : freePart (E t) = 0
  · simp [hz]
  obtain ⟨ℓ,hl,hr⟩ := separate_rays hn hz ht'
  apply False.elim
  apply no_open_split hd hs he ht htm h ℓ (a := t)
  exact ((ℓ.continuous_of_finiteDimensional.comp cu).continuousAt.eventually
    (gt_mem_nhds hl)).and (((ℓ.continuous_of_finiteDimensional.comp cv).continuousAt.eventually
    (lt_mem_nhds hr)).mono fun _ hv => hv.le)

theorem oriented_of_dense (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (htm : Dense T)
    (h : ∀ t ∈ T, EveryFinite D E t) : Oriented D E := by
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
    exact oriented_local he ht hd hs htm
      (fun t ht' U hf => (h t ht' U hf).mono fun _ hm => hm.symm)
      h₂ (hu.mono fun _ hn' hh => hn' hh.symm)
  exact oriented_local hd hs he ht htm h h₁ hu

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem Oriented.symm (h : Oriented D E) : Oriented E D :=
  Dense.mono (fun _ hx => SameRay.symm hx) h

theorem Oriented.no_split (h : Oriented D E) (hl : L 1 = 0)
    (hu : ∀ᶠ t in 𝓝[>] a, L (D t) < 0) (hv : ∀ᶠ t in 𝓝[>] a, 0 ≤ L (E t)) :
    False := by
  obtain ⟨r,hr,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hu.and hv)
  obtain ⟨t,⟨d,hp,he⟩,ht⟩ := Dense.exists_between h hr
  obtain ⟨hx,hy⟩ := hu' ht
  have hh := congrArg L he
  simp [freePart_apply,hl] at hh
  exact not_lt.mpr hy (by rw [hh]; exact mul_neg_of_pos_of_neg hp hx)

theorem Oriented.finite (h : Oriented D E) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (ha : OneSide D a) (hb : OneSide E a) :
    EveryFinite D E a := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  apply (finite_signs hG hH).mpr
  intro L hl
  unfold Settled
  rcases ha L hl with hi|hi <;> rcases hb L hl with hj|hj
  · filter_upwards [sign_negative hd hs hG hl hi,sign_negative he ht hH hl hj] with b hp hq
    exact iff_of_true hp hq
  · exact False.elim (h.no_split hl hi hj)
  · exact False.elim (h.symm.no_split hl hj hi)
  filter_upwards [sign_nonneg hd hs hG hl hi,sign_nonneg he ht hH hl hj] with b hp hq
  exact iff_of_false hp hq

theorem orientation_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (htm : Dense T)
    (hu : ∀ t ∈ T, OneSide D t) (hv : ∀ t ∈ T, OneSide E t) :
    (∀ a ∈ T, EveryFinite D E a) ↔ Oriented D E :=
  ⟨oriented_of_dense hd hs he ht htm,
   fun h a ha => h.finite hd hs he ht (hu a ha) (hv a ha)⟩

theorem analytic_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (htm : Dense T)
    (hu : ∀ t ∈ T, AnalyticAt ℝ (fun x => freePart (D x)) t)
    (hv : ∀ t ∈ T, AnalyticAt ℝ (fun x => freePart (E x)) t) :
    (∀ a ∈ T, EveryFinite D E a) ↔ Oriented D E :=
  orientation_iff hd hs he ht htm
    (fun t h => oneSide_analytic (hu t h)) (fun t h => oneSide_analytic (hv t h))

end Gravity.Plane.Grid
end

/-!
Sharp budget in the number of fixed binary launch events per phase.
The sample event set is fixed before the receiver phase is varied.
A countable set of emission events suffices, even though no finite
set at each emission phase can determine the vacuum geometry.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

abbrev Plan := ℝ → Set Shot

def counts (V : Plan) (n : ℝ → ENat) := ∀ a, (V a).encard ≤ n a

def trial (V : Plan) (D E : Tide) : Prop :=
  ∀ a, ∃ᶠ b in 𝓝[>] a, BinaryBook D E (V a) a b

def universal (V : Plan) : Prop :=
  ∀ D E : Tide, Continuous D → (∀ t, (D t).IsSymm) →
    Continuous E → (∀ t, (E t).IsSymm) → trial V D E → D = E

def geometric (V : Plan) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E →
    (∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook D E (V a) a b) → Invariant.MapsOnto D E

def shotGrid (σ : Pitch) (S : Set StationPoint) : Set Shot :=
  {p | p.1 ∈ S ∧ ∃ i : ℤ, p.2 = (i:ℝ)*σ p.1}

def calendar (T : Set ℝ) (σ : Pitch) (S : Set StationPoint) : Plan := by
  classical
  exact fun a => if a ∈ T then shotGrid σ S else ∅

theorem shot_grid_iff :
    BinaryBook D E (shotGrid σ S) a b ↔ Book σ D E S a b b := by
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨P,fun p z hz i => hP p z _ ⟨hz,i,rfl⟩⟩
  rintro ⟨P,hP⟩
  refine ⟨P,fun p z r hr => ?_⟩
  obtain ⟨hz,i,hi⟩ := hr
  change r = (i:ℝ)*σ z at hi
  rw [hi]
  exact hP p z hz i

theorem grid_countable (hf : S.Finite) (σ : Pitch) :
    (shotGrid σ S).Countable := by
  apply (((hf.countable.prod (countable_univ (α := ℤ))).image
    (fun p : StationPoint × ℤ => (p.1,(p.2:ℝ)*σ p.1)))).mono
  rintro ⟨z,r⟩ ⟨hz,i,hi⟩
  exact ⟨(z,i),⟨hz,trivial⟩,Prod.ext rfl hi.symm⟩

theorem calendar_universal (htm : Dense T) (hr : References S)
    (hp : Positive σ S) (hi : Separated σ S) (hq : QuadraticSites S) :
    universal (calendar T σ S) := by
  intro D E hd hs he ht h
  have hh : T ⊆ {a | D a = E a} := by
    intro a ha
    obtain ⟨G,hG⟩ := signal_curve hd hs a
    obtain ⟨H,hH⟩ := signal_curve he ht a
    have hu : SharedGerm D E S a := by
      apply ((h a).and_eventually (hG.2.2.and hH.2.2)).mono
      rintro b ⟨hb,h₁,h₂⟩
      rw [calendar,ite_eq_left ha,shot_grid_iff] at hb
      exact ((records_equivalent hr hp hi h₁ h₂).1.mp hb).shared
    exact hu.eq hq hd hs he ht
  exact funext fun a => (isClosed_eq hd he).closure_subset_iff.mpr hh (htm a)

theorem six_references : References (sumSites 2) := by
  have h₀ : (0 : FieldVec 2) ∈ sumSites 2 := standard_sum (origin 2)
  have he (i : Fin 2) : basis i ∈ sumSites 2 :=
    standard_sum ⟨basis i,basis_station i⟩
  intro i
  fin_cases i
  · convert h₀ using 1
    ext j
    fin_cases j <;> rfl
  · convert he 0 using 1
    ext j
    fin_cases j <;> rfl
  convert he 1 using 1
  ext j
  fin_cases j <;> rfl

theorem countable_plan {n : ℝ → ENat} (hn : Dense {t | n t = ⊤}) :
    ∃ V : Plan, counts V n ∧ universal V ∧
      {p : ℝ × Shot | p.2 ∈ V p.1}.Countable ∧
      ∀ a, V a = ∅ ∨ V a = shotGrid (splitPitch (Real.sqrt 2) 1) (sumSites 2) := by
  classical
  obtain ⟨T,ht,hu,hv⟩ := TopologicalSpace.exists_countable_dense_subset {t | n t = ⊤}
  have hh : Dense T := fun a => isClosed_closure.closure_subset_iff.mpr hv (hn a)
  let σ := splitPitch (Real.sqrt 2) 1
  have hp := split_positive (show 0 < Real.sqrt 2 by positivity) one_pos (sumSites 2)
  have hi := split_separated (p := Real.sqrt 2) (q := 1)
    (by simpa using irrational_sqrt_two) (sumSites 2)
  refine ⟨calendar T σ (sumSites 2),?_,calendar_universal hh six_references hp hi
    (sum_quadratic 2),?_,?_⟩
  · intro a
    by_cases ha : a ∈ T
    · rw [show n a = ⊤ from hu ha]
      exact le_top
    simp [calendar,ha]
  · apply (ht.prod (grid_countable (show (sumSites 2).Finite from finite_range _) σ)).mono
    rintro ⟨a,p⟩ ha
    by_cases hb : a ∈ T
    · exact ⟨hb,by simpa [calendar,hb] using ha⟩
    simp [calendar,hb] at ha
  intro a
  by_cases ha : a ∈ T <;> simp [calendar,ha,σ]

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem off_dense {n : ℝ → ENat} (hn : ¬ Dense {t | n t = ⊤}) :
    ∃ (f : ℝ → ℝ) (x : ℝ), ContDiff ℝ ∞ f ∧ 0 < f x ∧ f (x+2) = 0 ∧
      (∀ a, 0 ≤ f a) ∧ ∀ a, n a = ⊤ → ∀ᶠ t in 𝓝 a, f t = 0 := by
  let T := {t | n t = ⊤}
  have ht (a : ℝ) : Rate .weak 0 0 1 a := by simp [Rate]
  have hv : ¬ Dense {a ∈ T | Rate .weak 0 0 1 a} := by
    intro h
    apply hn
    exact Dense.mono (show {a ∈ T | Rate .weak 0 0 1 a} ⊆ T from fun _ hh => hh.1) h
  obtain ⟨f,x,hf,hx,hy,hg,hu⟩ := Invariant.compact_pulse (P := fun _ => True) hv
    (Eventually.of_forall fun _ => trivial)
  exact ⟨f,x,hf,hx,hy,fun a => (hg a).1,fun a ha => (hu a ha).resolve_right (not_not.mpr (ht a))⟩

theorem scalar_alias (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) (hp : 0 ≤ f a) :
    EveryFinite (fun _ => (1:ℝ) • M) (fun t => (1+f t) • M) a := by
  have he (r : ℝ → ℝ) : biased M r (fun _ => 0) = fun t => r t • M := by
    funext t
    simp [biased]
  rw [← he (fun _ => 1),← he (fun t => 1+f t)]
  exact polarized_alias hs hz hn continuous_const (continuous_const.add hf) continuous_const
    continuous_const one_pos (by linarith)

theorem finite_forever {n : ℝ → ENat} (hn : ¬ Dense {t | n t = ⊤}) :
    ∃ D E : Tide, VacuumProfile D ∧ VacuumProfile E ∧ ¬ Invariant.MapsOnto D E ∧
      ∀ a, (n a = ⊤ → ∀ᶠ b in 𝓝[>] a, ∀ U, BinaryBook D E U a b) ∧
        EveryFinite D E a := by
  obtain ⟨f,x,hf,hx,hy,hg,hu⟩ := off_dense hn
  let M : Mat 2 := !![1,0;0,-1]
  have hs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : M.trace = 0 := by norm_num [M,trace_fin_two]
  have hm : M ≠ 0 := by
    intro he
    have hh := congrArg (fun N => N 0 0) he
    norm_num [M] at hh
  have hd := vacuum_polarized (f := fun _ => 1) hs hz contDiff_const
  have he := vacuum_polarized (f := fun t => 1+f t) hs hz (contDiff_const.add hf)
  refine ⟨_,_,hd,he,Invariant.no_constant_map hm hd he hx hy,fun a => ⟨?_,?_⟩⟩
  · intro ha
    obtain ⟨l,r,ht',hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu a ha)
    filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht'.2,Subset.rfl⟩] with b hb
    intro U
    refine ⟨Equiv.refl _,fun p z v _ => ?_⟩
    apply reach_eq_on (p := co a v z) (q := co b p.2 p.1)
    change EqOn _ _ (Icc a b)
    intro t ht''
    simp [show f t = 0 from hh (Icc_subset_Ioo ht'.1 hb.2 ht'')]
  exact scalar_alias hs hz hm hf.continuous (hg a)

theorem universal.geometric {V : Plan} (h : universal V) : geometric V := by
  intro D E hd he hh
  rw [h D E hd.1.continuous hd.2.1 he.1.continuous he.2.1 (fun a => (hh a).frequently)]
  exact (Invariant.Isometric.refl E).onto

theorem universal.energy {V : Plan} (h : universal V) (hk : 0 < κ)
    {A B : MetricField 2} (hd : EnergySolution κ D A) (he : EnergySolution κ E B)
    (hh : trial V D E) : D = E ∧ A = B := by
  have hu := h D E hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hh
  refine ⟨hu,?_⟩
  rw [(hd.geometry hk).2.2.2.2.1,(he.geometry hk).2.2.2.2.1,hu]

theorem budget_iff (n : ℝ → ENat) :
    ((∃ V : Plan, counts V n ∧ geometric V) ↔ Dense {t | n t = ⊤}) ∧
    ((∃ V : Plan, counts V n ∧ universal V ∧
      {p : ℝ × Shot | p.2 ∈ V p.1}.Countable) ↔ Dense {t | n t = ⊤}) := by
  have need : (∃ V : Plan, counts V n ∧ geometric V) → Dense {t | n t = ⊤} := by
    rintro ⟨V,hv,h⟩
    by_contra hn
    obtain ⟨D,E,hd,he,hf,hr⟩ := finite_forever hn
    apply hf
    apply h D E hd he
    intro a
    by_cases ha : n a = ⊤
    · exact ((hr a).1 ha).mono (fun _ hh => hh _)
    exact (hr a).2 _ (encard_lt_top_iff.mp ((hv a).trans_lt (lt_top_iff_ne_top.mpr ha)))
  constructor
  · refine ⟨need,fun hn => ?_⟩
    obtain ⟨V,hv,h,_⟩ := countable_plan hn
    exact ⟨V,hv,h.geometric⟩
  refine ⟨fun ⟨V,hv,h,_⟩ => need ⟨V,hv,h.geometric⟩,fun hn => ?_⟩
  obtain ⟨V,hv,h,hc,_⟩ := countable_plan hn
  exact ⟨V,hv,h,hc⟩

end Gravity.Plane.Grid
end
