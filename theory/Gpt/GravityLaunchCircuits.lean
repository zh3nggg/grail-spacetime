import Gpt.GravityLaunchAxes

/-!
Helly reduction in the actual affine image of a table.
The circuit criterion for sign patterns is classical. Compare
Fu, Li, Liang and Wang, arXiv:2408.03527v2, Lemma 3.2(ii).
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

/-- Minimal infeasibility is tested inside the image of the receiver
coordinates. In particular four collinear stations do not give a new
condition beyond triples, even at a fixed positive window length. -/
theorem rank_helly (hf : U.Finite) (hh : ∀ W ⊂ U, AnswersIn W A B)
    (hu : ¬AnswersIn U A B) :
    U.ncard ≤ finrank ℝ (LinearMap.range (affineTable U)) + 1 := by
  classical
  let := hf.fintype
  by_contra! h
  apply hu
  intro s
  let R := LinearMap.range (affineTable U)
  let F (i : ↥U) := {y : R | i.val.2 ≤ level A s i.val.1 ↔ 0 ≤ y.val i + biasTable U B i}
  have hc (i : ↥U) : Convex ℝ (F i) := by
    intro x hx y hy d e hd he hde
    change (i.val.2 ≤ level A s i.val.1 ↔ 0 ≤ x.val i + biasTable U B i) at hx
    change (i.val.2 ≤ level A s i.val.1 ↔ 0 ≤ y.val i + biasTable U B i) at hy
    change i.val.2 ≤ level A s i.val.1 ↔ 0 ≤ d*x.val i + e*y.val i + biasTable U B i
    by_cases hp : i.val.2 ≤ level A s i.val.1
    · have h₀ := add_nonneg (mul_nonneg hd (hx.mp hp)) (mul_nonneg he (hy.mp hp))
      exact iff_of_true hp (by linear_combination h₀ + biasTable U B i * hde)
    have h₁ := lt_of_not_ge (mt hx.mpr hp)
    have h₂ := lt_of_not_ge (mt hy.mpr hp)
    refine iff_of_false hp (not_le_of_gt ?_)
    rcases hd.eq_or_lt with h'|h'
    · simpa [← h',show e=1 by linarith] using h₂
    have hm := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h' h₁)
      (mul_nonpos_of_nonneg_of_nonpos he h₂.le)
    linear_combination hm - biasTable U B i * hde
  have hi (I : Finset (↥U)) (_ : I ⊆ Finset.univ)
      (hI : I.card ≤ finrank ℝ R + 1) : (⋂ i ∈ I, F i).Nonempty := by
    have he : I.card < (Finset.univ : Finset (↥U)).card := by
      rw [Finset.card_univ,← Set.toFinset_card,← Set.ncard_eq_toFinset_card']
      exact hI.trans_lt h
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card he
    have hs : Subtype.val '' (I : Set (↥U)) ⊂ U := by
      refine ⟨?_,fun hx => ?_⟩
      · rintro _ ⟨j,_,rfl⟩; exact j.property
      obtain ⟨j,hj,hij⟩ := hx i.property
      exact hi (Subtype.ext hij ▸ hj)
    obtain ⟨y,hy⟩ := hh _ hs s
    refine ⟨⟨affineTable U y,LinearMap.mem_range_self _ _⟩,mem_iInter₂.mpr fun j hj => ?_⟩
    change _ ↔ 0 ≤ (affineTable U y + biasTable U B) j
    rw [biasTable_apply,sub_nonneg]
    exact hy _ ⟨j,hj,rfl⟩
  obtain ⟨⟨_,y,rfl⟩,hy⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := F)
    (s := Finset.univ) (fun i _ => hc i) hi
  refine ⟨y,fun i hi => ?_⟩
  have hh' := mem_iInter₂.mp hy ⟨i,hi⟩ (Finset.mem_univ _)
  change _ ↔ 0 ≤ (affineTable U y + biasTable U B) ⟨i,hi⟩ at hh'
  rwa [biasTable_apply,sub_nonneg] at hh'

theorem minimal_hyperplane (hf : U.Finite) (hh : ∀ W ⊂ U, AnswersIn W A B)
    (hu : ¬AnswersIn U A B) :
    ∃ φ : Coeff U, φ ≠ 0 ∧ LinearMap.range (affineTable U) = LinearMap.ker φ := by
  classical
  let := hf.fintype
  have hn : LinearMap.range (affineTable U) ≠ ⊤ := by
    intro h
    apply hu
    apply coeff_suffices (φ := 0) (by simp [h])
    exact ⟨1,one_pos,by simp⟩
  obtain ⟨φ,hφ,hp⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  have hc := rank_helly hf hh hu
  have hm := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hc
  rw [finrank_pi] at hm
  exact ⟨φ,hφ,Submodule.eq_of_le_of_finrank_le hp (by omega)⟩

open scoped Classical in
def weight (φ : Coeff U) (i : ↥U) := φ (Pi.single i (1:ℝ))

theorem minimal_support (hh : ∀ W ⊂ U, AnswersIn W A B)
    (hu : ¬AnswersIn U A B) (he : LinearMap.range (affineTable U) = LinearMap.ker φ)
    (i : ↥U) : weight φ i ≠ 0 := by
  classical
  intro hz
  change φ (Pi.single i (1:ℝ)) = 0 at hz
  apply hu
  intro s
  have hi : U \ {i.val} ⊂ U :=
    ⟨sdiff_subset,fun h => (h i.property).2 rfl⟩
  obtain ⟨y,hy⟩ := hh _ hi s
  let δ := level A s i.val.1 - level B y i.val.1
  let v : ↥U → ℝ := δ • Pi.single i (1:ℝ)
  have hv : affineTable U y + v ∈ LinearMap.range (affineTable U) := by
    have ho := LinearMap.mem_range_self (affineTable U) y
    apply Submodule.add_mem _ ho
    rw [he,LinearMap.mem_ker,show v=δ • Pi.single i (1:ℝ) from rfl,map_smul,hz,smul_zero]
  obtain ⟨u,hu'⟩ := hv
  refine ⟨u,fun j hj => ?_⟩
  let k : ↥U := ⟨j,hj⟩
  have hv' : level B u j.1 = level B y j.1 + v k := by
    change affineTable U u k + residue B j.1 = affineTable U y k + residue B j.1 + v k
    rw [hu',Pi.add_apply,add_right_comm]
  rw [hv']
  by_cases hk : k = i
  · have hj' : j = i.val := congrArg Subtype.val hk
    rw [hk,hj']
    simp [v,δ]
  have hi' : j ≠ i.val := fun h => hk (Subtype.ext h)
  simp only [v,Pi.smul_apply,Pi.single_eq_of_ne hk,smul_zero,add_zero]
  exact hy j ⟨hj,hi'⟩

theorem minimal_distinct (hu : ¬AnswersIn U A B)
    (he : LinearMap.range (affineTable U) = LinearMap.ker φ) :
    InjOn Prod.fst U := by
  classical
  intro x hx y hy hxy
  by_contra hn
  let i : ↥U := ⟨x,hx⟩
  let j : ↥U := ⟨y,hy⟩
  have hij : i ≠ j := fun h => hn (congrArg Subtype.val h)
  let v := biasTable U A - biasTable U B
  have hv : φ v ≠ 0 := by
    intro hz
    rw [show v=biasTable U A - biasTable U B from rfl,map_sub,sub_eq_zero] at hz
    exact hu (coeff_suffices he ⟨1,one_pos,by rw [one_mul,hz]⟩)
  let u : ↥U → ℝ := Pi.single i (1:ℝ)
  let a := φ u / φ v
  have hs : u - a • v ∈ LinearMap.range (affineTable U) := by
    rw [he,LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,show a=φ u /φ v from rfl,
      div_mul_cancel₀ _ hv,sub_self]
  obtain ⟨z,hz⟩ := hs
  have hd : (u - a • v) i = (u - a • v) j := by
    rw [← hz]
    change bary x.1 ⬝ᵥ z = bary y.1 ⬝ᵥ z
    rw [hxy]
  have hi : v i = v j := by
    change residue A x.1 - x.2 - (residue B x.1 - x.2) =
      residue A y.1 - y.2 - (residue B y.1 - y.2)
    rw [hxy]
    ring
  simp [u,Pi.single_eq_of_ne hij.symm,hi] at hd

end Gravity.Plane.Grid.Circuit
end

/-!
An integer address leaves only two neighboring firing events per
station in the finite obstruction problem. The comparison must preserve
strict signs relative to every element of the weighted additive group.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

/-- The second coordinate of an index is only an auxiliary tag.
No two rows in a genuine circuit have the same station. -/
structure Relation (S : Set StationPoint) (U : Set Shot) (φ : Coeff U) : Prop where
  sites : ∀ i ∈ U, i.1 ∈ S
  card : U.encard ≤ 4
  distinct : InjOn Prod.fst U
  proper : φ ≠ 0
  ker : LinearMap.range (affineTable U) = LinearMap.ker φ
  support : ∀ i : ↥U, weight φ i ≠ 0

def cells (σ : Pitch) (U : Set Shot) : (↥U → ℤ) →+ (↥U → ℝ) where
  toFun j i := (j i:ℝ) * σ i.val.1
  map_zero' := by ext; simp
  map_add' j k := by ext; simp [add_mul]

def group (σ : Pitch) (φ : Coeff U) : AddSubgroup ℝ :=
  (φ.toAddMonoidHom.comp (cells σ U)).range

theorem mem_group {x : ℝ} :
    x ∈ group σ φ ↔ ∃ j : ↥U → ℤ, φ (cells σ U j) = x := Iff.rfl

def projected (φ : Coeff U) := φ.comp (offsetTable U)

def agrees (Γ : AddSubgroup ℝ) (x y : ℝ) :=
  ∀ s ∈ Γ, (s < x ↔ s < y) ∧ (x < s ↔ y < s)

def criterion (σ : Pitch) (S : Set StationPoint) (A B : Mat 2) :=
  ∀ W (ψ : Coeff W), Relation S W ψ →
    agrees (group σ ψ) (projected ψ A) (projected ψ B)

theorem agrees.symm {Γ : AddSubgroup ℝ} {x y : ℝ} (h : agrees Γ x y) :
    agrees Γ y x := fun _ hs => ⟨(h _ hs).1.symm,(h _ hs).2.symm⟩

theorem criterion.symm (h : criterion σ S A B) : criterion σ S B A :=
  fun W ψ hW => (h W ψ hW).symm

theorem Relation.finite (h : Relation S U φ) : U.Finite :=
  finite_of_encard_le_coe (k := 4) (by exact_mod_cast h.card)

theorem Relation.strict (h : Relation S U φ) (hc : criterion σ S A B)
    (he : ∀ i ∈ U, ∃ j : ℤ, i.2 = (j:ℝ)*σ i.1) : AnswersIn U A B := by
  choose j hj using fun i : ↥U => he i.val i.property
  have hh : cells σ U j = heights U := funext fun i => (hj i).symm
  have h₀ : φ (heights U) ∈ group σ φ := mem_group.mpr ⟨j,by rw [hh]⟩
  have h₁ := hc U φ h _ h₀
  apply coeff_suffices h.ker
  apply signs_scale
  · simpa only [biasTable,map_sub,sub_pos,projected,LinearMap.comp_apply] using h₁.1
  simpa only [biasTable,map_sub,neg_sub,sub_pos,projected,LinearMap.comp_apply] using h₁.2

theorem circuit_sufficient (hf : U.Finite) (hs : ∀ i ∈ U, i.1 ∈ S)
    (he : ∀ i ∈ U, ∃ j : ℤ, i.2 = (j:ℝ)*σ i.1) (hc : criterion σ S A B) :
    AnswersIn U A B := by
  classical
  by_contra hn
  let V := {W : Set Shot | W ⊆ U ∧ ¬AnswersIn W A B}
  have hv : V.Finite := hf.powerset.subset fun _ h => h.1
  obtain ⟨W,⟨hw,h₀⟩,hmin⟩ := Set.exists_min_image V Set.ncard hv ⟨U,Subset.rfl,hn⟩
  have hfin := hf.subset hw
  have hproper : ∀ W' ⊂ W, AnswersIn W' A B := by
    intro W' hh
    by_contra h₁
    exact (hmin W' ⟨hh.1.trans hw,h₁⟩).not_gt (Set.ncard_lt_ncard hh hfin)
  obtain ⟨ψ,hψ,hk⟩ := minimal_hyperplane hfin hproper h₀
  have hr := rank_helly hfin hproper h₀
  have hle := LinearMap.finrank_range_le (affineTable W)
  have hc' : W.encard ≤ 4 := by
    simp only [Level,finrank_pi,Fintype.card_fin] at hle
    rw [← Set.Finite.cast_ncard_eq hfin]
    exact_mod_cast (show W.ncard ≤ 4 by omega)
  have hm : Relation S W ψ := ⟨fun i hi => hs i (hw hi),hc',minimal_distinct h₀ hk,hψ,hk,
    minimal_support hproper h₀ hk⟩
  exact h₀ (hm.strict hc fun i hi => he i (hw hi))

theorem included_of_criterion (hf : S.Finite) (hp : Positive σ S) (hc : criterion σ S A B) :
    Included σ A B S := by
  intro s
  let k := codes σ S A s
  let lo (z : ↥S) : Shot := (z.val,(k z:ℝ)*σ z.val)
  let hi (z : ↥S) : Shot := (z.val,((k z:ℝ)+1)*σ z.val)
  let U := Set.range lo ∪ Set.range hi
  let := hf.fintype
  have hfin : U.Finite := (finite_range lo).union (finite_range hi)
  have hsite : ∀ i ∈ U, i.1 ∈ S := by
    rintro _ (⟨z,rfl⟩|⟨z,rfl⟩) <;> exact z.property
  have he : ∀ i ∈ U, ∃ j : ℤ, i.2 = (j:ℝ)*σ i.1 := by
    rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨k z,rfl⟩
    exact ⟨k z+1,by simp [hi]⟩
  obtain ⟨y,hy⟩ := circuit_sufficient hfin hsite he hc s
  refine ⟨y,fun z hz => ?_⟩
  let i : ↥S := ⟨z,hz⟩
  have hl := hy (lo i) (Or.inl ⟨i,rfl⟩)
  have hu := hy (hi i) (Or.inr ⟨i,rfl⟩)
  change ((k i:ℝ)*σ z ≤ level A s z ↔ (k i:ℝ)*σ z ≤ level B y z) at hl
  change (((k i:ℝ)+1)*σ z ≤ level A s z ↔ ((k i:ℝ)+1)*σ z ≤ level B y z) at hu
  rw [symbol_iff (hp z hz),eq_comm,Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ (hp z hz)).mpr (hl.mp ((le_div_iff₀ (hp z hz)).mp (Int.floor_le _))),
    (div_lt_iff₀ (hp z hz)).mpr (lt_of_not_ge (mt hu.mpr (not_le_of_gt
      ((div_lt_iff₀ (hp z hz)).mp (Int.lt_floor_add_one _)))))⟩

end Gravity.Plane.Grid.Circuit
end

/-!
All integer markings of one affine relation detect a scalar
position relative to the generated additive subgroup. Strict
inequalities detect equality as well, even with one-sided firing.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

theorem projected_sum [Fintype (↥U)] (φ : Coeff U) (v : ↥U → ℝ) :
    φ v = ∑ i, v i * weight φ i := by
  classical
  simpa only [Pi.basisFun_apply,weight] using coeff_sum φ v

theorem affine_zero (h : Relation S U φ) (s : Level) : φ (affineTable U s) = 0 :=
  LinearMap.mem_ker.mp (h.ker ▸ LinearMap.mem_range_self _ _)

theorem weighted (h : Relation S U φ) (hp : Positive σ S) (i : ↥U) :
    σ i.val.1 * weight φ i ≠ 0 ∧ σ i.val.1 * weight φ i ∈ group σ φ := by
  classical
  let := h.finite.fintype
  refine ⟨mul_ne_zero (hp _ (h.sites _ i.property)).ne' (h.support i),mem_group.mpr ?_⟩
  refine ⟨Pi.single i (1:ℤ),?_⟩
  rw [projected_sum]
  simp [cells,Pi.single_apply]

theorem Relation.neg (h : Relation S U φ) : Relation S U (-φ) := by
  exact ⟨h.sites,h.card,h.distinct,neg_ne_zero.mpr h.proper,
    by rw [h.ker]; ext; simp,fun i => neg_ne_zero.mpr (h.support i)⟩

theorem projected_lt (h : Relation S U φ) (hi : Included σ A B S)
    {x : ℝ} (hx : x ∈ group σ φ) (ha : x < projected φ A) :
    x < projected φ B := by
  classical
  let := h.finite.fintype
  obtain ⟨j,rfl⟩ := mem_group.mp hx
  let v := cells σ U j
  let r := weight φ
  have hn : Nonempty (↥U) := by
    by_contra! hh
    exact h.proper (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero]; rfl)
  have hr : 0 < φ r := by
    rw [projected_sum]
    exact Finset.sum_pos (fun i _ => mul_self_pos.mpr (h.support i)) Finset.univ_nonempty
  have hp : 0 < φ (offsetTable U A) - φ v := sub_pos.mpr ha
  let k := (φ (offsetTable U A) - φ v) / φ r
  have hk : 0 < k := div_pos hp hr
  have hb : k • r - offsetTable U A + v ∈ LinearMap.range (affineTable U) := by
    rw [h.ker,LinearMap.mem_ker,map_add,map_sub,map_smul,smul_eq_mul,
      show k=(φ (offsetTable U A)-φ v)/φ r from rfl,div_mul_cancel₀ _ hr.ne']
    ring
  obtain ⟨s,hs⟩ := hb
  obtain ⟨y,hy⟩ := hi s
  have h₀ (i : ↥U) : level A s i.val.1 - v i = k*r i := by
    change affineTable U s i + offsetTable U A i - v i = _
    rw [hs,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₁ (i : ↥U) (hr' : r i < 0) : level B y i.val.1 < v i := by
    have hh := hy i.val.1 (h.sites _ i.property) (j i)
    exact lt_of_not_ge (mt hh.mpr (not_le_of_gt (sub_neg.mp
      ((h₀ i).symm ▸ mul_neg_of_pos_of_neg hk hr' : level A s i.val.1 - v i < 0))))
  have h₂ (i : ↥U) (hr' : 0 < r i) : v i ≤ level B y i.val.1 := by
    have hh := hy i.val.1 (h.sites _ i.property) (j i)
    exact hh.mp (sub_pos.mp
      ((h₀ i).symm ▸ mul_pos hk hr' : 0 < level A s i.val.1 - v i)).le
  have hn' : ∃ i, r i < 0 := by
    by_contra! hh
    have hu : affineTable U (fun _ => 1) = fun _ => 1 := by
      ext i
      change bary i.val.1 ⬝ᵥ (fun _ => (1:ℝ)) = 1
      simp [bary,dotProduct,Fin.sum_univ_succ]
    have hh' := affine_zero h (fun _ => 1)
    rw [hu,projected_sum] at hh'
    exact (Finset.sum_pos (s := Finset.univ) (f := fun i =>
      (1:ℝ)*weight φ i) (fun i _ => mul_pos zero_lt_one
        ((hh i).lt_of_ne (h.support i).symm)) Finset.univ_nonempty).ne' hh'
  have h₃ : 0 < φ (affineTable U y + offsetTable U B - v) := by
    rw [projected_sum]
    change 0 < ∑ i : ↥U, (level B y i.val.1 - v i)*r i
    obtain ⟨i,hi'⟩ := hn'
    refine Finset.sum_pos' (fun a _ => ?_)
      ⟨i,Finset.mem_univ _,mul_pos_of_neg_of_neg (sub_neg.mpr (h₁ i hi')) hi'⟩
    rcases (h.support a).lt_or_gt with hneg|hpos
    · exact (mul_pos_of_neg_of_neg (sub_neg.mpr (h₁ a hneg)) hneg).le
    exact mul_nonneg (sub_nonneg.mpr (h₂ a hpos)) hpos.le
  rw [map_sub,map_add,affine_zero h,zero_add,sub_pos] at h₃
  exact h₃

theorem projected_gt (h : Relation S U φ) (hi : Included σ A B S)
    {x : ℝ} (hx : x ∈ group σ φ) (ha : projected φ A < x) :
    projected φ B < x := by
  have hn : -x ∈ group σ (-φ) := by
    obtain ⟨j,rfl⟩ := mem_group.mp hx
    exact mem_group.mpr ⟨j,rfl⟩
  exact neg_lt_neg_iff.mp (projected_lt h.neg hi hn (neg_lt_neg ha))

theorem criterion_of_included (hi : Included σ A B S) (hj : Included σ B A S) :
    criterion σ S A B := fun _ _ h _ hx =>
  ⟨⟨projected_lt h hi hx,projected_lt h hj hx⟩,⟨projected_gt h hi hx,projected_gt h hj hx⟩⟩

theorem fixed_iff (hf : S.Finite) (hp : Positive σ S)
    (hg : Signal D a b A) (hh : Signal E a c B) :
    Book σ D E S a b c ↔ criterion σ S A B :=
  ⟨fun h => criterion_of_included (h.both.1.included hg hh) (h.both.2.included hh hg),
    fun h => book_from_inclusions hf hp hg hh (included_of_criterion hf hp h)
      (included_of_criterion hf hp h.symm)⟩

end Gravity.Plane.Grid.Circuit
end

/-!
A discrete threshold is identified as a singleton. Open cells
on either side are distinguished from it and from one another.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

variable {Γ : AddSubgroup ℝ} {x y p : ℝ}

theorem agrees.pin (h : agrees Γ x y) (hx : x ∈ Γ) : y = x := by
  obtain ⟨hl,hr⟩ := h x hx
  exact le_antisymm (not_lt.mp (mt hl.mpr (lt_irrefl _))) (not_lt.mp (mt hr.mpr (lt_irrefl _)))

theorem agrees.fixed (h : agrees Γ x y) (hd : Dense (Γ : Set ℝ)) : x = y := by
  rcases lt_trichotomy x y with h₁|h₁|h₁
  · obtain ⟨z,hz,hx,hy⟩ := hd.exists_between h₁
    exact (hx.not_ge ((h z hz).1.mpr hy).le).elim
  · exact h₁
  obtain ⟨z,hz,hy,hx⟩ := hd.exists_between h₁
  exact (hy.not_ge ((h z hz).1.mp hx).le).elim

def inGap (p x y : ℝ) :=
  ∃ k : ℤ, (k:ℝ)*p < x ∧ x < ((k:ℝ)+1)*p ∧
    (k:ℝ)*p < y ∧ y < ((k:ℝ)+1)*p

theorem agrees_cyclic (hp : 0 < p) :
    agrees (AddSubgroup.zmultiples p) x y ↔
      (x ∈ AddSubgroup.zmultiples p ∧ x = y) ∨ inGap p x y := by
  have hm (k : ℤ) : (k:ℝ)*p ∈ AddSubgroup.zmultiples p :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨k,by rw [zsmul_eq_mul]⟩
  constructor
  · intro h
    by_cases hz : x ∈ AddSubgroup.zmultiples p
    · exact Or.inl ⟨hz,(h.pin hz).symm⟩
    right
    let k := ⌊x / p⌋
    have hl : (k:ℝ)*p < x := lt_of_le_of_ne ((le_div_iff₀ hp).mp (Int.floor_le _))
      (fun he => hz (he ▸ hm k))
    have hr : x < ((k:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    have hu : ((k:ℝ)+1)*p ∈ AddSubgroup.zmultiples p := by simpa using hm (k+1)
    exact ⟨k,hl,hr,(h _ (hm k)).1.mp hl,(h _ hu).2.mp hr⟩
  rintro (⟨_,rfl⟩|⟨k,hx,hx',hy,hy'⟩) s hs
  · exact ⟨Iff.rfl,Iff.rfl⟩
  obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
  rw [zsmul_eq_mul]
  rcases le_or_gt j k with hj|hj
  · have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k by exact_mod_cast hj) hp.le
    exact ⟨iff_of_true (hh.trans_lt hx) (hh.trans_lt hy),
      iff_of_false (hh.trans_lt hx).not_gt (hh.trans_lt hy).not_gt⟩
  have hh := mul_le_mul_of_nonneg_right (show (k:ℝ)+1 ≤ j by exact_mod_cast (show k+1 ≤ j by omega)) hp.le
  exact ⟨iff_of_false (hx'.trans_le hh).not_gt (hy'.trans_le hh).not_gt,
    iff_of_true (hx'.trans_le hh) (hy'.trans_le hh)⟩

theorem Relation.dichotomy (h : Relation S U φ) (hp : Positive σ S) :
    Dense (group σ φ : Set ℝ) ∨ ∃ p > (0:ℝ), group σ φ = AddSubgroup.zmultiples p := by
  rcases (group σ φ).dense_or_isCyclic with hd|hd
  · exact Or.inl hd
  right
  obtain ⟨p,hp'⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp hd
  rcases lt_trichotomy p 0 with hn|hn|hn
  · exact ⟨-p,neg_pos.mpr hn,by rw [AddSubgroup.zmultiples_neg,hp']⟩
  · have hi : Nonempty (↥U) := by
      by_contra! hh
      exact h.proper (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero]; rfl)
    obtain ⟨i⟩ := hi
    obtain ⟨hne,hw⟩ := weighted h hp i
    rw [← hp',hn] at hw
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    exact (hne (by rw [← hk,smul_zero])).elim
  exact ⟨p,hn,hp'.symm⟩

theorem agrees.dense_iff (hd : Dense (Γ : Set ℝ)) : agrees Γ x y ↔ x = y := by
  refine ⟨fun h => h.fixed hd,?_⟩
  rintro rfl _ _
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem mesh_rule (h : Relation S U φ) (hp : Positive σ S) :
    agrees (group σ φ) x y ↔
      (Dense (group σ φ : Set ℝ) ∧ x = y) ∨
      ∃ p > (0:ℝ), group σ φ = AddSubgroup.zmultiples p ∧
        ((x ∈ AddSubgroup.zmultiples p ∧ x = y) ∨ inGap p x y) := by
  constructor
  · intro hu
    rcases h.dichotomy hp with hd|⟨p,hd,he⟩
    · exact Or.inl ⟨hd,hu.fixed hd⟩
    exact Or.inr ⟨p,hd,he,(agrees_cyclic hd).mp (he ▸ hu)⟩
  rintro (⟨hd,he⟩|⟨p,hd,he,hp'⟩)
  · exact (agrees.dense_iff hd).mpr he
  rw [he]
  exact (agrees_cyclic hd).mpr hp'

end Gravity.Plane.Grid.Circuit
end

/-!
A finite stencil generates either a discrete pitch or a dense
group. One irrational ratio exactly detects the latter case.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

def scale (σ : Pitch) (φ : Coeff U) (i : ↥U) := σ i.val.1 * weight φ i

theorem coord_sum [Fintype (↥U)] (σ : Pitch) (φ : Coeff U) (j : ↥U → ℤ) :
    φ (cells σ U j) = ∑ i, (j i:ℝ)*scale σ φ i := by
  rw [projected_sum]
  simp [scale,cells,mul_assoc]

theorem density_ratio (h : Relation S U φ) (hp : Positive σ S) (i : ↥U) :
    Dense (group σ φ : Set ℝ) ↔ ∃ j, Irrational (scale σ φ j / scale σ φ i) := by
  classical
  constructor
  · intro hd
    by_contra! hr
    let := h.finite.fintype
    have hu (j : ↥U) : ∃ n : ℤ, n ≠ 0 ∧ ∃ m : ℤ,
        (n:ℝ)*scale σ φ j = (m:ℝ)*scale σ φ i := by
      have hv := hr j
      rw [irrational_iff_ne_rational] at hv
      push Not at hv
      obtain ⟨m,n,hn,he⟩ := hv
      rw [div_eq_div_iff (show scale σ φ i ≠ 0 from (weighted h hp i).1) (show (n:ℝ) ≠ 0 by exact_mod_cast hn)] at he
      exact ⟨n,hn,m,by rw [mul_comm]; exact he⟩
    choose n hn m hm using hu
    let N := ∏ j, n j
    have hN : (N:ℝ) ≠ 0 := by
      exact_mod_cast (show N ≠ 0 from Finset.prod_ne_zero_iff.mpr (fun j _ => hn j))
    let g := scale σ φ i / N
    have hz (j : ↥U) : scale σ φ j ∈ AddSubgroup.zmultiples g := by
      obtain ⟨k,hk⟩ := (show n j ∣ N from Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m j*k,?_⟩
      rw [zsmul_eq_mul,Int.cast_mul,show g=scale σ φ i/N from rfl,← mul_div_assoc,
        div_eq_iff hN]
      rw [hk,Int.cast_mul]
      linear_combination -(k:ℝ)*hm j
    have hle : (group σ φ : Set ℝ) ⊆ AddSubgroup.zmultiples g := by
      intro x hx
      obtain ⟨j,rfl⟩ := mem_group.mp hx
      rw [coord_sum]
      exact AddSubgroup.sum_mem _ (fun k _ => by
        rw [← zsmul_eq_mul]
        exact AddSubgroup.zsmul_mem _ (hz k) (j k))
    have hcyc := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mpr ⟨g,rfl⟩
    exact (AddSubgroup.dense_iff_not_isAddCyclic.mp (hd.mono hle)) hcyc
  rintro ⟨j,hj⟩
  refine (dense_addSubgroupClosure_pair_iff.mpr hj).mono ?_
  rw [SetLike.coe_subset_coe,AddSubgroup.closure_le,pair_subset_iff]
  exact ⟨(weighted h hp j).2,(weighted h hp i).2⟩

def fine (σ : Pitch) (S : Set StationPoint) :=
  ∃ (U : Set Shot) (φ : Coeff U), Relation S U φ ∧ Dense (group σ φ : Set ℝ)

theorem fine_iff (hp : Positive σ S) :
    fine σ S ↔ ∃ (W : Set Shot) (ψ : Coeff W), Relation S W ψ ∧
      ∃ i j, Irrational (scale σ ψ j / scale σ ψ i) := by
  constructor
  · rintro ⟨W,ψ,h,hd⟩
    have hi : Nonempty (↥W) := by
      by_contra! hh
      exact h.proper (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero]; rfl)
    obtain ⟨i⟩ := hi
    exact ⟨W,ψ,h,i,(density_ratio h hp i).mp hd⟩
  rintro ⟨W,ψ,h,i,hj⟩
  exact ⟨W,ψ,h,(density_ratio h hp i).mpr hj⟩

end Gravity.Plane.Grid.Circuit
end

/-!
A receiver chart adapted to any free set of rows. The
positive pitches are absorbed into the affine coordinates. A
mixed row sees its exact offset even for an infinite station set.
-/
noncomputable section
namespace Gravity.Plane.Grid.Frame
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

abbrev DualRow (ι : Type*) := (ι → ℝ) →ₗ[ℝ] ℝ
variable {ι : Type*} {p : ι → StationPoint} {K L : DualRow ι} {i : ι}
    {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide} {S : Set StationPoint}
    {β σ : Pitch} {z x y : StationPoint} {s : Level}

def row (σ : Pitch) (z : StationPoint) (s : Level) := (bary z ⬝ᵥ s)/σ z
def off (σ : Pitch) (A : Mat 2) (z : StationPoint) := residue A z / σ z

def load (σ : Pitch) (p : ι → StationPoint) : Level →ₗ[ℝ] (ι → ℝ) where
  toFun s i := row σ (p i) s
  map_add' s t := by ext; simp [row,dotProduct_add,add_div]
  map_smul' t s := by ext; simp [row,dotProduct_smul,mul_div_assoc]

def offset (σ : Pitch) (p : ι → StationPoint) (A : Mat 2) (i : ι) := off σ A (p i)

def shift (σ : Pitch) (p : ι → StationPoint) (x : StationPoint)
    (L : DualRow ι) (A : Mat 2) := off σ A x - L (offset σ p A)

structure Free (σ : Pitch) (S : Set StationPoint) (p : ι → StationPoint) : Prop where
  inside : ∀ i, p i ∈ S
  onto : Function.Surjective (load σ p)

def Represents (σ : Pitch) (p : ι → StationPoint) (x : StationPoint)
    (L : DualRow ι) := ∀ s, row σ x s = L (load σ p s)

def Spanning (σ : Pitch) (S : Set StationPoint) (p : ι → StationPoint) :=
  ∀ x ∈ S, ∃ L, Represents σ p x L

def Mixed (L : DualRow ι) := ∃ v : ι → ℤ, Irrational (L (fun i => (v i:ℝ)))

theorem level_scale (σ : Pitch) (A : Mat 2) (s : Level) (z : StationPoint) :
    level A s z / σ z = row σ z s + off σ A z := add_div _ _ _

theorem unit_box {ι : Type*} [Fintype ι] (L : DualRow ι) :
    ∃ b : ℝ, (∀ v : ι → ℝ, (∀ i, v i ∈ Ico (0:ℝ) 1) → L v ≤ b) ∧
    ∀ x < b, ∃ v : ι → ℝ, (∀ i, v i ∈ Ico (0:ℝ) 1) ∧ x < L v := by
  let V := {v : ι → ℝ | ∀ i, v i ∈ Ico (0:ℝ) 1}
  have hv : V.Nonempty := ⟨0,fun _ => ⟨le_rfl,zero_lt_one⟩⟩
  have he : V ⊆ Icc (0 : ι → ℝ) 1 :=
    fun _ h => ⟨fun i => (h i).1,fun i => (h i).2.le⟩
  have hb : BddAbove (L '' V) :=
    ((isCompact_Icc.image L.continuous_of_finiteDimensional).bddAbove).mono (image_mono he)
  refine ⟨sSup (L '' V),fun v h => le_csSup hb ⟨v,h,rfl⟩,fun x hx => ?_⟩
  obtain ⟨_,⟨v,hv',rfl⟩,ht⟩ := exists_lt_of_lt_csSup (hv.image L) hx
  exact ⟨v,hv',ht⟩

theorem unit_shift {u v : ℝ} {k : ℤ} (h : ∀ j : ℤ, (j:ℝ) ≤ u ↔ (j:ℝ) ≤ v)
    (hu : u - k ∈ Ico (0:ℝ) 1) : v - k ∈ Ico (0:ℝ) 1 := by
  have hl := (h k).mp (sub_nonneg.mp hu.1)
  have hr := (h (k+1)).not.mp (not_le_of_gt (by push_cast; linarith [hu.2]))
  exact ⟨sub_nonneg.mpr hl,by push_cast at hr; linarith⟩

theorem scaled_inclusion (h : Included σ A B S) (hp : Positive σ S) (s : Level) :
    ∃ t : Level, ∀ z ∈ S, ∀ j : ℤ,
      ((j:ℝ) ≤ row σ z s + off σ A z ↔ (j:ℝ) ≤ row σ z t + off σ B z) := by
  obtain ⟨t,ht⟩ := h s
  refine ⟨t,fun z hz j => ?_⟩
  rw [← level_scale,← level_scale,le_div_iff₀ (hp z hz),le_div_iff₀ (hp z hz)]
  exact ht z hz j

set_option maxHeartbeats 420000 in
theorem Free.upper [Fintype ι] (hf : Free σ S p) (hp : Positive σ S)
    (h : Included σ A B S) (hx : x ∈ S) (hl : Represents σ p x L) (hi : Mixed L) :
    shift σ p x L A ≤ shift σ p x L B := by
  obtain ⟨v,hv⟩ := hi
  let w := fun i => (v i:ℝ)
  obtain ⟨m,hu,hd⟩ := unit_box L
  by_contra! hne
  obtain ⟨i,j,h₁,h₂⟩ := between_multiples (r := L w) (s := (1:ℝ)) (by simpa using hv)
    (add_lt_add_right hne m)
  obtain ⟨u,ht,h₃⟩ := hd ((i:ℝ) - (j:ℝ)*L w - shift σ p x L A) (by linarith)
  obtain ⟨s,hs⟩ := hf.onto (u + (j:ℝ) • w - offset σ p A)
  obtain ⟨t,hh⟩ := scaled_inclusion h hp s
  have ht' : ∀ k, (load σ p t + offset σ p B - (j:ℝ) • w) k ∈ Ico (0:ℝ) 1 := by
    intro k
    rw [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show w k = (v k:ℝ) from rfl,← Int.cast_mul]
    apply unit_shift (hh _ (hf.inside k))
    change load σ p s k + offset σ p A k - _ ∈ _
    rw [hs,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_mul,
      sub_add_cancel,show w k = (v k:ℝ) from rfl,add_sub_cancel_right]
    exact ht k
  have h₄ := hu _ ht'
  rw [map_sub,map_add,map_smul,smul_eq_mul] at h₄
  have h₅ : (i:ℝ) ≤ row σ x s + off σ A x := by
    rw [hl s,hs,map_sub,map_add,map_smul,smul_eq_mul]
    unfold shift at h₃
    linarith
  have h₆ := (hh _ hx i).mp h₅
  rw [hl t] at h₆
  unfold shift at h₁
  linarith

theorem Free.exact_row [Fintype ι] (hf : Free σ S p) (hp : Positive σ S)
    (h : Included σ A B S) (h' : Included σ B A S)
    (hx : x ∈ S) (hl : Represents σ p x L) (hi : Mixed L) :
    shift σ p x L A = shift σ p x L B :=
  le_antisymm (hf.upper hp h hx hl hi) (hf.upper hp h' hx hl hi)

end Gravity.Plane.Grid.Frame
end

/-!
Two nonbasis rows of a 2-dimensional affine screen use
overlapping sets of basis elements. This is the rank-three step.
-/
noncomputable section
namespace Gravity.Plane.Grid.Frame
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {ι : Type*} {p : ι → StationPoint} {K L : DualRow ι} {i : ι}
    {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide} {S : Set StationPoint}
    {β σ : Pitch} {z x y : StationPoint} {s : Level}

open scoped Classical in
def atom (i : ι) : ι → ℝ := Pi.single i 1

open scoped Classical in
theorem expansion [Fintype ι] (L : DualRow ι) (v : ι → ℝ) :
    L v = ∑ i, v i * L (atom i) := by
  have he := congrArg L ((Pi.basisFun ℝ ι).sum_repr v)
  simpa only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,Pi.basisFun_apply,atom] using he.symm

theorem collinear_row (hx : σ x ≠ 0) (_hy : σ y ≠ 0)
    (h : ∀ s, row σ x s = c * row σ y s) : x = y := by
  have h₀ := h (fun _ => 1)
  have h₁ := h ![0,1,0]
  have h₂ := h ![0,0,1]
  simp [row,bary,dotProduct,Fin.sum_univ_succ] at h₀ h₁ h₂
  ext i
  fin_cases i
  · change x 0 = y 0
    apply (div_left_inj₀ hx).mp
    rw [h₁]
    simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using congrArg (· * y 0) h₀.symm
  change x 1 = y 1
  apply (div_left_inj₀ hx).mp
  rw [h₂]
  simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using congrArg (· * y 1) h₀.symm

open scoped Classical in
def used [Fintype ι] (L : DualRow ι) := Finset.univ.filter (fun i => L (atom i) ≠ 0)

theorem mem_used [Fintype ι] (L : DualRow ι) (i : ι) : i ∈ used L ↔ L (atom i) ≠ 0 := by
  simp [used]

theorem Represents.two [Fintype ι] (hl : Represents σ p x L)
    (hp : Positive σ S) (hx : x ∈ S) (hs : ∀ i, p i ∈ S)
    (hn : x ∉ range p) : 2 ≤ (used L).card := by
  classical
  by_contra! h
  by_cases hu : (used L).Nonempty
  · obtain ⟨i,hi⟩ := hu
    have hc : ∀ s, row σ x s = L (atom i) * row σ (p i) s := by
      intro s
      rw [hl s,expansion,Finset.sum_eq_single i,mul_comm]
      · rfl
      · intro j _ hj
        have h₁ : j ∉ used L := fun hj' => hj
          (Finset.card_le_one.mp (show (used L).card ≤ 1 by omega) j hj' i hi)
        rw [mem_used,not_not] at h₁
        rw [h₁,mul_zero]
      exact fun he => (he (Finset.mem_univ _)).elim
    exact hn ⟨i,(collinear_row (hp _ hx).ne' (hp _ (hs i)).ne' hc).symm⟩
  have hc := hl (fun _ => 1)
  rw [expansion,Finset.sum_eq_zero (fun i _ => ?_)] at hc
  · have hh := (hp _ hx).ne'
    simp [row,bary,dotProduct,Fin.sum_univ_succ,hh] at hc
  have hi : L (atom i) = 0 := not_not.mp fun h₁ => hu ⟨i,(mem_used L i).mpr h₁⟩
  simp [hi]

theorem Free.overlap [Fintype ι] (hf : Free σ S p) (hp : Positive σ S)
    (hx : x ∈ S) (hy : y ∈ S) (hl : Represents σ p x L)
    (hk : Represents σ p y K) (hn : x ∉ range p) (hm : y ∉ range p) :
    ∃ i, L (atom i) ≠ 0 ∧ K (atom i) ≠ 0 := by
  classical
  have h₀ := LinearMap.finrank_le_finrank_of_surjective hf.onto
  simp only [finrank_pi,Level,Fintype.card_fin] at h₀
  have h₁ := hl.two hp hx hf.inside hn
  have h₂ := hk.two hp hy hf.inside hm
  by_contra! he
  have hd : Disjoint (used L) (used K) :=
    Finset.disjoint_left.mpr fun i hi hu =>
      (mem_used K i).mp hu (he i ((mem_used L i).mp hi))
  have hh := Finset.card_le_univ (used L ∪ used K)
  rw [Finset.card_union_of_disjoint hd] at hh
  omega

end Gravity.Plane.Grid.Frame
end

/-!
One mixed row suffices. If a second row is rational in the
original chart, exchanging a shared entry makes the second row
mixed in the new chart. The first row has already been measured.
-/
noncomputable section
namespace Gravity.Plane.Grid.Frame
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {ι : Type*} {p : ι → StationPoint} {K L : DualRow ι} {i : ι}
    {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide} {S : Set StationPoint}
    {β σ : Pitch} {z x y : StationPoint} {s : Level}

open scoped Classical in
def exchange (p : ι → StationPoint) (i : ι) (x : StationPoint) := Function.update p i x

def transfer (i : ι) (L K : DualRow ι) : DualRow ι :=
  K - (K (atom i)/L (atom i)) • (L - LinearMap.proj i)

theorem transfer_apply (i : ι) (L K : DualRow ι) (v : ι → ℝ) :
    transfer i L K v = K v - (K (atom i)/L (atom i))*(L v-v i) := rfl

theorem transfer_at (K : DualRow ι) (hl : L (atom i) ≠ 0) :
    transfer i L K (atom i) = K (atom i)/L (atom i) := by
  classical
  rw [transfer_apply,show atom i i = (1:ℝ) by simp [atom]]
  field_simp
  ring

theorem transfer_update (K : DualRow ι) (hl : L (atom i) ≠ 0) (v : ι → ℝ) :
    transfer i L K (v + (L v - v i) • atom i) = K v := by
  rw [map_add,map_smul,smul_eq_mul,transfer_at K hl,transfer_apply]
  ring

theorem exchange_load (hl : Represents σ p x L) (i : ι) (s : Level) :
    load σ (exchange p i x) s =
      load σ p s + (L (load σ p s) - load σ p s i) • atom i := by
  classical
  ext j
  by_cases hj : j = i
  · subst j
    simp [load,exchange,atom]
    exact hl s
  simp [load,exchange,atom,hj]

theorem Free.exchange (hf : Free σ S p) (hx : x ∈ S)
    (hl : Represents σ p x L) (hi : L (atom i) ≠ 0) :
    Free σ S (Frame.exchange p i x) := by
  classical
  constructor
  · intro j
    by_cases hj : j = i
    · simpa [Frame.exchange,hj] using hx
    simpa [Frame.exchange,hj] using hf.inside j
  intro v
  let d := (v i - L v) / L (atom i)
  obtain ⟨s,hs⟩ := hf.onto (v + d • atom i)
  refine ⟨s,?_⟩
  rw [exchange_load hl,hs,map_add,map_smul,smul_eq_mul]
  have hv : L v + d*L (atom i) = v i := by
    unfold d
    rw [div_mul_cancel₀ _ hi]; ring
  rw [hv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show atom i i = (1:ℝ) by simp [atom],
    mul_one,show v i - (v i + d) = -d by ring,neg_smul,add_neg_cancel_right]

theorem Represents.transfer (hl : Represents σ p x L) (hk : Represents σ p y K)
    (hi : L (atom i) ≠ 0) :
    Represents σ (exchange p i x) y (Frame.transfer i L K) := by
  intro s
  rw [exchange_load hl,hk s,transfer_update K hi]

theorem exchange_offset (σ : Pitch) (p : ι → StationPoint) (x : StationPoint)
    (i : ι) (L : DualRow ι) (A : Mat 2) :
    offset σ (exchange p i x) A =
      offset σ p A + (L (offset σ p A)-offset σ p A i) • atom i +
        shift σ p x L A • atom i := by
  classical
  ext j
  by_cases hj : j = i
  · subst j
    simp [offset,exchange,shift,atom]
  simp [offset,exchange,atom,hj]

theorem exchange_shift (he : shift σ p x L A = shift σ p x L B) (hi : L (atom i) ≠ 0)
    (y : StationPoint) (K : DualRow ι) :
    shift σ (exchange p i x) y (transfer i L K) A =
      shift σ (exchange p i x) y (transfer i L K) B ↔
      shift σ p y K A = shift σ p y K B := by
  unfold shift
  rw [exchange_offset σ p x i L A,exchange_offset σ p x i L B,he,map_add,
    transfer_update K hi,map_add,transfer_update K hi]
  constructor <;> intro ha <;> linarith

theorem transfer_mixed (hL : Mixed L) (hk : K (atom i) ≠ 0) (hl : L (atom i) ≠ 0) :
    Mixed K ∨ Mixed (transfer i L K) := by
  classical
  by_contra! h
  have hr {N : DualRow ι} (hN : ¬Mixed N) (v : ι → ℤ) :
      ∃ q : ℚ, (q:ℝ) = N (fun j => (v j:ℝ)) := by
    by_contra hn
    exact hN ⟨v,hn⟩
  obtain ⟨a,ha⟩ := hr h.2 (Pi.single i (1:ℤ))
  have hm : (fun j => ((Pi.single i (1:ℤ) : ι → ℤ) j:ℝ)) = atom i := by
    ext j
    simp [atom,Pi.single_apply]
  rw [hm,transfer_at _ hl] at ha
  have hn : a ≠ 0 := by
    intro he
    rw [he,Rat.cast_zero] at ha
    exact div_ne_zero hk hl ha.symm
  obtain ⟨v,hv⟩ := hL
  obtain ⟨u,hu⟩ := hr h.1 v
  exact h.2 ⟨v,by rw [transfer_apply,← hu,← ha]
                  exact ((hv.sub_intCast (v i)).ratCast_mul hn).ratCast_sub u⟩

theorem Free.transport [Fintype ι] (hf : Free σ S p) (hp : Positive σ S)
    (h : Included σ A B S) (h' : Included σ B A S)
    (hx : x ∈ S) (hl : Represents σ p x L) (hi : Mixed L)
    (hy : y ∈ S) (hk : Represents σ p y K) :
    shift σ p y K A = shift σ p y K B := by
  have he := hf.exact_row hp h h' hx hl hi
  have h₀ {w : StationPoint} {M : DualRow ι} (hw : Represents σ p w M) (_hmem : w ∈ range p)
      (v : ι → ℝ) : ∀ i, p i = w → M v = v i := by
    intro j hj
    obtain ⟨s,rfl⟩ := hf.onto v
    rw [← hw s]
    change _ = row σ (p j) s
    rw [hj]
  have hn : x ∉ range p := by
    rintro ⟨i,rfl⟩
    obtain ⟨v,hv⟩ := hi
    rw [h₀ hl ⟨i,rfl⟩ _ i rfl] at hv
    exact hv.ne_int (v i) rfl
  by_cases hm : y ∈ range p
  · obtain ⟨i,rfl⟩ := hm
    simp only [shift,h₀ hk ⟨i,rfl⟩ _ i rfl,offset,sub_self]
  obtain ⟨i,hl',hk'⟩ := hf.overlap hp hx hy hl hk hn hm
  rcases transfer_mixed hi hk' hl' with hm'|hm'
  · exact hf.exact_row hp h h' hy hk hm'
  exact (exchange_shift he hl' y K).mp
    ((hf.exchange hx hl hl').exact_row hp h h' hy (hl.transfer hk hl') hm')

end Gravity.Plane.Grid.Frame
end

/-!
Complete a free set to a spanning set. No restriction on the
size of the original set of stations is needed.
-/
noncomputable section
namespace Gravity.Plane.Grid.Frame
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {ι : Type} {p : ι → StationPoint} {K L : DualRow ι} {i : ι}
    {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide} {S : Set StationPoint}
    {β σ : Pitch} {z x y : StationPoint} {s : Level}

def functional (σ : Pitch) (z : StationPoint) : Level →ₗ[ℝ] ℝ where
  toFun := row σ z
  map_add' s t := by simp [row,dotProduct_add,add_div]
  map_smul' t s := by simp [row,dotProduct_smul,mul_div_assoc]

def enlarge (p : ι → StationPoint) (y : StationPoint) : Option ι → StationPoint
  | none => y
  | some i => p i

def forget (L : DualRow ι) : DualRow (Option ι) where
  toFun v := L (fun i => v (some i))
  map_add' s t := by exact L.map_add (fun i => s (some i)) (fun i => t (some i))
  map_smul' t s := L.map_smul t (fun i => s (some i))

theorem Mixed.forget (h : Mixed L) : Mixed (Frame.forget L) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨fun i => Option.elim i 0 v,hv⟩

theorem Represents.forget (h : Represents σ p x L) (y : StationPoint) :
    Represents σ (enlarge p y) x (Frame.forget L) := fun s => h s

theorem Free.outside (hf : Free σ S p) (h : ∀ L, ¬Represents σ p y L) :
    ∃ s, load σ p s = 0 ∧ row σ y s ≠ 0 := by
  by_contra! hh
  have he : LinearMap.ker (load σ p) ≤ LinearMap.ker (functional σ y) :=
    fun s hs => hh s (LinearMap.mem_ker.mp hs)
  let L := LinearMap.liftOfSurjective hf.onto ⟨functional σ y,he⟩
  apply h L
  intro s
  exact (LinearMap.equivOfSurjective_apply hf.onto (m := s) he).symm

theorem Free.enlarge (hf : Free σ S p) (hy : y ∈ S) (h : ∀ L, ¬Represents σ p y L) :
    Free σ S (Frame.enlarge p y) := by
  obtain ⟨s,hs,h₀⟩ := hf.outside h
  constructor
  · intro j
    cases j with
    | none => exact hy
    | some i => exact hf.inside i
  intro v
  obtain ⟨t,ht⟩ := hf.onto (fun i => v (some i))
  let a := (v none - row σ y t)/row σ y s
  refine ⟨t + a • s,?_⟩
  ext i
  cases i with
  | none =>
    change functional σ y (t + a • s) = _
    rw [map_add,map_smul,smul_eq_mul]
    change row σ y t + a*row σ y s = _
    rw [show a = (v none - row σ y t)/row σ y s from rfl,div_mul_cancel₀ _ h₀,add_sub_cancel]
  | some i =>
    change load σ p (t + a • s) i = _
    rw [map_add,map_smul,hs,smul_zero,add_zero,ht]

theorem Free.all_exact [Fintype ι] (hf : Free σ S p) (hp : Positive σ S)
    (h : Included σ A B S) (h' : Included σ B A S)
    (hx : x ∈ S) (hl : Represents σ p x L) (hi : Mixed L) :
    VanishesModuloAffine S (A-B) := by
  suffices hh : ∀ (k : ℕ) {α : Type} [Fintype α] {p : α → StationPoint} {L : DualRow α},
      3 < Fintype.card α + k → Free σ S p → Represents σ p x L → Mixed L →
      VanishesModuloAffine S (A-B) from hh 4 (by omega) hf hl hi
  intro k
  induction k with
  | zero =>
    intro α _ p L hk hf'
    have h₀ := LinearMap.finrank_le_finrank_of_surjective hf'.onto
    simp only [finrank_pi,Level,Fintype.card_fin] at h₀
    omega
  | succ k ih =>
    intro α _ p L hk hf' hl' hi'
    by_cases hs : Spanning σ S p
    · obtain ⟨s,hs'⟩ := hf'.onto (offset σ p A - offset σ p B)
      refine ⟨-2*s 0,![A 0 0 - B 0 0 - 2*s 1 + 2*s 0,
        A 1 1 - B 1 1 - 2*s 2 + 2*s 0],?_⟩
      intro y hy
      obtain ⟨K,hK⟩ := hs y hy
      have hu := hf'.transport hp h h' hx hl' hi' hy hK
      have hv : row σ y s = off σ A y - off σ B y := by
        rw [hK s,hs',map_sub]
        unfold shift at hu
        linarith
      rw [row,off,off,← sub_div,div_left_inj₀ (hp y hy).ne'] at hv
      unfold residue at hv
      rw [sub_mulVec,dotProduct_sub]
      simp [bary,dotProduct,Fin.sum_univ_succ] at hv ⊢
      linarith
    unfold Spanning at hs
    push Not at hs
    obtain ⟨y,hy,h₀⟩ := hs
    exact ih (by simp only [Fintype.card_option]; omega)
      (hf'.enlarge hy h₀) (hl'.forget y) hi'.forget

end Gravity.Plane.Grid.Frame
end

/-!
An arbitrary single dense relation upgrades the entire catalogue,
including stations outside the detected relation. Only the witnessing
relation is required to be finite.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

open Gravity.Plane.Grid.Frame

theorem measure_atom (φ : Coeff U) (i : ↥U) : φ (atom i) = weight φ i := by
  classical
  unfold weight
  congr 1
  ext j
  by_cases hj : j = i <;> simp [atom,hj]

abbrev Others (i : ↥U) := {j : ↥U // j ≠ i}

def basis (i : ↥U) : Others i → StationPoint := fun j => j.val.val.1

open scoped Classical in
def stretch (σ : Pitch) (i : ↥U) : (Others i → ℝ) →ₗ[ℝ] (↥U → ℝ) where
  toFun v j := if h : j ≠ i then σ j.val.1 * v ⟨j,h⟩ else 0
  map_add' v w := by ext j; by_cases h : j = i <;> simp [h,mul_add]
  map_smul' t v := by ext j; by_cases h : j = i <;> simp [h,mul_left_comm]

def ratio (σ : Pitch) (φ : Coeff U) (i : ↥U) : DualRow (Others i) :=
  (-(scale σ φ i)⁻¹) • (φ.comp (stretch σ i))

theorem Relation.free (e : Relation S U φ) (hp : Positive σ S) (i : ↥U) :
    Free σ S (basis i) := by
  classical
  refine ⟨fun j => e.sites _ j.val.property,?_⟩
  intro v
  let w := stretch σ i v
  let r := φ w / weight φ i
  have hr : w - r • atom i ∈ LinearMap.range (affineTable U) := by
    rw [e.ker,LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,measure_atom]
    change φ w - (φ w / weight φ i) * weight φ i = 0
    rw [div_mul_cancel₀ _ (e.support i),sub_self]
  obtain ⟨s,hs⟩ := hr
  refine ⟨s,?_⟩
  ext j
  change affineTable U s j.val / σ j.val.val.1 = v j
  rw [hs,Pi.sub_apply,Pi.smul_apply,show atom i j.val = 0 by simp [atom,j.property],smul_zero,
    sub_zero]
  have hv : w j.val = σ j.val.val.1 * v j := by simp [w,stretch,j.property]
  rw [hv,mul_div_cancel_left₀ _ (hp _ (e.sites _ j.val.property)).ne']

theorem Relation.represents (e : Relation S U φ) (hp : Positive σ S) (i : ↥U) :
    Represents σ (basis i) i.val.1 (ratio σ φ i) := by
  classical
  intro s
  have he : affineTable U s = stretch σ i (load σ (basis i) s) +
      (affineTable U s i) • atom i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [stretch,atom]
    have hn := (hp _ (e.sites _ j.property)).ne'
    simp [stretch,atom,hj,load,basis,Frame.row,mul_div_cancel₀ _ hn,affineTable]
  have hz := affine_zero e s
  rw [he,map_add,map_smul,smul_eq_mul,measure_atom] at hz
  change φ (stretch σ i (load σ (basis i) s)) + affineTable U s i * weight φ i = 0 at hz
  change affineTable U s i / σ i.val.1 =
    -(σ i.val.1 * weight φ i)⁻¹ * φ (stretch σ i (load σ (basis i) s))
  have hi := e.support i
  have hσ := (hp _ (e.sites _ i.property)).ne'
  field_simp
  linarith

theorem Relation.mixed (e : Relation S U φ) (hp : Positive σ S)
    (hd : Dense (group σ φ : Set ℝ)) (i : ↥U) : Mixed (ratio σ φ i) := by
  classical
  obtain ⟨j,hj⟩ := (density_ratio e hp i).mp hd
  have hne : j ≠ i := by
    rintro rfl
    rw [div_self (show scale σ φ j ≠ 0 from (weighted e hp j).1)] at hj
    exact hj.ne_int 1 (by norm_num)
  let k : Others i := ⟨j,hne⟩
  let v : Others i → ℤ := Pi.single k 1
  let w : Others i → ℝ := fun a => (v a:ℝ)
  have he : stretch σ i w = σ j.val.1 • atom j := by
    ext a
    by_cases ha : a = i
    · subst a
      simp [stretch,atom,hne.symm]
    have hm : (⟨a,ha⟩ : Others i) = k ↔ a = j :=
      ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    by_cases hb : a = j
    · subst a; simp [stretch,atom,w,v,ha,k]
    simp [stretch,atom,w,v,ha,Pi.single_apply,hm,hb]
  have hv : ratio σ φ i w = -(scale σ φ j / scale σ φ i) := by
    change -(scale σ φ i)⁻¹ * φ (stretch σ i w) = _
    rw [he,map_smul,smul_eq_mul,measure_atom]
    rw [div_eq_inv_mul,neg_mul]
    rfl
  exact ⟨v,by change Irrational (ratio σ φ i w); rw [hv]; exact hj.neg⟩

theorem fine.gap (h : fine σ S) (hp : Positive σ S)
    (ha : Included σ A B S) (hb : Included σ B A S) :
    VanishesModuloAffine S (A-B) := by
  classical
  obtain ⟨W,ψ,he,hd⟩ := h
  have hi : Nonempty (↥W) := by
    by_contra! hh
    exact he.proper (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero]; rfl)
  let := he.finite.fintype
  obtain ⟨i⟩ := hi
  exact (he.free hp i).all_exact hp ha hb (he.sites _ i.property)
    (he.represents hp i) (he.mixed hp hd i)

theorem fine.exact (h : fine σ S) (hp : Positive σ S)
    (hg : Signal D a b A) (hh : Signal E a c B) :
    (Book σ D E S a b c ↔ Catalogue D E S a b c) ∧
    ((Attained σ D E S a b c ∧ Attained σ E D S a c b) ↔ Catalogue D E S a b c) := by
  have hi : (Attained σ D E S a b c ∧ Attained σ E D S a c b) →
      Catalogue D E S a b c := fun hx =>
    hg.catalogue hh (h.gap hp (hx.1.included hg hh) (hx.2.included hh hg))
  exact ⟨⟨fun hb => hi hb.both,exact_book σ⟩,⟨hi,fun hr => (exact_book σ hr).both⟩⟩

end Gravity.Plane.Grid.Circuit
end

/-!
A second use of the exchange argument. Probes nonzero on the identity span every affine defect whenever at least one such probe is present.
-/
noncomputable section
namespace Gravity.Plane.Grid.Frame
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {ι : Type*} {p : ι → StationPoint} {K L : DualRow ι} {i : ι}
    {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide} {S : Set StationPoint}
    {β σ : Pitch} {z x y : StationPoint} {s : Level}

def offLinear (σ : Pitch) (x : StationPoint) : Mat 2 →ₗ[ℝ] ℝ :=
  (σ x)⁻¹ • residueLinear x

def probe (σ : Pitch) (p : ι → StationPoint) (x : StationPoint) (L : DualRow ι) :
    Mat 2 →ₗ[ℝ] ℝ :=
  offLinear σ x - L.comp (LinearMap.pi fun i => offLinear σ (p i))

theorem off_apply (σ : Pitch) (x : StationPoint) (A : Mat 2) :
    offLinear σ x A = off σ A x := (div_eq_inv_mul _ _).symm

theorem probe_apply (σ : Pitch) (p : ι → StationPoint) (x : StationPoint) (L : DualRow ι)
    (A : Mat 2) : probe σ p x L A = shift σ p x L A := by
  change offLinear σ x A - L (fun i => offLinear σ (p i) A) = _
  simp only [off_apply]; rfl

theorem Free.cut [Fintype ι] (hf : Free σ S p) (hp : Positive σ S)
    (hx : x ∈ S) (hl : Represents σ p x L) : ∃ m : ℝ, ∀ {A B : Mat 2},
    Included σ A B S → ∀ i : ℤ, probe σ p x L B+m < i → i < probe σ p x L A+m → False := by
  obtain ⟨m,hu,hd⟩ := unit_box L
  refine ⟨m,?_⟩
  intro A B h i h₁ h₂
  rw [probe_apply,shift] at h₁ h₂
  obtain ⟨u,ht,h₃⟩ := hd ((i:ℝ) - (off σ A x - L (offset σ p A))) (by linarith)
  obtain ⟨s,hs⟩ := hf.onto (u - offset σ p A)
  obtain ⟨t,hh⟩ := scaled_inclusion h hp s
  have ht' : ∀ k, (load σ p t + offset σ p B) k ∈ Ico (0:ℝ) 1 := by
    intro k
    have hu' := unit_shift (hh _ (hf.inside k)) (k := 0)
    simp only [Int.cast_zero,sub_zero] at hu'
    apply hu'
    change load σ p s k + offset σ p A k ∈ _
    rw [hs,Pi.sub_apply,sub_add_cancel]
    exact ht k
  have h₄ := hu _ ht'
  rw [map_add] at h₄
  have h₅ : (i:ℝ) ≤ row σ x s + off σ A x := by rw [hl s,hs,map_sub]; linarith
  have h₆ := (hh _ hx i).mp h₅
  rw [hl t] at h₆
  linarith

theorem Free.hidden (hf : Free σ S p) (hx : x ∈ S) (hl : Represents σ p x L)
    (hv : M ∈ invisible S) : probe σ p x L M = 0 := by
  obtain ⟨k,v,hv⟩ := hv
  let s : Level := ![-k/2,(M 0 0 - v 0 - k)/2,(M 1 1 - v 1 - k)/2]
  have hr : ∀ y ∈ S, off σ M y = row σ y s := by
    intro y hy
    unfold off residue row
    rw [hv y hy]
    congr 1
    simp [bary,s,dotProduct,Fin.sum_univ_succ]
    ring
  have ho : offset σ p M = load σ p s := funext fun i => hr _ (hf.inside i)
  rw [probe_apply,shift,hr _ hx,ho,hl s,sub_self]

theorem Free.vanish (hf : Free σ S p) (hp : Positive σ S) (hs : Spanning σ S p)
    (he : ∀ x ∈ S, ∀ L, Represents σ p x L → probe σ p x L M = 0) :
    M ∈ invisible S := by
  obtain ⟨s,hs'⟩ := hf.onto (offset σ p M)
  refine ⟨-2*s 0,![M 0 0 - 2*s 1 + 2*s 0,M 1 1 - 2*s 2 + 2*s 0],?_⟩
  intro y hy
  obtain ⟨K,hK⟩ := hs y hy
  have hu := he _ hy _ hK
  rw [probe_apply,shift,sub_eq_zero,← hs',← hK s,off,row,div_left_inj₀ (hp y hy).ne'] at hu
  unfold residue at hu
  simp [bary,dotProduct,Fin.sum_univ_succ] at hu ⊢
  linarith

theorem frame_exists (σ : Pitch) (S : Set StationPoint) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → StationPoint), Free σ S p ∧ Spanning σ S p := by
  let P := ∃ (ι : Type) (_ : Fintype ι) (p : ι → StationPoint), Free σ S p ∧ Spanning σ S p
  suffices hh : ∀ (k : ℕ) {α : Type} [Fintype α] {p : α → StationPoint},
      3 < Fintype.card α + k → Free σ S p → P by
    exact hh 4 (p := fun _ : Fin 0 => 0) (by omega)
      ⟨fun i => Fin.elim0 i,fun v => ⟨0,Subsingleton.elim _ _⟩⟩
  intro k
  induction k with
  | zero =>
    intro α _ p hk hf
    have h₀ := LinearMap.finrank_le_finrank_of_surjective hf.onto
    simp only [finrank_pi,Level,Fintype.card_fin] at h₀
    omega
  | succ k ih =>
    intro α _ p hk hf
    by_cases hs : Spanning σ S p
    · exact ⟨α,inferInstance,p,hf,hs⟩
    unfold Spanning at hs
    push Not at hs
    obtain ⟨y,hy,h₀⟩ := hs
    exact ih (by simp only [Fintype.card_option]; omega) (hf.enlarge hy h₀)

theorem exchange_probe (K : DualRow ι) (hl : L (atom i) ≠ 0) (M : Mat 2) :
    probe σ (exchange p i x) y (transfer i L K) M =
      probe σ p y K M - probe σ p x L M * (K (atom i)/L (atom i)) := by
  simp only [probe_apply]
  rw [shift,exchange_offset σ p x i L M,map_add,transfer_update K hl,map_smul,smul_eq_mul,
    transfer_at K hl]
  simp only [shift]
  ring

theorem Free.propagate [Fintype ι] (hf : Free σ S p) (hp : Positive σ S)
    (hx : x ∈ S) (hl : Represents σ p x L) (hi : probe σ p x L 1 ≠ 0)
    (h : ∀ {p : ι → StationPoint}, Free σ S p → ∀ y ∈ S, ∀ K, Represents σ p y K →
      probe σ p y K 1 ≠ 0 → probe σ p y K M = 0)
    (hy : y ∈ S) (hk : Represents σ p y K) : probe σ p y K M = 0 := by
  have he := h hf _ hx _ hl hi
  have h₀ {w : StationPoint} {N : DualRow ι} (hw : Represents σ p w N) (hm : w ∈ range p)
      (A : Mat 2) : probe σ p w N A = 0 := by
    obtain ⟨i,rfl⟩ := hm
    obtain ⟨s,hs⟩ := hf.onto (offset σ p A)
    rw [probe_apply,shift,← hs,← hw s]
    change _ - load σ p s i = 0
    rw [hs]
    exact sub_self _
  have hn : x ∉ range p := fun hm => hi (h₀ hl hm 1)
  by_cases hm : y ∈ range p
  · exact h₀ hk hm M
  by_cases hv : probe σ p y K 1 = 0
  · obtain ⟨i,hl',hk'⟩ := hf.overlap hp hx hy hl hk hn hm
    have h' := h (hf.exchange hx hl hl') _ hy _ (hl.transfer hk hl') (by
      rw [exchange_probe K hl',hv,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hi (div_ne_zero hk' hl')))
    rwa [exchange_probe K hl',he,zero_mul,sub_zero] at h'
  exact h hf _ hy _ hk hv

theorem detect (hp : Positive σ S) (hs : ¬ Cocircular S)
    (h : ∀ {ι : Type} [Fintype ι] {p : ι → StationPoint}, Free σ S p → ∀ y ∈ S, ∀ K,
      Represents σ p y K → probe σ p y K 1 ≠ 0 → probe σ p y K M = 0) :
    M ∈ invisible S := by
  obtain ⟨ι,hi,p,hf,hsp⟩ := frame_exists σ S
  let := hi
  have he : ¬ ∀ x ∈ S, ∀ L, Represents σ p x L → probe σ p x L 1 = 0 :=
    fun ht => hs ((cocircular_iff S).mpr (hf.vanish hp hsp ht))
  push Not at he
  obtain ⟨x,hx,L,hl,hr⟩ := he
  exact hf.vanish hp hsp (fun y hy K hk => hf.propagate hp hx hl hr h hy hk)

end Gravity.Plane.Grid.Frame
end

/-!
Synchronization samples each nonzero radial channel exactly along a sequence, even with no irrational coefficients.
-/
noncomputable section
namespace Gravity.Plane.Grid.Frame
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {ι : Type*} {p : ι → StationPoint} {K L : DualRow ι} {i : ι}
    {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide} {S : Set StationPoint}
    {β σ : Pitch} {z x y : StationPoint} {s : Level}

theorem integer_hits_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi a))
    (ht : Tendsto (fun b => (b-a)*f b) (𝓝[>] a) (𝓝 d)) (h : 0 < d) :
    ∃ᶠ b in 𝓝[>] a, ∃ i : ℤ, f b = (i:ℝ) := by
  intro hn
  obtain ⟨r,hr,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  obtain ⟨y,hy,hy'⟩ := exists_between (show a < r from hr)
  obtain ⟨i,hi⟩ := exists_int_gt (f y)
  have he := (time_right a).mul_const (i:ℝ)
  rw [zero_mul] at he
  have hm := he.eventually_lt ht h
  obtain ⟨x,hx,hx'⟩ := (hm.and
    (show ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a y from
      mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨y,hy,Subset.rfl⟩)).exists
  have hix := (mul_lt_mul_iff_right₀ (sub_pos.mpr hx'.1)).mp hx
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hx'.2.le
    (hf.mono (show Icc x y ⊆ Ioi a from fun t h' => hx'.1.trans_le h'.1))
    (show (i:ℝ) ∈ Icc (f y) (f x) from ⟨hi.le,hix.le⟩)
  exact hq (show z ∈ Ioo a r from ⟨hx'.1.trans_le hz.1,hz.2.trans_lt hy'⟩) ⟨i,hz'⟩

theorem integer_hits {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi a))
    (ht : Tendsto (fun b => (b-a)*f b) (𝓝[>] a) (𝓝 d)) (h : d ≠ 0) :
    ∃ᶠ b in 𝓝[>] a, ∃ i : ℤ, f b = (i:ℝ) := by
  rcases h.lt_or_gt with hn|hn
  · have hh := integer_hits_pos hf.neg (d := -d) (by simpa only [Pi.neg_apply,mul_neg] using ht.neg)
      (neg_pos.mpr hn)
    refine hh.mono ?_
    rintro b ⟨i,hi⟩
    exact ⟨-i,by rw [Int.cast_neg,← hi]; simp⟩
  exact integer_hits_pos hf ht hn

theorem midpoint_hits (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (Q : Mat 2 →ₗ[ℝ] ℝ) (hq : Q 1 ≠ 0) (m : ℝ) :
    ∃ᶠ b in 𝓝[>] a, ∃ i : ℤ, (Q (G b)+m + (Q (H b)+m))/2 = (i:ℝ) := by
  have hc := Q.continuous_of_finiteDimensional
  apply integer_hits (f := fun b => (Q (G b)+m + (Q (H b)+m))/2) _
    (d := Q 1) _ hq
  · exact (((hc.comp_continuousOn hg.1).add continuousOn_const).add
      ((hc.comp_continuousOn hh.1).add continuousOn_const)).div_const _
  have ht := ((scaled_test hg Q m).add (scaled_test hh Q m)).div_const (2:ℝ)
  rw [show (Q 1+Q 1)/2=Q 1 by ring] at ht
  exact ht.congr (fun _ => by ring)

theorem Free.crossing [Fintype ι] (hf : Free σ S p) (hp : Positive σ S)
    (hx : x ∈ S) (hl : Represents σ p x L) (hn : probe σ p x L 1 ≠ 0)
    (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hb : ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b) :
    ∃ᶠ b in 𝓝[>] a, probe σ p x L (G b) = probe σ p x L (H b) := by
  obtain ⟨m,hu⟩ := hf.cut hp hx hl
  have hc := (midpoint_hits hg hh _ hn m).and_eventually (hb.and (hg.2.2.and hh.2.2))
  refine hc.mono ?_
  rintro b ⟨⟨i,hi⟩,hw,ha,hd⟩
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)] at hi
  by_contra he
  rcases lt_or_gt_of_ne he with h₁|h₁
  · exact hu (hw.both.2.included hd ha) i (by linarith) (by linarith)
  exact hu (hw.both.1.included ha hd) i (by linarith) (by linarith)

end Gravity.Plane.Grid.Frame
end

/-!
Recover an invisible subspace one channel at a time. This also handles a time-dependent choice of stations, including disjoint dense observation calendars.
-/
noncomputable section
namespace Gravity.Plane.Grid.Moment
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Gravity.Plane.Grid.Frame
open scoped Matrix.Norms.Operator Topology ContDiff

abbrev Test := Mat 2 →ₗ[ℝ] ℝ
variable {a b d : ℝ} {M N A B : Mat 2} {D E G H X Y : Tide} {n : ℕ}
    {L : Test} {S : Set StationPoint} {T : Set ℝ} {σ : Pitch}

def Observes (D E : Tide) (L : Test) (a : ℝ) : Prop :=
  ∀ G H, SignalCurve D a G → SignalCurve E a H → ∃ᶠ b in 𝓝[>] a, L (G b) = L (H b)

def Channel (D E : Tide) (S : Set StationPoint) (L : Test) : Prop :=
  (∀ M ∈ invisible S, L M = 0) ∧ Dense {a | Observes D E L a}

/-- Different probes may match at different phases and different
positive durations. There is no common sequence in this hypothesis. -/
def Complete (D E : Tide) (S : Set StationPoint) : Prop :=
  ∀ M : Mat 2, (∀ L, Channel D E S L → L M = 0) → M ∈ invisible S

theorem crossing_complete (ht : Dense T) (hp : Positive σ S) (hs : ¬ Cocircular S)
    (h : ∀ a ∈ T, ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b) :
    Complete D E S := by
  intro M hm
  refine detect hp hs ?_
  intro ι _ p hf x hx L hl hn
  apply hm
  refine ⟨fun _ h' => hf.hidden hx hl h',ht.mono ?_⟩
  intro a ha G H hg hh
  exact hf.crossing hp hx hl hn hg hh (h _ ha)

theorem exact_complete (ht : Dense T)
    (h : ∀ a ∈ T, ∃ᶠ b in 𝓝[>] a, Catalogue D E S a b b) :
    Complete D E S := by
  intro M hm
  by_contra hn
  obtain ⟨L,hl,hr⟩ := dual_separate hn
  have he : Channel D E S L := by
    refine ⟨hr,ht.mono ?_⟩
    intro a ha G H hg hh
    refine ((h a ha).and_eventually (hg.2.2.and hh.2.2)).mono ?_
    rintro b ⟨hb,h₁,h₂⟩
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hr _ (h₁.gap h₂ hb.shared))
  exact one_ne_zero (hl.symm.trans (hm _ he))

theorem fine_complete (ht : Dense T) (hp : Positive σ S) (hf : Circuit.fine σ S)
    (h : ∀ a ∈ T, ∃ᶠ b in 𝓝[>] a, Book σ D E S a b b)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E)
    (hu : ∀ t, (E t).IsSymm) : Complete D E S := by
  apply exact_complete ht
  intro a ha
  obtain ⟨G,hg⟩ := signal_curve hd hs a
  obtain ⟨H,hh⟩ := signal_curve he hu a
  exact ((h a ha).and_eventually (hg.2.2.and hh.2.2)).mono fun b hb =>
    (hf.exact hp hb.2.1 hb.2.2).1.mp hb.1

theorem moment (h : ∃ᶠ b in 𝓝[>] a, L (G b) = L (H b))
    (hl : ∀ M ∈ invisible S, L M = 0) (hx : Near a (invisible S) X)
    (hy : Lead a n (normalized a G-normalized a H-X) (d • M)) (hd : d ≠ 0) : L M = 0 := by
  have ht := (L.continuous_of_finiteDimensional.tendsto _).comp hy
  have hh : L (d • M) = (0:ℝ) := by
    apply tendsto_nhds_unique_of_frequently_eq ht tendsto_const_nhds
    refine (h.and_eventually (hx.filter_mono nhdsWithin_le_nhds)).mono ?_
    rintro b ⟨hb,hb'⟩
    simp [Function.comp_apply,normalized,map_smul,hb,hl _ hb']
  rw [map_smul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hd

theorem Complete.extend (h : Complete D E S) (hc : Continuous X)
    (hr : ∀ L, (∀ M ∈ invisible S, L M = 0) → ∀ a, Observes D E L a → L (X a) = 0) (t : ℝ) :
    X t ∈ invisible S := by
  apply h
  intro L hl
  have he := isClosed_eq (L.continuous_of_finiteDimensional.comp hc)
    (continuous_const (y := (0:ℝ)))
  exact he.closure_subset_iff.mpr (show {a | Observes D E L a} ⊆ {a | L (X a) = 0}
    from fun a ha => hr L hl.1 a ha) (hl.2 t)

end Gravity.Plane.Grid.Moment
end

/-!
The first, second and third matrix moments are recovered successively. Cubic recovery is needed only on the open mismatch locus.
-/
noncomputable section
namespace Gravity.Plane.Grid.Moment
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Gravity.Plane.Grid.Frame
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b d : ℝ} {M N A B : Mat 2} {D E G H X Y : Tide} {n : ℕ}
    {L : Test} {S : Set StationPoint} {T : Set ℝ} {σ : Pitch}

theorem Complete.linear (h : Complete D E S) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (hu : ∀ t, (E t).IsSymm) (a : ℝ) :
    D a - E a ∈ invisible S := by
  apply h.extend (X := D-E) (hd.sub he) _ a
  intro L hl b hb
  obtain ⟨G,hg⟩ := Seventh.rich hd hs b
  obtain ⟨H,hh⟩ := Seventh.rich he hu b
  obtain ⟨J,hj,_,hj₁,_,_⟩ := hg.2.2
  obtain ⟨V,hv,_,hv₁,_,_⟩ := hh.2.2
  have hp := hj₁.sub hv₁
  rw [hj.eq_of_nhds,hv.eq_of_nhds,← smul_sub] at hp
  exact moment (hb _ _ hg.1 hh.1) hl (X := 0) (n := 2)
    (Eventually.of_forall fun _ => (invisible S).zero_mem)
    (by rw [sub_zero]; exact hp) (by norm_num : (-(1/3):ℝ) ≠ 0)

theorem Complete.quadratic (h : Complete D E S) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (hu : ∀ t, (E t).IsSymm)
    (hn : ∀ a, D a - E a ∈ invisible S) (a : ℝ) :
    D a * D a - E a * E a ∈ invisible S := by
  refine h.extend (X := D*D-E*E) ((hd.mul hd).sub (he.mul he)) ?_ a
  intro L hl b hb
  obtain ⟨G,hg⟩ := Seventh.rich hd hs b
  obtain ⟨H,hh⟩ := Seventh.rich he hu b
  obtain ⟨J,hj,hc,_,hj₂,_⟩ := hg.2.2
  obtain ⟨V,hv,hd',_,hv₂,_⟩ := hh.2.2
  have hi : Near b (invisible S) (J-V) := by
    filter_upwards [hj,hv] with t hp hq
    simpa only [Pi.sub_apply,hp,hq] using hn t
  have hp := hj₂.compare hv₂
  rw [hj.eq_of_nhds,hv.eq_of_nhds] at hp
  exact moment (hb _ _ hg.1 hh.1) hl (first_near hc hd' hi) hp (by norm_num)

theorem Complete.cubic (h : Complete D E S) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (hu : ∀ t, (E t).IsSymm) (hr : Seventh.Resolving S)
    (hn : ∀ a, D a - E a ∈ invisible S) (hm : ∀ a, D a * D a - E a * E a ∈ invisible S)
    (a : ℝ) : D a * D a * D a - E a * E a * E a ∈ invisible S := by
  refine h.extend (X := D*D*D-E*E*E) (((hd.mul hd).mul hd).sub ((he.mul he).mul he)) ?_ a
  intro L hl b hb
  by_cases hne : D b = E b
  · simp [hne]
  have hv : Near b scalar (D+E) := by
    filter_upwards [(isClosed_eq hd he).isOpen_compl.mem_nhds hne] with c hc
    exact (hr.data (hs c) (hu c) hc (hn c) (hm c)).2.2
  obtain ⟨G,hg⟩ := Seventh.rich hd hs b
  obtain ⟨H,hh⟩ := Seventh.rich he hu b
  obtain ⟨Z,hz,hz'⟩ := third_moment hg hh (Eventually.of_forall hn) hv
  exact moment (hb _ _ hg.1 hh.1) hl hz hz' (by norm_num)

theorem Complete.vacuum (h : Complete D E S) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (hu : ∀ t, (E t).IsSymm) (hr : HarmonicSites S)
    (ht : ∀ t, (D t).trace = (E t).trace) : D = E := by
  funext a
  exact sub_eq_zero.mp (hr _ ((hs a).sub (hu a)) (by rw [trace_sub,ht,sub_self])
    (h.linear hd hs he hu a))

theorem Complete.resolving (h : Complete D E S) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (hu : ∀ t, (E t).IsSymm) (hr : Seventh.Resolving S) : D = E := by
  have hn := h.linear hd hs he hu
  have hm := h.quadratic hd hs he hu hn
  obtain ⟨L,hl⟩ := radial_exists (fun hv => hr.2.1 ((cocircular_iff _).mpr hv))
  funext a
  by_contra heq
  obtain ⟨ht,hδ,hp⟩ := hr.data (hs a) (hu a) heq (hn a) (hm a)
  have hc := hl.2 _ (h.cubic hd hs he hu hr hn hm a)
  rw [exposed hl (hn a) hp] at hc
  exact (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht hδ)) (by norm_num)) hc

theorem quadratic_resolves (h : QuadraticSites S) : Seventh.Resolving S := by
  have hh (M : Mat 2) (hs : M.IsSymm) (hv : VanishesModuloAffine S M) : M = 0 := by
    obtain ⟨k,v,hv⟩ := hv
    exact (h _ _ _ hs hv).1
  refine ⟨fun M hm _ => hh M hm,fun hc => ?_,fun M hm hv _ => hh M hm hv⟩
  exact one_ne_zero (hh 1 (by exact transpose_one) ((cocircular_iff S).mp hc))

end Gravity.Plane.Grid.Moment
end

/-!
Only one anchor contrast with an irrational coefficient is needed, regardless of the total number of rows.
-/
noncomputable section
namespace Gravity.Plane.Grid.Frame
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {ι : Type*} {p : ι → StationPoint} {K L : DualRow ι} {i : ι}
    {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide} {S : Set StationPoint}
    {β σ : Pitch} {z x y : StationPoint} {s : Level}

def anchorRow (σ : Pitch) (x : StationPoint) : DualRow (Fin 3) where
  toFun v := (bary x ⬝ᵥ fun j => v j * σ (anchors j)) / σ x
  map_add' v w := by simp [dotProduct,Fin.sum_univ_succ]; ring
  map_smul' t v := by simp [dotProduct,Fin.sum_univ_succ]; ring

theorem anchor_exact (hr : References S) (hp : Positive σ S) (hx : x ∈ S)
    (hi : ∃ v, Irrational ((bary x ⬝ᵥ margin σ v) / σ x))
    (h : Included σ A B S) (h' : Included σ B A S) : VanishesModuloAffine S (A-B) := by
  have he (s : Level) (j : Fin 3) : load σ anchors s j = s j / σ (anchors j) := by
    have hh := anchor_level 0 s j
    rw [level,anchor_zero,add_zero] at hh
    change (bary (anchors j) ⬝ᵥ s)/_ = _
    rw [hh]
  have hf : Free σ S anchors := by
    refine ⟨hr,fun v => ⟨fun i => v i * σ (anchors i),?_⟩⟩
    ext i
    rw [he,mul_div_cancel_right₀ _ (hp _ (hr i)).ne']
  have hl : Represents σ anchors x (anchorRow σ x) := by
    intro s
    have hv : (fun j => load σ anchors s j * σ (anchors j)) = s :=
      funext fun j => by rw [he,div_mul_cancel₀ _ (hp _ (hr j)).ne']
    change _ = (bary x ⬝ᵥ (fun j => load σ anchors s j * σ (anchors j))) / _
    rw [hv]
    rfl
  exact hf.all_exact hp h h' hx hl hi

end Gravity.Plane.Grid.Frame
end
