import Grail.Order.Calibration

/-!
# Recovering the two null directions on an observation sheet
-/

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Label := ℝ × ℝ
abbrev SheetMap (n : ℕ) := Station n → Label ≃ Label

def atLabel {n : ℕ} (x : FieldVec n) (p : Label) : Point n := co p.1 p.2 x

def onSheet {n : ℕ} (D : ℝ → Mat n) (x : FieldVec n) (p q : Label) : Prop :=
  Reach (g D) (atLabel x p) (atLabel x q)

def SheetMatch {n : ℕ} (D E : ℝ → Mat n) (T : SheetMap n) : Prop :=
  ∀ (x y : Station n) (p q : Label), Reach (g D) (atLabel x p) (atLabel y q) ↔
    Reach (g E) (atLabel x (T x p)) (atLabel y (T y q))

def ChartSegment {X : Type*} (R : X → X → Prop) (p q : X) : Prop :=
  ∃ (a b : ℝ) (f : ℝ → X), a ≤ b ∧ f a = p ∧ f b = q ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, R (f s) (f t) ↔ s ≤ t) ∧
    ∀ z, R p z → R z q → ∃ t ∈ Icc a b, f t = z

section
variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {p q : X}

theorem ChartSegment.map (h : ChartSegment R p q) (e : X ≃ Y)
    (he : ∀ p q, R p q ↔ S (e p) (e q)) :
    ChartSegment S (e p) (e q) := by
  obtain ⟨a,b,f,hab,rfl,rfl,hf,hs⟩ := h
  refine ⟨a,b,e ∘ f,hab,rfl,rfl,fun s h₁ t h₂ => (he _ _).symm.trans (hf s h₁ t h₂),?_⟩
  intro z hu hv
  obtain ⟨r,rfl⟩ := e.surjective z
  obtain ⟨t,ht,rfl⟩ := hs r ((he _ _).mpr hu) ((he _ _).mpr hv)
  exact ⟨t,ht,rfl⟩

theorem ChartSegment.rel (h : ChartSegment R p q) : R p q := by
  obtain ⟨a,b,f,hab,rfl,rfl,hf,_⟩ := h
  exact (hf a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)).mpr hab

theorem ChartSegment.chain (h : ChartSegment R p q)
    {x y : X} (hx : R p x) (hx' : R x q) (hy : R p y) (hy' : R y q) :
    R x y ∨ R y x := by
  obtain ⟨a,b,f,hab,rfl,rfl,hf,hs⟩ := h
  obtain ⟨s,h₁,rfl⟩ := hs x hx hx'
  obtain ⟨t,h₂,rfl⟩ := hs y hy hy'
  rw [hf s h₁ t h₂,hf t h₂ s h₁]
  exact le_total _ _

theorem ChartSegment.complete (h : ChartSegment R p q)
    (A : Set X) (hn : A.Nonempty) (hA : ∀ z ∈ A, R p z ∧ R z q) :
    ∃ x, R p x ∧ R x q ∧ (∀ z ∈ A, R z x) ∧
      ∀ y, R p y → R y q → (∀ z ∈ A, R z y) → R x y := by
  obtain ⟨a,b,f,hab,rfl,rfl,hf,hs⟩ := h
  let V := Icc a b ∩ f ⁻¹' A
  obtain ⟨z,hz⟩ := hn
  obtain ⟨r,hr,rfl⟩ := hs z (hA z hz).1 (hA z hz).2
  have hn : V.Nonempty := ⟨r,hr,hz⟩
  have hb : ∀ t ∈ V, t ≤ b := fun _ h => h.1.2
  have hL : BddAbove V := ⟨b,fun _ h => hb _ h⟩
  have hh : sSup V ∈ Icc a b :=
    ⟨hr.1.trans (le_csSup hL (show r ∈ V from ⟨hr,hz⟩)),csSup_le hn hb⟩
  refine ⟨f (sSup V),(hf a (left_mem_Icc.mpr hab) _ hh).mpr hh.1,
    (hf _ hh b (right_mem_Icc.mpr hab)).mpr hh.2,?_,?_⟩
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := hs y (hA _ hy).1 (hA _ hy).2
    exact (hf _ ht _ hh).mpr (le_csSup hL ⟨ht,hy⟩)
  · intro y hy hy' hy''
    obtain ⟨t,ht,rfl⟩ := hs y hy hy'
    exact (hf _ hh _ ht).mpr (csSup_le hn (fun z hz => (hf _ hz.1 _ ht).mp (hy'' _ hz.2)))

end

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {p q : Label}

theorem SheetMatch.symm (h : SheetMatch D E T) :
    SheetMatch E D (fun x => (T x).symm) := by
  intro x y p q
  simpa using (h x y ((T x).symm p) ((T y).symm q)).symm

theorem SheetMatch.segment (h : SheetMatch D E T) (x : Station n)
    (hp : ChartSegment (onSheet D x) p q) :
    ChartSegment (onSheet E x) (T x p) (T x q) :=
  hp.map (T x) (h x x)

theorem vertical_segment (D : ℝ → Mat n) (x : FieldVec n) (s : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    ChartSegment (onSheet D x) (s,a) (s,b) := by
  refine ⟨a,b,fun t => (s,t),hab,rfl,rfl,fun v _ w _ => vertical_iff_all D x s v w,?_⟩
  rintro ⟨t,v⟩ h₁ h₂
  have ht : s = t := le_antisymm (Reach.u_le h₁) (Reach.u_le h₂)
  subst t
  exact ⟨v,⟨(vertical_iff_all D x s _ _).mp h₁,(vertical_iff_all D x s _ _).mp h₂⟩,rfl⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {s t a b : ℝ} {p q : Label}

theorem zero_field (D : ℝ → Mat n) : GlobalField D (fun _ => 0) := by
  refine ⟨contDiff_const,fun t => ?_⟩
  simpa using hasDerivAt_const t (0 : FieldVec n)

theorem origin_product (D : ℝ → Mat n) (hu : p.1 ≤ q.1) (hv : p.2 ≤ q.2) :
    onSheet D 0 p q := by
  rcases hu.eq_or_lt with he|hl
  · exact reach_vertical D he rfl hv
  · refine reach_between (zero_field D) hl rfl rfl ?_
    simpa [offset,atLabel,co,trans_co] using hv

theorem origin_window (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ l h : ℝ, l < r ∧ r < h ∧ ∀ p q : Label, l < p.1 → q.1 < h →
      onSheet D 0 p q → p.2 ≤ q.2 := by
  obtain ⟨l,h,E,hr,he,ht,hf,hi⟩ := patch_model hd hs r
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  refine ⟨l,h,hr.1,hr.2,?_⟩
  rintro ⟨s,a⟩ ⟨t,b⟩ hu hv h₀
  have hm : s ≤ t := Reach.u_le h₀
  rcases hm.eq_or_lt with rfl|hl
  · exact (vertical_iff_all D _ _ _ _).mp h₀
  have hh : EqOn D E (Icc s t) := hi.mono (Icc_subset_Ioo hu hv)
  have hc : Reach (g E) (co s a 0) (co t b 0) := Reach.replace_on h₀ hh
  have hp := (reach_threshold he hb (zero_field E) hl rfl rfl a b).mp hc
  simpa using hp

theorem horizontal_segments (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ l h : ℝ, l < r ∧ r < h ∧ ∀ s t : ℝ, l < s → s ≤ t → t < h →
      ∀ a : ℝ, ChartSegment (onSheet D 0) (s,a) (t,a) := by
  obtain ⟨l,h,hl,hr,hi⟩ := origin_window hd hs r
  refine ⟨l,h,hl,hr,?_⟩
  intro s t h₁ hst h₂ a
  refine ⟨s,t,fun x => (x,a),hst,rfl,rfl,?_,?_⟩
  · exact fun _ _ _ _ => ⟨fun h => Reach.u_le h,fun hh => origin_product D hh le_rfl⟩
  · rintro ⟨u,b⟩ ha hb
    have hu : u ∈ Icc s t := ⟨Reach.u_le ha,Reach.u_le hb⟩
    have hv : a = b := le_antisymm (hi _ _ h₁ (hu.2.trans_lt h₂) ha)
      (hi _ _ (h₁.trans_le hu.1) h₂ hb)
    exact ⟨u,hu,congrArg (u,·) hv⟩

theorem origin_not_both_increase (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : ChartSegment (onSheet D 0) p q) (hu : p.1 < q.1) : q.2 ≤ p.2 := by
  by_contra! hv
  obtain ⟨l,h',hl,hr,hi⟩ := origin_window hd hs p.1
  obtain ⟨s,h₁,h₂⟩ := exists_between (lt_min hu hr)
  let x : Label := (p.1,q.2)
  let y : Label := (s,p.2)
  have hx : onSheet D 0 p x := origin_product D le_rfl hv.le
  have hx' : onSheet D 0 x q := origin_product D hu.le le_rfl
  have hy : onSheet D 0 p y := origin_product D h₁.le le_rfl
  have hy' : onSheet D 0 y q := origin_product D (lt_min_iff.mp h₂).1.le hv.le
  rcases h.chain hx hx' hy hy' with he|he
  · exact hv.not_ge (hi x y hl (lt_min_iff.mp h₂).2 he)
  · exact h₁.not_ge (Reach.u_le he)

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {p q : Point n}

private def stretch (n : ℕ) (c : ℝ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (p u) (c^2*p v) (c • trans p)
    map_add' := by intro x y; funext i; cases i <;> simp [co,trans,mul_add]
    map_smul' := by intro a x; funext i; cases i <;> simp [co,trans,mul_left_comm] }

private theorem stretch_apply (p : Point n) (c b : ℝ) :
    stretch n c p + co 0 b 0 = co (p u) (c^2*p v+b) (c • trans p) := by
  change co (p u) (c^2*p v) (c • trans p) + co 0 b 0 = _
  funext i
  cases i <;> simp [co]

theorem Reach.dilate (h : Reach (g D) p q) (c b : ℝ) :
    Reach (g D) (co (p u) (c^2*p v+b) (c • trans p))
      (co (q u) (c^2*q v+b) (c • trans q)) := by
  obtain ⟨a,r,Y,har,rfl,rfl,hY,ht⟩ := h
  let Z (t : ℝ) := stretch n c (Y t) + co 0 b 0
  have h₀ : ContDiff ℝ 1 (fun _ : ℝ => co 0 b (0 : FieldVec n)) := contDiff_const
  have hc : AbsolutelyContinuousOnInterval Z a r :=
    ((stretch n c).lipschitzWith.comp_absolutelyContinuousOnInterval hY).add
      h₀.contDiffOn.absolutelyContinuousOnInterval
  refine ⟨a,r,Z,har,stretch_apply _ _ _,stretch_apply _ _ _,hc,?_⟩
  filter_upwards [ht] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  refine ⟨stretch n c k,(((stretch n c).hasFDerivAt).comp_hasDerivAt t hk).add_const _,
    hv.1,?_,fun hu => mul_nonneg (sq_nonneg c) (hv.2.2 hu)⟩
  have he : pair (g D) (Z t) (stretch n c k) (stretch n c k) =
      c^2 * pair (g D) (Y t) k k := by
    change pair (g D) (stretch n c (Y t) + co 0 b 0)
      (co (k u) (c^2*k v) (c • trans k)) (co (k u) (c^2*k v) (c • trans k)) = _
    rw [stretch_apply]
    simp only [pair_formula,profile,co,trans_co,Matrix.mulVec_smul,dotProduct_smul,
      smul_dotProduct,smul_eq_mul]
    ring
  exact he.le.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hv.2.1)

theorem reach_translate (p q : Point n) (b : ℝ) :
    Reach (g D) p q ↔ Reach (g D) (co (p u) (p v+b) (trans p)) (co (q u) (q v+b) (trans q)) := by
  constructor
  · intro h
    simpa only [one_pow,one_mul,one_smul] using h.dilate 1 b
  · intro h
    have hh := h.dilate 1 (-b)
    simp only [one_pow,one_mul,one_smul,trans_co,co,add_neg_cancel_right] at hh
    rwa [co_trans,co_trans] at hh

theorem origin_saturate {s t v w : ℝ}
    (h : Reach (g D) (co s v 0) (co t w 0)) (hvw : w < v) (a b : ℝ) :
    Reach (g D) (co s a 0) (co t b 0) := by
  rcases le_or_gt a b with hab|hab
  · have hst : s ≤ t := h.u_le
    let P (r : ℝ) : Point n := co (s+(t-s)*r) (a+(b-a)*r) 0
    have hp : ContDiff ℝ 1 P := c1_co
      (contDiff_const.add (contDiff_const.mul contDiff_id))
      (contDiff_const.add (contDiff_const.mul contDiff_id)) contDiff_const
    have hr : Reach (g D) (P 0) (P 1) := by
      apply reach_of_curve zero_le_one hp
      intro r
      refine ⟨co (t-s) (b-a) 0,point_rate_iff.mpr ⟨?_,?_,hasDerivAt_const r (0 : FieldVec n)⟩,
        sub_nonneg.mpr hst,?_,fun _ => sub_nonneg.mpr hab⟩
      · change HasDerivAt (fun z : ℝ => s + (t-s)*z) (t-s) r
        exact (((hasDerivAt_id' r).const_mul (t-s)).const_add s).congr_deriv (mul_one _)
      · change HasDerivAt (fun z : ℝ => a + (b-a)*z) (b-a) r
        exact (((hasDerivAt_id' r).const_mul (b-a)).const_add a).congr_deriv (mul_one _)
      · simp only [P,pair_formula,profile,co,trans_co,zero_dotProduct]
        nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hab)]
    simpa [P] using hr
  · let c := Real.sqrt ((a-b)/(v-w))
    have hc : c^2 * (v-w) = a-b := by
      rw [show c^2 = (a-b)/(v-w) from Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le)
        (sub_nonneg.mpr hvw.le)),div_mul_cancel₀ _ (sub_pos.mpr hvw).ne']
    have hr := h.dilate c (a-c^2*v)
    simp only [co,trans_co,smul_zero] at hr
    rw [show c^2*v+(a-c^2*v) = a by ring,show c^2*w+(a-c^2*v) = b by linarith] at hr
    exact hr

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {s t a b : ℝ} {p q : Label}

theorem origin_lower (h : onSheet D 0 p q) (ha : a ≤ p.2) :
    onSheet D 0 (p.1,a) q := by
  rcases le_or_gt p.2 q.2 with he|he
  · exact origin_product D (Reach.u_le h) (ha.trans he)
  · exact origin_saturate h he _ _

theorem origin_not_decrease (h : ChartSegment (onSheet D 0) p q) : p.2 ≤ q.2 := by
  by_contra! hq
  let A : Set Label := {z | z.1 = p.1 ∧ p.2 ≤ z.2}
  have hA (z : Label) (hz : z ∈ A) : onSheet D 0 p z ∧ onSheet D 0 z q := by
    refine ⟨origin_product D hz.1.ge hz.2,?_⟩
    change Reach (g D) (co z.1 z.2 0) (co q.1 q.2 0)
    rw [hz.1]
    exact origin_saturate h.rel hq _ _
  obtain ⟨x,_,hx,hb,hl⟩ := h.complete A ⟨p,rfl,le_rfl⟩ hA
  let z : Label := (p.1,max p.2 x.2+1)
  have hz : z ∈ A := ⟨rfl,(le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hh : x.2 < z.2 := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  let y : Label := (x.1,x.2-1)
  have hs : ∀ a b, Reach (g D) (co p.1 a 0) (co x.1 b 0) :=
    origin_saturate (hb z hz) hh
  have hL : onSheet D 0 p y := hs _ _
  have hR : onSheet D 0 y q := origin_lower hx (sub_le_self _ zero_le_one)
  have hy : ∀ u ∈ A, onSheet D 0 u y := by
    intro u hu
    change Reach (g D) (co u.1 u.2 0) (co x.1 y.2 0)
    rw [hu.1]
    exact hs _ _
  have he : x.2 ≤ x.2-1 := (vertical_iff_all D 0 x.1 _ _).mp (hl y hL hR hy)
  linarith

theorem origin_axes (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (h : ChartSegment (onSheet D 0) p q) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ (p.1 = q.1 ∨ p.2 = q.2) := by
  have hu : p.1 ≤ q.1 := Reach.u_le h.rel
  have hv := origin_not_decrease h
  refine ⟨hu,hv,?_⟩
  exact hu.eq_or_lt.imp_right (fun hl => le_antisymm hv (origin_not_both_increase hd hs h hl))

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {s t : ℝ} {F : Label ≃ Label}

def PointAxis (p q : Label) : Prop := p.1 = q.1 ∨ p.2 = q.2
def Upright (F : Label ≃ Label) (s : ℝ) : Prop := ∀ a b, (F (s,a)).1 = (F (s,b)).1
def LevelLine (F : Label ≃ Label) (s : ℝ) : Prop := ∀ a b, (F (s,a)).2 = (F (s,b)).2

theorem PointAxis.symm {p q : Label} (h : PointAxis p q) : PointAxis q p :=
  h.imp Eq.symm Eq.symm

theorem PointAxis.comparable {p q : Label} (h : PointAxis p q) (D : ℝ → Mat n) :
    onSheet D 0 p q ∨ onSheet D 0 q p := by
  rcases h with hu|hv
  · exact (le_total p.2 q.2).imp (origin_product D hu.le) (origin_product D hu.ge)
  · exact (le_total p.1 q.1).imp (fun h => origin_product D h hv.le)
      (fun h => origin_product D h hv.ge)

theorem axes_exclusive (hu : Upright F s) (hv : LevelLine F s) : False := by
  have hh : F (s,0) = F (s,1) := Prod.ext (hu _ _) (hv _ _)
  exact zero_ne_one (congrArg Prod.snd (F.injective hh))

theorem axes_alternative (h : ∀ a b, PointAxis (F (s,a)) (F (s,b))) :
    Upright F s ∨ LevelLine F s := by
  by_cases hu : Upright F s
  · exact Or.inl hu
  right
  unfold Upright at hu
  push Not at hu
  obtain ⟨a,b,hab⟩ := hu
  have he := (h a b).resolve_left hab
  have ht (r : ℝ) : (F (s,r)).2 = (F (s,a)).2 := by
    rcases h r a with ha|ha
    · exact ((h r b).resolve_left (fun e => hab (ha.symm.trans e))).trans he.symm
    · exact ha
  exact fun v w => (ht v).trans (ht w).symm

theorem SheetMatch.vertical_axes (h : SheetMatch D E T)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (s : ℝ) :
    Upright (T (origin n)) s ∨ LevelLine (T (origin n)) s := by
  apply axes_alternative
  have hh (a b : ℝ) (hab : a ≤ b) : PointAxis (T (origin n) (s,a)) (T (origin n) (s,b)) :=
    (origin_axes he ht (h.segment (origin n) (vertical_segment D 0 s hab))).2.2
  intro a b
  rcases le_total a b with hl|hl
  · exact hh a b hl
  · exact (hh b a hl).symm

theorem SheetMatch.crossing (h : SheetMatch D E T) (hst : s < t)
    (hseg : ∀ a : ℝ, ChartSegment (onSheet D 0) (s,a) (t,a))
    (hw : ∀ a b : ℝ, onSheet D 0 (s,a) (t,b) → a ≤ b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (v : ℝ) :
    (Upright (T (origin n)) s ∧ Upright (T (origin n)) t ∧
        (T (origin n) (s,v)).2 = (T (origin n) (t,v)).2) ∨
    (LevelLine (T (origin n)) s ∧ LevelLine (T (origin n)) t ∧
        (T (origin n) (s,v)).1 = (T (origin n) (t,v)).1) := by
  let F := T (origin n)
  have hc : ∀ a b, onSheet D 0 a b ↔ onSheet E 0 (F a) (F b) := h (origin n) (origin n)
  have no (a b : ℝ) (hab : b < a) : ¬ PointAxis (F (s,a)) (F (t,b)) := by
    intro hx
    rcases hx.comparable E with h₁|h₁
    · exact hab.not_ge (hw a b ((hc _ _).mpr h₁))
    · exact hst.not_ge (Reach.u_le ((hc _ _).mpr h₁))
  have hl := no (v+1) v (by linarith)
  have hr := no v (v-1) (by linarith)
  have hs' := h.vertical_axes he ht s
  have ht' := h.vertical_axes he ht t
  rcases (origin_axes he ht (h.segment (origin n) (hseg v))).2.2 with hu|hv
  · exact Or.inr ⟨hs'.resolve_left (fun hn => hl (Or.inl ((hn _ _).trans hu))),
      ht'.resolve_left (fun hn => hr (Or.inl (hu.trans (hn _ _)))),hu⟩
  · exact Or.inl ⟨hs'.resolve_right (fun hn => hl (Or.inr ((hn _ _).trans hv))),
      ht'.resolve_right (fun hn => hr (Or.inr (hv.trans (hn _ _)))),hv⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {s t : ℝ} {F : Label ≃ Label}

def ParallelAxes (F : Label ≃ Label) (s t : ℝ) : Prop :=
  (Upright F s ∧ Upright F t ∧ ∀ v, (F (s,v)).2 = (F (t,v)).2) ∨
  (LevelLine F s ∧ LevelLine F t ∧ ∀ v, (F (s,v)).1 = (F (t,v)).1)

theorem ParallelAxes.symm (h : ParallelAxes F s t) : ParallelAxes F t s := by
  rcases h with ⟨hu,hv,he⟩|⟨hu,hv,he⟩
  · exact Or.inl ⟨hv,hu,fun v => (he v).symm⟩
  · exact Or.inr ⟨hv,hu,fun v => (he v).symm⟩

theorem SheetMatch.local_axes (h : SheetMatch D E T) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∀ᶠ s in 𝓝 r, ParallelAxes (T (origin n)) r s := by
  obtain ⟨l,u,hl,hr,hseg⟩ := horizontal_segments hd hs r
  obtain ⟨m,v,hm,hq,hw⟩ := origin_window hd hs r
  have hc : ∀ s ∈ Ioo l u ∩ Ioo m v, ∀ t ∈ Ioo l u ∩ Ioo m v, s < t →
      ParallelAxes (T (origin n)) s t := by
    intro s ha t hb hst
    have hh := h.crossing hst (hseg s t ha.1.1 hst.le hb.1.2)
      (fun a b => hw (s,a) (t,b) ha.2.1 hb.2.2) he ht
    rcases hh 0 with ⟨hu,hv,_⟩|⟨hu,hv,_⟩
    · exact Or.inl ⟨hu,hv,fun v => ((hh v).resolve_right (fun hn => axes_exclusive hu hn.1)).2.2⟩
    · exact Or.inr ⟨hu,hv,fun v => ((hh v).resolve_left (fun hn => axes_exclusive hn.1 hu)).2.2⟩
  have hr' : r ∈ Ioo l u ∩ Ioo m v := ⟨⟨hl,hr⟩,hm,hq⟩
  filter_upwards [inter_mem (Ioo_mem_nhds hl hr) (Ioo_mem_nhds hm hq)] with s h₀
  rcases lt_trichotomy r s with h₁|rfl|h₁
  · exact hc _ hr' _ h₀ h₁
  · exact (h.vertical_axes he ht r).imp (fun hu => ⟨hu,hu,fun _ => rfl⟩)
      (fun hv => ⟨hv,hv,fun _ => rfl⟩)
  · exact (hc _ h₀ _ hr' h₁).symm

theorem separate_axes (h : ∀ r, ∀ᶠ t in 𝓝 r, ParallelAxes F r t) :
    (∀ s v, F (s,v) = ((F (s,0)).1,(F (0,v)).2)) ∨
    (∀ s v, F (s,v) = ((F (0,v)).1,(F (s,0)).2)) := by
  have hc : IsLocallyConstant (Upright F) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro r
    filter_upwards [h r] with t ht
    rcases ht with ⟨hu,hv,_⟩|⟨hu,hv,_⟩
    · exact propext (iff_of_true hv hu)
    · exact propext (iff_of_false (fun h => axes_exclusive h hv) (fun h => axes_exclusive h hu))
  by_cases hu : Upright F 0
  · left
    intro s v
    have hv (r : ℝ) : Upright F r := (hc.apply_eq_of_preconnectedSpace r 0).mpr hu
    have hm : IsLocallyConstant (fun t => (F (t,v)).2) := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
      intro r
      filter_upwards [h r] with t ht
      exact ((ht.resolve_right (fun hn => axes_exclusive (hv r) hn.1)).2.2 v).symm
    exact Prod.ext (hv s _ _) (hm.apply_eq_of_preconnectedSpace s 0)
  · right
    intro s v
    have hv (r : ℝ) : ¬ Upright F r := fun he => hu ((hc.apply_eq_of_preconnectedSpace r 0).mp he)
    have hm : IsLocallyConstant (fun t => (F (t,v)).1) := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
      intro r
      filter_upwards [h r] with t ht
      exact ((ht.resolve_left (fun hn => hv r hn.1)).2.2 v).symm
    have hh : LevelLine F s := ((h s).self_of_nhds.resolve_left (fun hn => hv s hn.1)).1
    exact Prod.ext (hm.apply_eq_of_preconnectedSpace s 0) (hh _ _)

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {s t : ℝ} {F : Label ≃ Label}

theorem separate_orders {f g : ℝ → ℝ} (e : Label ≃ Label)
    (h : ∀ a b, e (a,b) = (f a,g b))
    (hr : ∀ p q : Label, p.1 ≤ q.1 → p.2 ≤ q.2 → onSheet E 0 (e p) (e q)) :
    ∃ φ ψ : ℝ ≃o ℝ, ∀ a b, e (a,b) = (φ a,ψ b) := by
  have hf : StrictMono f := by
    intro a b hab
    have hh := hr (a,0) (b,0) hab.le le_rfl
    rw [h,h] at hh
    refine lt_of_le_of_ne (show f a ≤ f b from Reach.u_le hh) ?_
    intro he
    have heq : e (a,0) = e (b,0) := by rw [h,h,he]
    exact hab.ne (congrArg Prod.fst (e.injective heq))
  have hg : StrictMono g := by
    intro a b hab
    have hh := hr (0,a) (0,b) le_rfl hab.le
    rw [h,h] at hh
    refine lt_of_le_of_ne ((vertical_iff_all E 0 (f 0) _ _).mp hh) ?_
    intro he
    have heq : e (0,a) = e (0,b) := by rw [h,h,he]
    exact hab.ne (congrArg Prod.snd (e.injective heq))
  have h₁ : Function.Surjective f := by
    intro x
    obtain ⟨⟨a,b⟩,he⟩ := e.surjective (x,0)
    rw [h] at he
    exact ⟨a,congrArg Prod.fst he⟩
  have h₂ : Function.Surjective g := by
    intro x
    obtain ⟨⟨a,b⟩,he⟩ := e.surjective (0,x)
    rw [h] at he
    exact ⟨b,congrArg Prod.snd he⟩
  exact ⟨hf.orderIsoOfSurjective f h₁,hg.orderIsoOfSurjective g h₂,h⟩

def Straight (T : SheetMap n) (φ ψ : ℝ ≃o ℝ) : Prop :=
  ∀ a b, T (origin n) (a,b) = (φ a,ψ b)

def Interchanged (T : SheetMap n) (φ ψ : ℝ ≃o ℝ) : Prop :=
  ∀ a b, T (origin n) (a,b) = (φ b,ψ a)

theorem SheetMatch.origin_law (h : SheetMatch D E T) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ φ ψ : ℝ ≃o ℝ, Straight T φ ψ ∨ Interchanged T φ ψ := by
  have hr : ∀ p q : Label, p.1 ≤ q.1 → p.2 ≤ q.2 →
      onSheet E 0 (T (origin n) p) (T (origin n) q) :=
    fun p q hp hq => (h (origin n) (origin n) _ _).mp (origin_product D hp hq)
  rcases separate_axes (h.local_axes hd hs he ht) with hu|hv
  · obtain ⟨φ,ψ,hφ⟩ := separate_orders _ hu hr
    exact ⟨φ,ψ,Or.inl hφ⟩
  · let e := (Equiv.prodComm ℝ ℝ).trans (T (origin n))
    have hh (a b : ℝ) : e (a,b) = ((T (origin n) (0,a)).1,(T (origin n) (b,0)).2) := hv b a
    obtain ⟨φ,ψ,hφ⟩ := separate_orders (E := E) e hh
      (fun p q hp hq => hr (p.2,p.1) (q.2,q.1) hq hp)
    exact ⟨φ,ψ,Or.inr (fun a b => hφ b a)⟩

theorem origin_input (hd : Continuous D) (x : FieldVec n) (hx : x ≠ 0) (p : Label)
    (s : ℝ) :
    (∃ v, Reach (g D) (co s v 0) (atLabel x p)) ↔ s < p.1 := by
  constructor
  · rintro ⟨v,hv⟩
    have hu : s ≤ p.1 := hv.u_le
    exact hu.lt_of_ne (fun he => hx ((reach_equal_u_all D he).mp hv).1.symm)
  · intro hs
    obtain ⟨w,hw⟩ := fibers_rise hd hs 0 x 0
    have hh := (reach_translate (D := D) _ _ (p.2-w)).mp hw
    exact ⟨p.2-w,by simpa [co,trans_co,atLabel] using hh⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {s t : ℝ} {F : Label ≃ Label}

def AxisMatch (D : ℝ → Mat n) (E : ℝ → Mat m) (F : Label ≃ Label) : Prop :=
  ∀ p q, onSheet D 0 p q ↔ onSheet E 0 (F p) (F q)

theorem AxisMatch.vertical_axes (h : AxisMatch D E F)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (s : ℝ) :
    Upright F s ∨ LevelLine F s := by
  apply axes_alternative
  have hh (a b : ℝ) (hab : a ≤ b) : PointAxis (F (s,a)) (F (s,b)) :=
    (origin_axes he ht ((vertical_segment D 0 s hab).map F h)).2.2
  intro a b
  rcases le_total a b with hl|hl
  · exact hh a b hl
  · exact (hh b a hl).symm

theorem AxisMatch.crossing (h : AxisMatch D E F) (hst : s < t)
    (hseg : ∀ a : ℝ, ChartSegment (onSheet D 0) (s,a) (t,a))
    (hw : ∀ a b : ℝ, onSheet D 0 (s,a) (t,b) → a ≤ b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (v : ℝ) :
    (Upright F s ∧ Upright F t ∧
        (F (s,v)).2 = (F (t,v)).2) ∨
    (LevelLine F s ∧ LevelLine F t ∧
        (F (s,v)).1 = (F (t,v)).1) := by
  have hc : ∀ a b, onSheet D 0 a b ↔ onSheet E 0 (F a) (F b) := h
  have no (a b : ℝ) (hab : b < a) : ¬ PointAxis (F (s,a)) (F (t,b)) := by
    intro hx
    rcases hx.comparable E with h₁|h₁
    · exact hab.not_ge (hw a b ((hc _ _).mpr h₁))
    · exact hst.not_ge (Reach.u_le ((hc _ _).mpr h₁))
  have hl := no (v+1) v (by linarith)
  have hr := no v (v-1) (by linarith)
  have hs' := h.vertical_axes he ht s
  have ht' := h.vertical_axes he ht t
  rcases (origin_axes he ht ((hseg v).map F h)).2.2 with hu|hv
  · exact Or.inr ⟨hs'.resolve_left (fun hn => hl (Or.inl ((hn _ _).trans hu))),
      ht'.resolve_left (fun hn => hr (Or.inl (hu.trans (hn _ _)))),hu⟩
  · exact Or.inl ⟨hs'.resolve_right (fun hn => hl (Or.inr ((hn _ _).trans hv))),
      ht'.resolve_right (fun hn => hr (Or.inr (hv.trans (hn _ _)))),hv⟩

theorem AxisMatch.local_axes (h : AxisMatch D E F) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∀ᶠ s in 𝓝 r, ParallelAxes F r s := by
  obtain ⟨l,u,hl,hr,hseg⟩ := horizontal_segments hd hs r
  obtain ⟨m,v,hm,hq,hw⟩ := origin_window hd hs r
  have hc : ∀ s ∈ Ioo l u ∩ Ioo m v, ∀ t ∈ Ioo l u ∩ Ioo m v, s < t →
      ParallelAxes F s t := by
    intro s ha t hb hst
    have hh := h.crossing hst (hseg s t ha.1.1 hst.le hb.1.2)
      (fun a b => hw (s,a) (t,b) ha.2.1 hb.2.2) he ht
    rcases hh 0 with ⟨hu,hv,_⟩|⟨hu,hv,_⟩
    · exact Or.inl ⟨hu,hv,fun v => ((hh v).resolve_right (fun hn => axes_exclusive hu hn.1)).2.2⟩
    · exact Or.inr ⟨hu,hv,fun v => ((hh v).resolve_left (fun hn => axes_exclusive hn.1 hu)).2.2⟩
  have hr' : r ∈ Ioo l u ∩ Ioo m v := ⟨⟨hl,hr⟩,hm,hq⟩
  filter_upwards [inter_mem (Ioo_mem_nhds hl hr) (Ioo_mem_nhds hm hq)] with s h₀
  rcases lt_trichotomy r s with h₁|rfl|h₁
  · exact hc _ hr' _ h₀ h₁
  · exact (h.vertical_axes he ht r).imp (fun hu => ⟨hu,hu,fun _ => rfl⟩)
      (fun hv => ⟨hv,hv,fun _ => rfl⟩)
  · exact (hc _ h₀ _ hr' h₁).symm

theorem AxisMatch.origin_law (h : AxisMatch D E F) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ φ ψ : ℝ ≃o ℝ, (∀ a b, F (a,b) = (φ a,ψ b)) ∨
      (∀ a b, F (a,b) = (φ b,ψ a)) := by
  have hr : ∀ p q : Label, p.1 ≤ q.1 → p.2 ≤ q.2 →
      onSheet E 0 (F p) (F q) :=
    fun p q hp hq => (h _ _).mp (origin_product D hp hq)
  rcases separate_axes (h.local_axes hd hs he ht) with hu|hv
  · obtain ⟨φ,ψ,hφ⟩ := separate_orders _ hu hr
    exact ⟨φ,ψ,Or.inl hφ⟩
  · let e := (Equiv.prodComm ℝ ℝ).trans F
    have hh (a b : ℝ) : e (a,b) = ((F (0,a)).1,(F (b,0)).2) := hv b a
    obtain ⟨φ,ψ,hφ⟩ := separate_orders (E := E) e hh
      (fun p q hp hq => hr (p.2,p.1) (q.2,q.1) hq hp)
    exact ⟨φ,ψ,Or.inr (fun a b => hφ b a)⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {φ ψ : ℝ ≃o ℝ}

theorem lt_sections {a b : ℝ} (h : ∀ s, s < a ↔ φ s < b) : b = φ a := by
  apply le_antisymm
  · exact not_lt.mp (fun h₀ => (lt_irrefl a) ((h a).mpr h₀))
  · apply not_lt.mp
    intro h₀
    have hh := (h (φ.symm b)).mp (φ.symm_apply_lt.mpr h₀)
    rw [φ.apply_symm_apply] at hh
    exact (lt_irrefl b) hh

theorem Straight.phase (h₀ : Straight T φ ψ) (h : SheetMatch D E T)
    (hd : Continuous D) (he : Continuous E) (x : Station n) (p : Label) :
    (T x p).1 = φ p.1 := by
  by_cases hx : x.val = 0
  · have hh : x = origin n := Subtype.ext hx
    rw [hh]
    exact congrArg Prod.fst (h₀ p.1 p.2)
  apply lt_sections
  intro s
  rw [← origin_input hd x hx p s,← origin_input he x hx (T x p) (φ s)]
  have hh (v : ℝ) : Reach (g D) (co s v 0) (atLabel x p) ↔
      Reach (g E) (co (φ s) (ψ v) 0) (atLabel x (T x p)) := by
    have hh := h (origin n) x (s,v) p
    rw [h₀] at hh
    exact hh
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨ψ v,(hh v).mp hv⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := ψ.surjective w
    exact ⟨v,(hh v).mpr hw⟩

theorem Straight.fibers (h₀ : Straight T φ ψ) (h : SheetMatch D E T)
    (hd : Continuous D) (he : Continuous E) :
    ∃ W : Station n → ℝ → ℝ ≃ ℝ, (∀ x s v, T x (s,v) = (φ s,W x s v)) ∧
      FiberMatch (stations n) D E (fun _ => φ.toEquiv) W := by
  have hf := h₀.phase h hd he
  let f (x : Station n) (s v : ℝ) := (T x (s,v)).2
  have hh (x : Station n) (s v : ℝ) : T x (s,v) = (φ s,f x s v) :=
    Prod.ext (hf _ _) rfl
  have hb (x : Station n) (s : ℝ) : Function.Bijective (f x s) := by
    constructor
    · intro v w hw
      have h' : T x (s,v) = T x (s,w) := by rw [hh,hh,hw]
      exact congrArg Prod.snd ((T x).injective h')
    · intro w
      obtain ⟨⟨t,v⟩,ht⟩ := (T x).surjective (φ s,w)
      rw [hh] at ht
      have hts : t = s := φ.injective (congrArg Prod.fst ht)
      subst t
      exact ⟨v,congrArg Prod.snd ht⟩
  refine ⟨fun x s => Equiv.ofBijective (f x s) (hb x s),hh,?_⟩
  intro x y s t v w
  have hr := h x y (s,v) (t,w)
  rw [hh,hh] at hr
  exact hr

def StandardMap (T : SheetMap n) (c d b : ℝ) : Prop :=
  ∀ (x : Station n) s v, T x (s,v) = (c*s+d,c⁻¹*v+b)

theorem Straight.standard (h₀ : Straight T φ ψ) (h : SheetMatch D E T) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ c d b : ℝ, 0 < c ∧ D = changeClock c d E ∧ StandardMap T c d b := by
  obtain ⟨W,hw,hf⟩ := h₀.fibers h hd he
  obtain ⟨c,d,b,hc,hz,hp,hW⟩ := (station_rigidity i hd hs he ht).mp hf
  refine ⟨c,d,b,hc,hz,?_⟩
  intro x s v
  exact (hw x s v).trans (Prod.ext (hp x s) (hW x s v))

theorem StandardMap.match_sheet {c d b : ℝ} (hw : StandardMap T c d b)
    (hc : 0 < c) (hz : D = changeClock c d E) : SheetMatch D E T := by
  rintro x y ⟨s,v⟩ ⟨t,w⟩
  rw [hw,hw]
  exact clockEvent_reach hc hz b _ _

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {φ ψ : ℝ ≃o ℝ}

theorem Interchanged.symm (h : Interchanged T φ ψ) :
    Interchanged (fun x => (T x).symm) ψ.symm φ.symm := by
  intro a b
  apply (T (origin n)).symm_apply_eq.mpr
  rw [h,φ.apply_symm_apply,ψ.apply_symm_apply]

theorem Interchanged.input (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (he : Continuous E) (x : Station n) (hx : x.val ≠ 0) (p : Label) (v : ℝ) :
    (∃ t, Reach (g D) (co t v 0) (atLabel x p)) ↔ φ v < (T x p).1 := by
  rw [← origin_input he x hx]
  have hh (t : ℝ) : Reach (g D) (co t v 0) (atLabel x p) ↔
      Reach (g E) (co (φ v) (ψ t) 0) (atLabel x (T x p)) := by
    have hh := h (origin n) x (t,v) p
    rw [h₀] at hh
    exact hh
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨ψ t,(hh t).mp ht⟩
  · rintro ⟨w,hw⟩
    obtain ⟨t,rfl⟩ := ψ.surjective w
    exact ⟨t,(hh t).mpr hw⟩

theorem Interchanged.phase (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (he : Continuous E) (x : Station n) (s v : ℝ) :
    φ.symm (T x (s,v)).1 = v + φ.symm (T x (s,0)).1 := by
  by_cases hx : x.val = 0
  · have hh : x = origin n := Subtype.ext hx
    rw [hh,h₀,h₀]
    simp
  have hh (r : ℝ) : r < φ.symm (T x (s,v)).1 ↔ r < v + φ.symm (T x (s,0)).1 := by
    rw [φ.lt_symm_apply,← h₀.input h he x hx]
    have hi (t : ℝ) : Reach (g D) (co t r 0) (atLabel x (s,v)) ↔
        Reach (g D) (co t (r-v) 0) (atLabel x (s,0)) := by
      simpa only [atLabel,co,trans_co,sub_eq_add_neg,add_neg_cancel] using
        reach_translate (D := D) (co t r 0) (atLabel x (s,v)) (-v)
    simp only [hi,h₀.input h he x hx]
    rw [← φ.lt_symm_apply]
    constructor <;> intro ha <;> linarith
  exact le_antisymm (not_lt.mp fun hl => (lt_irrefl _) ((hh _).mp hl))
    (not_lt.mp fun hl => (lt_irrefl _) ((hh _).mpr hl))

def Sweep (E : ℝ → Mat n) (x : FieldVec n) (f : ℝ → ℝ) : Prop :=
  ∀ a b, a < b → onSheet E x (a,f a) (b,f b) ∧
    ∀ w, onSheet E x (a,f a) (b,w) → f b ≤ w

theorem Interchanged.sweep (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (he : Continuous E) (x : Station n) (s : ℝ) :
    ∃ f, Sweep E x f := by
  let k := φ.symm (T x (s,0)).1
  let V (t : ℝ) := φ.symm t - k
  let f (t : ℝ) := (T x (s,V t)).2
  have hr (t : ℝ) : T x (s,V t) = (t,f t) := by
    refine Prod.ext ?_ rfl
    apply φ.symm.injective
    rw [h₀.phase h he]
    exact sub_add_cancel _ _
  refine ⟨f,?_⟩
  intro a b hab
  have hl : V a < V b := sub_lt_sub_right (φ.symm.strictMono hab) k
  have hh : onSheet E x (a,f a) (b,f b) := by
    rw [← hr,← hr]
    exact (h x x _ _).mp ((vertical_iff_all D x s _ _).mpr hl.le)
  refine ⟨hh,?_⟩
  intro w hw
  rcases le_or_gt (f b) w with hle|hgt
  · exact hle
  have hn : onSheet E x (b,w) (b,f b) := (vertical_iff_all E x b _ _).mpr hgt.le
  obtain ⟨⟨t,v⟩,ht⟩ := (T x).surjective (b,w)
  rw [← hr,← ht] at hw
  rw [← ht,← hr] at hn
  have ht₀ := (h x x _ _).mpr hw
  have ht₁ := (h x x _ _).mpr hn
  have hts : s = t := le_antisymm ht₀.u_le ht₁.u_le
  subst t
  have heq : φ.symm b = v + k := by
    have hq := h₀.phase h he x s v
    rw [ht] at hq
    exact hq
  have hv : V b = v := sub_eq_iff_eq_add.mpr heq
  have ht' := hr b
  rw [hv,ht] at ht'
  exact (congrArg Prod.snd ht'.symm).le

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {Y Z : ℝ → FieldVec n}
  {p q : Point n}

theorem barrier_variation (hb : WholeBeam B D)
    (hy : GlobalField D Y) (hz : GlobalField D Z) (p : Point n) (c : ℝ) :
    barrier B (fun t => Y t + c • Z t) p =
      barrier B Y p +
      c * (2 * ((Y (p u) - trans p) ⬝ᵥ Parallel.residual B Z (p u))
        - (Y (p u) ⬝ᵥ deriv Z (p u) - Z (p u) ⬝ᵥ deriv Y (p u))) +
      c^2 * (Z (p u) ⬝ᵥ Parallel.residual B Z (p u)) := by
  have hd (s : ℝ) : deriv (fun t => Y t + c • Z t) s = deriv Y s + c • deriv Z s :=
    (((hy.1.differentiable (by norm_num) s).hasDerivAt).fun_add
      ((hz.1.differentiable (by norm_num) s).hasDerivAt.const_smul c)).deriv
  have hr (s : ℝ) : Parallel.residual B (fun t => Y t + c • Z t) s =
      Parallel.residual B Y s + c • Parallel.residual B Z s := by
    simp only [Parallel.residual,hd,Matrix.mulVec_add,Matrix.mulVec_smul,smul_sub]
    abel
  have hw (s : ℝ) : Y s ⬝ᵥ deriv Z s - Z s ⬝ᵥ deriv Y s =
      Y s ⬝ᵥ Parallel.residual B Z s - Z s ⬝ᵥ Parallel.residual B Y s := by
    simp only [Parallel.residual,dotProduct_sub]
    rw [symm_dot (hb s).1 (Y s) (Z s),dotProduct_comm (Z s) (B s *ᵥ Y s)]
    ring
  rw [hw]
  simp only [barrier,hr,dotProduct_add,add_dotProduct,sub_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem barrier_pins (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (hy : GlobalField D Y)
    (hp : Y (p u) = trans p) (hr : Reach (g D) p q)
    (he : barrier B Y p = barrier B Y q) : Y (q u) = trans q := by
  let x := trans q - Y (q u)
  obtain ⟨Z,hz,hez,hvz⟩ := field_initial hd (q u) 0 x
  let C := Z (p u) ⬝ᵥ Parallel.residual B Z (p u)
  have hw := flight_wronskian hs hy hz (p u) (q u)
  have hz' : Parallel.residual B Z (q u) = x := by simp [Parallel.residual,hez,hvz]
  have hneg : Y (q u) - trans q = -x := (neg_sub _ _).symm
  have bound (c : ℝ) : 2*c*(x ⬝ᵥ x) ≤ c^2 * (-C) := by
    have hh := hr.barrier_le hd hb (hy.add (hz.smul c))
    rw [barrier_variation hb hy hz p c,barrier_variation hb hy hz q c,he,hw,
      hp,hneg,hz',hez] at hh
    simp only [sub_self,zero_dotProduct,neg_dotProduct] at hh
    unfold C
    linarith
  by_contra hn
  have hx : 0 < x ⬝ᵥ x := self_pos (sub_ne_zero.mpr (Ne.symm hn))
  let c := (x ⬝ᵥ x)/(|C|+1)
  have hc : 0 < c := div_pos hx (by positivity)
  have hv : c*(|C|+1) = x ⬝ᵥ x := div_mul_cancel₀ _ (by positivity)
  have hbound : 2*(x ⬝ᵥ x) ≤ c*(-C) := le_of_mul_le_mul_left
    (by nlinarith only [bound c] : c*(2*(x ⬝ᵥ x)) ≤ c*(c*(-C))) hc
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs C) hc.le]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {Y : ℝ → FieldVec n}
  {a s b : ℝ} {x y z : FieldVec n}

theorem relay_le_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (hy : GlobalField D Y) (has : a < s) (hsb : s < b)
    (hx : Y a = x) (hz : Y b = z) (y : FieldVec n) :
    flight (Reach (g D)) a s x y + flight (Reach (g D)) s b y z ≤
      flight (Reach (g D)) a b x z ↔ Y s = y := by
  let F := flight (Reach (g D))
  let p := co a 0 x
  let q := co s (F a s x y) y
  let r := co b (F a b x z) z
  have ha := (whole_iff_disconjugate hd hs).mp ⟨B,hb⟩
  have hp : Y (p u) = trans p := hx
  have hr : Y (r u) = trans r := hz
  have he : barrier B Y p = barrier B Y r := by
    rw [barrier_on_arc B hp,barrier_on_arc B hr]
    change 2 * (0 - x ⬝ᵥ deriv Y a / 2) =
      2 * (flight (Reach (g D)) a b x z - z ⬝ᵥ deriv Y b / 2)
    rw [flight_action hd hb hy (has.trans hsb) hx hz]
    ring
  constructor
  · intro h
    have hpq : Reach (g D) p q :=
      (flight_iff hd hb ha has x y 0 (F a s x y)).mpr (by rw [sub_zero])
    have hqr : Reach (g D) q r :=
      (flight_iff hd hb ha hsb y z (F a s x y) (F a b x z)).mpr
        (le_sub_iff_add_le.mpr ((add_comm _ _).le.trans h))
    have heq : barrier B Y p = barrier B Y q :=
      le_antisymm (hpq.barrier_le hd hb hy) ((hqr.barrier_le hd hb hy).trans he.ge)
    exact barrier_pins hd hs hb hy hp hpq heq
  · intro h
    rw [flight_action hd hb hy has hx h,flight_action hd hb hy hsb h hz,
      flight_action hd hb hy (has.trans hsb) hx hz]
    linarith

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B E : ℝ → Mat n} {Y : ℝ → FieldVec n}
  {a s b : ℝ} {x : FieldVec n} {R T : Point n → Point n → Prop}

def Via (R : Point n → Point n → Prop) (x : FieldVec n) (a s b : ℝ) : Prop :=
  ∀ v w : ℝ, R (co a v x) (co b w x) →
    ∃ c : ℝ, R (co a v x) (co s c x) ∧ R (co s c x) (co b w x)

def RelayWindow (R : Point n → Point n → Prop) (x : FieldVec n) (a b : ℝ) : Prop :=
  ∀ s ∈ Ioo a b, Via R x a s b

theorem via_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (hy : GlobalField D Y) (has : a < s) (hsb : s < b) (hx : Y a = x) (hz : Y b = x) :
    Via (Reach (g D)) x a s b ↔ Y s = x := by
  have ha := (whole_iff_disconjugate hd hs).mp ⟨B,hb⟩
  have hab := has.trans hsb
  let F := flight (Reach (g D))
  constructor
  · intro h
    apply (relay_le_iff hd hs hb hy has hsb hx hz x).mp
    have hp : Reach (g D) (co a 0 x) (co b (F a b x x) x) :=
      (flight_iff hd hb ha hab x x _ _).mpr (by rw [sub_zero])
    obtain ⟨c,hac,hcb⟩ := h _ _ hp
    rw [flight_iff hd hb ha has,sub_zero] at hac
    rw [flight_iff hd hb ha hsb] at hcb
    exact (add_le_add hac hcb).trans (by change c + (F a b x x - c) ≤ F a b x x; linarith)
  · intro h v w hv
    have he := (relay_le_iff hd hs hb hy has hsb hx hz x).mpr h
    rw [flight_iff hd hb ha hab] at hv
    refine ⟨v + F a s x x,?_,?_⟩
    · rw [flight_iff hd hb ha has]
      unfold F
      linarith
    · rw [flight_iff hd hb ha hsb]
      unfold F
      linarith

theorem relay_window_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ r t, ¬ Conjugate D r t) (hab : a < b) (x : FieldVec n) :
    RelayWindow (Reach (g D)) x a b ↔ ∀ t ∈ Ioo a b, D t *ᵥ x = 0 := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  constructor
  · intro h t ht
    obtain ⟨Y,hy,hx,hz⟩ := field_endpoints hd hab (ha _ _) x x
    have he : Y =ᶠ[𝓝 t] (fun _ => x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hst
      exact (via_iff hd hs hb hy hst.1 hst.2 hx hz).mp (h s hst)
    have hc : deriv (fun _ : ℝ => x) = fun _ => 0 :=
      funext fun _ => (hasDerivAt_const _ _).deriv
    have hh := he.deriv.deriv_eq
    rw [(hy.2 t).deriv,hc,(hasDerivAt_const _ _).deriv,he.eq_of_nhds,neg_eq_zero] at hh
    exact hh
  · intro h
    have hf : Field D (fun i _ => x i) a b := by
      intro i
      refine ⟨continuousOn_const,fun t ht => ⟨differentiableAt_const _,?_⟩⟩
      have hc : deriv (fun _ : ℝ => x i) = fun _ => 0 :=
        funext fun _ => (hasDerivAt_const _ _).deriv
      change HasDerivAt (deriv (fun _ : ℝ => x i)) (-(D t *ᵥ x) i) t
      rw [hc,h t ht]
      simpa using (hasDerivAt_const t (0:ℝ))
    obtain ⟨Y,hy,hY⟩ := hf.extend hd hab
    have he (t : ℝ) (ht : t ∈ Icc a b) : Y t = x := funext (hY t ht)
    intro s hst
    exact (via_iff hd hs hb hy hst.1 hst.2 (he a (left_mem_Icc.mpr hab.le))
      (he b (right_mem_Icc.mpr hab.le))).mpr (he s (Ioo_subset_Icc_self hst))

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D E : ℝ → Mat n} {a s b r : ℝ}
  {x : FieldVec n} {R T : Point n → Point n → Prop}
  {P : ↥S → ℝ ≃ ℝ} {W : ↥S → ℝ → ℝ ≃ ℝ}

theorem relay_window_replace (he : EqOn D E (Icc a b)) (x : FieldVec n) :
    RelayWindow (Reach (g D)) x a b ↔ RelayWindow (Reach (g E)) x a b := by
  unfold RelayWindow
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have h₁ : EqOn D E (Icc a s) := he.mono (Icc_subset_Icc le_rfl hs.2.le)
  have h₂ : EqOn D E (Icc s b) := he.mono (Icc_subset_Icc hs.1.le le_rfl)
  have hh (v w : ℝ) : Reach (g D) (co a v x) (co b w x) ↔
      Reach (g E) (co a v x) (co b w x) := reach_eq_on he
  have hh' (v w : ℝ) : Reach (g D) (co a v x) (co s w x) ↔
      Reach (g E) (co a v x) (co s w x) := reach_eq_on h₁
  have hh'' (v w : ℝ) : Reach (g D) (co s v x) (co b w x) ↔
      Reach (g E) (co s v x) (co b w x) := reach_eq_on h₂
  simp only [Via,hh,hh',hh'']

theorem short_window (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ l h : ℝ, l < r ∧ r < h ∧ ∀ a b, l < a → a < b → b < h →
      ∀ x : FieldVec n, RelayWindow (Reach (g D)) x a b ↔
        ∀ t ∈ Ioo a b, D t *ᵥ x = 0 := by
  obtain ⟨E,hc,he,ha,hh⟩ := local_disconjugate hd hs r
  obtain ⟨l,h,hr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  refine ⟨l,h,hr.1,hr.2,?_⟩
  intro a b h₁ hab h₂ x
  have hw : EqOn D E (Icc a b) := fun _ ht => hsub ⟨h₁.trans_le ht.1,ht.2.trans_lt h₂⟩
  rw [relay_window_replace hw,relay_window_iff hc he ha hab]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [hw (Ioo_subset_Icc_self ht)]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {φ ψ : ℝ ≃o ℝ}
  {f : ℝ → ℝ} {a b s : ℝ} {x : FieldVec n}

theorem Sweep.threshold (h : Sweep E x f) (hab : a < b) (hf : FiniteFlight E a b) :
    flight (Reach (g E)) a b x x = f b - f a := by
  refine le_antisymm ((hf x x _ _).mp (h a b hab).1) ?_
  have hh := (h a b hab).2 (f a + flight (Reach (g E)) a b x x)
    ((hf x x _ _).mpr (by linarith))
  linarith

theorem Sweep.via (h : Sweep E x f) (h₁ : a < s) (h₂ : s < b)
    (hu : FiniteFlight E a s) (hv : FiniteFlight E s b) (hw : FiniteFlight E a b) :
    Via (Reach (g E)) x a s b := by
  intro v w h₀
  rw [hw,h.threshold (h₁.trans h₂) hw] at h₀
  refine ⟨v + f s - f a,?_,?_⟩
  · rw [hu,h.threshold h₁ hu]
    linarith
  · rw [hv,h.threshold h₂ hv]
    linarith

theorem Sweep.vanish (h : Sweep E x f) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (r : ℝ) : E r *ᵥ x = 0 := by
  obtain ⟨U,hu,hU⟩ := finite_flight_near he ht r
  obtain ⟨l,u,hr,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨m,v,hm,hv,hh⟩ := short_window he ht r
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hr.1 hm)
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr.2 hv)
  have hl := max_lt_iff.mp ha
  have ht' := lt_min_iff.mp hb'
  have hw : Icc a b ⊆ U := (Icc_subset_Ioo hl.1 ht'.1).trans hi
  have hab := ha'.trans hb
  have hu' := hw (left_mem_Icc.mpr hab.le)
  have hv' := hw (right_mem_Icc.mpr hab.le)
  have hr' : RelayWindow (Reach (g E)) x a b := by
    intro s hs
    have hs' := hw (Ioo_subset_Icc_self hs)
    exact h.via hs.1 hs.2 (hU a hu' s hs' hs.1) (hU s hs' b hv' hs.2) (hU a hu' b hv' hab)
  exact (hh a b hl.2 hab ht'.2 x).mp hr' r ⟨ha',hb⟩

theorem Interchanged.flat_target (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : E = 0 := by
  funext t
  ext i j
  obtain ⟨f,hf⟩ := h₀.sweep h he (marker j) 0
  have hh : E t *ᵥ (Pi.single j 1) = 0 := hf.vanish he ht t
  simpa [Matrix.mulVec_single] using congrFun hh i

theorem Interchanged.flat (h₀ : Interchanged T φ ψ) (h : SheetMatch D E T)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : D = 0 ∧ E = 0 :=
  ⟨h₀.symm.flat_target h.symm hd hs,h₀.flat_target h he ht⟩

end Gravity.Plane
end
