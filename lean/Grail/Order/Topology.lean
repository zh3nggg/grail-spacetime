import Grail.Order.Stations

/-!
# Recovering the sample topology from ambient causal order
-/

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {c d m b : ℝ} {p q : Point n}

theorem compact_eventually {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hK : IsCompact K) {U : Set (X × Y)}
    (hu : IsOpen U) (hx : ∀ y ∈ K, (x,y) ∈ U) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, (z,y) ∈ U := by
  have hh : ({x} : Set X) ×ˢ K ⊆ U := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    exact (show z = x from hz).symm ▸ hx y hy
  obtain ⟨V,W,hv,_,h₁,h₂,hvw⟩ :=
    generalized_tube_lemma isCompact_singleton hK hu hh
  filter_upwards [hv.mem_nhds (h₁ (mem_singleton x))] with z hz
  exact fun y hy => hvw ⟨hz,h₂ hy⟩

abbrev Variation := ℝ × ℝ × ℝ

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {c d m b : ℝ} {p q : Point n}

abbrev Glide (n : ℕ) := Variation × FieldVec n × FieldVec n

def glideLinear (c m : ℝ) (H : FieldVec n) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (c*p u) (c⁻¹*(p v + H ⬝ᵥ trans p) + m*p u)
      (trans p + p u • H)
    map_add' := by
      intro x y
      have hh : trans (x+y) = trans x + trans y := rfl
      funext i
      cases i with
      | u => simp [co,mul_add]
      | v => simp only [co,Pi.add_apply,hh,dotProduct_add]; ring
      | w i => simp [co,trans]; ring
    map_smul' := by
      intro a x
      have hh : trans (a • x) = a • trans x := rfl
      funext i
      cases i with
      | u => simp [co,mul_left_comm]
      | v => simp only [co,Pi.smul_apply,hh,dotProduct_smul,smul_eq_mul,RingHom.id_apply]; ring
      | w i => simp [co,trans]; ring }

def glide (z : Glide n) (b : ℝ) (p : Point n) : Point n :=
  glideLinear z.1.1 z.1.2.2 z.2.1 p + co z.1.2.1 b z.2.2

theorem glide_eq (c d m b : ℝ) (H X : FieldVec n) (p : Point n) :
    glide ((c,d,m),H,X) b p = co (c*p u+d) (c⁻¹*(p v + H ⬝ᵥ trans p)+m*p u+b)
      (trans p + p u • H + X) := by
  funext i
  cases i <;> rfl

def glideCost (D : ℝ → Mat n) (z : Glide n) (p : Point n) : ℝ :=
  z.1.1^2 * profile D (co (z.1.1*p u+z.1.2.1) 0 (trans p + p u • z.2.1 + z.2.2))
    - profile D p - 2*z.1.1*z.1.2.2 + z.2.1 ⬝ᵥ z.2.1

theorem glideCost_cont (hd : Continuous D) :
    Continuous (fun z : Glide n × Point n => glideCost D z.1 z.2) := by
  simp only [glideCost,profile,co,trans_co]
  have hc : Continuous (fun z : Glide n × Point n => trans z.2) :=
    continuous_pi fun i => (continuous_apply (w i)).comp continuous_snd
  have he : Continuous (fun z : Glide n × Point n => D (z.1.1.1 * z.2 u + z.1.1.2.1)) :=
    hd.comp (by fun_prop)
  have hu : Continuous (fun z : Glide n × Point n => D (z.2 u)) := hd.comp (by fun_prop)
  have hw : Continuous (fun z : Glide n × Point n =>
      trans z.2 + z.2 u • z.1.2.1 + z.1.2.2) :=
    (hc.add (((continuous_apply u).comp continuous_snd).smul continuous_fst.snd.fst)).add
      continuous_fst.snd.snd
  exact (((((continuous_fst.fst.fst.pow 2).mul (hw.dotProduct (he.matrix_mulVec hw)).neg).sub
    (hc.dotProduct (hu.matrix_mulVec hc)).neg)).sub
      ((continuous_const.mul continuous_fst.fst.fst).mul continuous_fst.fst.snd.snd)).add
        (continuous_fst.snd.fst.dotProduct continuous_fst.snd.fst)

theorem glide_pair (D : ℝ → Mat n) (hc : 0 < c) (d m b : ℝ) (H X : FieldVec n)
    (p k : Point n) :
    pair (g D) (glide ((c,d,m),H,X) b p) (glideLinear c m H k) (glideLinear c m H k) =
      pair (g D) p k k + glideCost D ((c,d,m),H,X) p * (k u)^2 := by
  rw [glide_eq,pair_formula,pair_formula]
  change profile D (co _ _ _) * (c*k u) * (c*k u) -
    (c*k u)*(c⁻¹*(k v+H ⬝ᵥ trans k)+m*k u) - (c⁻¹*(k v+H ⬝ᵥ trans k)+m*k u)*(c*k u) +
    (trans k+k u • H) ⬝ᵥ (trans k+k u • H) = _
  have hx : (trans k+k u • H) ⬝ᵥ (trans k+k u • H) =
      trans k ⬝ᵥ trans k + 2*k u*(H ⬝ᵥ trans k) + (k u)^2*(H ⬝ᵥ H) := by
    simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm (trans k) H]
    ring
  rw [hx]
  simp only [glideCost,profile,co,trans_co]
  field_simp
  ring

theorem Reach.glide (h : Reach (g D) p q) (hd : Continuous D) (hm : 0 < m) :
    ∀ᶠ z : Glide n in 𝓝 ((1,0,m),0,0), ∀ b,
      Reach (g D) (Plane.glide z b p) (Plane.glide z b q) := by
  obtain ⟨a,r,P,har,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  let U := {z : Glide n × Point n | glideCost D z.1 z.2 < 0}
  have hu : IsOpen U := isOpen_lt (glideCost_cont hd) continuous_const
  have hx (y : Point n) (_ : y ∈ P '' uIcc a r) : (((1,0,m),0,0),y) ∈ U := by
    simp [U,glideCost,profile,trans_co,co,hm]
  have hp : ∀ᶠ z : Glide n in 𝓝 ((1,0,m),0,0), 0 < z.1.1 :=
    continuous_fst.fst.continuousAt.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [compact_eventually hK hu hx,hp] with z hz hc
  intro b
  let L := Plane.glide z b
  let T := glideLinear z.1.1 z.1.2.2 z.2.1
  have hl : ContDiff ℝ 1 L := T.contDiff.add contDiff_const
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hl.locallyLipschitz.locallyLipschitzOn
  refine ⟨a,r,L ∘ P,har,rfl,rfl,hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc] with t hs hm'
  obtain ⟨k,hk,hv⟩ := hs
  have hn : glideCost D z (P t) < 0 :=
    hz _ (mem_image_of_mem P (show t ∈ uIcc a r by rwa [uIcc_of_le har]))
  refine ⟨T k,((T.hasFDerivAt).comp_hasDerivAt t hk).add_const _,?_,?_,?_⟩
  · exact mul_nonneg hc.le hv.1
  · rw [Function.comp_apply]
    change pair (g D) (Plane.glide (z.1,z.2.1,z.2.2) b (P t)) (glideLinear _ _ _ k)
      (glideLinear _ _ _ k) ≤ 0
    rw [glide_pair D hc]
    exact add_nonpos hv.2.1 (mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg _))
  · intro h₀
    have hu : k u = 0 := (mul_eq_zero.mp h₀).resolve_left hc.ne'
    change 0 ≤ z.1.1⁻¹*(k v+z.2.1 ⬝ᵥ trans k) + z.1.2.2*k u
    rw [hu,mul_zero,add_zero,hv.vertical hu,dotProduct_zero,add_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hv.2.2 hu)

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Record {n : ℕ} (S : Set (FieldVec n)) := ↥S × Label

variable {n : ℕ} {S : Set (FieldVec n)} {D B E : ℝ → Mat n} {Y : ℝ → FieldVec n}
  {p q z : Point n}

def event (x : Record S) := atLabel x.1.val x.2

def observedOrder (D : ℝ → Mat n) (x y : Record S) := Reach (g D) (event x) (event y)

def mu (x : Record S) := (event x) u
def nu (x : Record S) := (event x) v
def relocate (x : Record S) (p : Label) : Record S := (x.1,p)
def elevate (x : Record S) (d : ℝ) : Record S := relocate x (mu x,nu x+d)

def Forked {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ∃ a b, R x a ∧ R a y ∧ R x b ∧ R b y ∧ ¬ R a b ∧ ¬ R b a

theorem on_common_arc (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (hy : GlobalField D Y) (hp : Y (p u) = trans p) (hq : Y (q u) = trans q)
    (he : offset Y p = offset Y q) (h₁ : Reach (g D) p z) (h₂ : Reach (g D) z q) :
    z = arc Y (offset Y p) 0 (z u) := by
  have hh : barrier B Y p = barrier B Y q := by rw [barrier_on_arc B hp,barrier_on_arc B hq,he]
  have hw : barrier B Y p = barrier B Y z :=
    le_antisymm (h₁.barrier_le hd hb hy) ((h₂.barrier_le hd hb hy).trans_eq hh.symm)
  have hz := barrier_pins hd hs hb hy hp h₁ hw
  rw [barrier_on_arc B hp,barrier_on_arc B hz] at hw
  exact (arc_endpoint hz (by linarith : offset Y p + 0 * z u = offset Y z)).symm

theorem at_one_phase (D : ℝ → Mat n) (h : Reach (g D) p z) (h' : Reach (g D) z q)
    (he : p u = q u) : p u = z u ∧ trans p = trans z := by
  have hu : p u = z u := le_antisymm h.u_le (h'.u_le.trans_eq he.symm)
  exact ⟨hu,((reach_equal_u_all D hu).mp h).1⟩

variable {x y : Record S}

theorem Forked.phase (h : Forked (observedOrder D) x y) : mu x < mu y := by
  obtain ⟨hr,a,b,ha,ha',hb,hb',h₁,h₂⟩ := h
  refine lt_of_le_of_ne (Reach.u_le hr) ?_
  intro he
  obtain ⟨hu,ht⟩ := at_one_phase D ha ha' he
  obtain ⟨hv,hs⟩ := at_one_phase D hb hb' he
  rcases le_total (nu a) (nu b) with h|h
  · exact h₁ (reach_vertical D (hu.symm.trans hv) (ht.symm.trans hs) h)
  · exact h₂ (reach_vertical D (hv.symm.trans hu) (hs.symm.trans ht) h)

theorem Forked.slack (h : Forked (observedOrder D) x y)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    ∃ δ > 0, observedOrder D x (elevate y (-δ)) ∧ observedOrder D (elevate x δ) y := by
  have hu := h.phase
  obtain ⟨Y,hy,hx,hz⟩ := field_endpoints hd hu (ha _ _) (trans (event x)) (trans (event y))
  have hl := (reach_unequal_u hd hb hy (p := event x) (q := event y) hu hx hz).mp h.1
  rcases hl.eq_or_lt with he|hl
  · obtain ⟨_,a,b,ha,ha',hb',hb'',h₁,h₂⟩ := h
    have h₃ := on_common_arc hd hs hb hy hx hz he ha ha'
    have h₄ := on_common_arc hd hs hb hy hx hz he hb' hb''
    rcases le_total (mu a) (mu b) with h|h
    · exfalso
      apply h₁
      unfold observedOrder
      rw [h₃,h₄]
      exact reach_arc hy _ le_rfl h
    · exfalso
      apply h₂
      unfold observedOrder
      rw [h₄,h₃]
      exact reach_arc hy _ le_rfl h
  · let δ := (offset Y (event y) - offset Y (event x))/2
    have hh : 0 < δ := half_pos (sub_pos.mpr hl)
    have h₃ : offset Y (event (elevate y (-δ))) = offset Y (event y)-δ := by
      change nu y + -δ - trans (event y) ⬝ᵥ deriv Y (mu y) / 2 =
        nu y - trans (event y) ⬝ᵥ deriv Y (mu y) / 2 - δ
      ring
    have h₄ : offset Y (event (elevate x δ)) = offset Y (event x)+δ := by
      change nu x + δ - trans (event x) ⬝ᵥ deriv Y (mu x) / 2 =
        nu x - trans (event x) ⬝ᵥ deriv Y (mu x) / 2 + δ
      ring
    refine ⟨δ,hh,reach_between hy hu hx hz ?_,reach_between hy hu hx hz ?_⟩
    · rw [h₃]
      unfold δ
      linarith
    · rw [h₄]
      unfold δ
      linarith

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D : ℝ → Mat n} {x y : Record S}
  {p q : Point n} {δ : ℝ}

def verticalShift (p : Point n) (b : ℝ) := co (p u) (p v+b) (trans p)

def glideData (p q : Point n) (z : Point n × Point n) : Glide n :=
  let c := (z.2 u-z.1 u)/(q u-p u)
  let H := (q u-p u)⁻¹ • (trans z.2-trans z.1-(trans q-trans p))
  let m := (z.2 v-z.1 v - c⁻¹*(q v - p v + H ⬝ᵥ (trans q-trans p)))/(q u-p u)
  ((c,z.1 u - c * p u,m),H,trans z.1 - trans p - p u • H)

theorem glideData_cont (h : p u < q u) (r s : ℝ) :
    ContinuousAt (glideData p q) (verticalShift p r,verticalShift q s) := by
  have hc : Continuous (trans (n := n)) := continuous_pi fun i => continuous_apply (w i)
  have he : Continuous (fun z : Point n × Point n => trans z.1) := hc.comp continuous_fst
  have hf : Continuous (fun z : Point n × Point n => trans z.2) := hc.comp continuous_snd
  have ht : Continuous (fun z : Point n × Point n =>
      (q u-p u)⁻¹ • (trans z.2-trans z.1-(trans q-trans p))) :=
    (continuous_const (y := (q u-p u)⁻¹)).smul
      ((hf.sub he).sub (continuous_const (y := trans q-trans p)))
  have h₀ : (verticalShift q s u - verticalShift p r u) / (q u-p u) ≠ 0 := by
    change (q u-p u)/(q u-p u) ≠ 0
    rw [div_self (sub_pos.mpr h).ne']
    exact one_ne_zero
  have hw := (ht.dotProduct (continuous_const (y := trans q-trans p)))
  unfold glideData
  fun_prop (disch := assumption)

theorem glideData_base (h : p u < q u) (r s : ℝ) :
    glideData p q (verticalShift p r,verticalShift q s) =
      ((1,0,(s-r)/(q u-p u)),0,0) := by
  simp [glideData,verticalShift,co,trans_co,div_self (sub_pos.mpr h).ne']
  ring

theorem glideData_exact (h : p u < q u) (z : Point n × Point n) :
    ∃ b, glide (glideData p q z) b p = z.1 ∧ glide (glideData p q z) b q = z.2 := by
  let c := (z.2 u-z.1 u)/(q u-p u)
  let d := z.1 u - c*p u
  let H := (q u-p u)⁻¹ • (trans z.2-trans z.1-(trans q-trans p))
  let X := trans z.1 - trans p - p u • H
  let m := (z.2 v-z.1 v - c⁻¹*(q v - p v + H ⬝ᵥ (trans q-trans p)))/(q u-p u)
  let b := z.1 v-c⁻¹*(p v + H ⬝ᵥ trans p)-m*p u
  have hc : c*(q u-p u) = z.2 u-z.1 u := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  have hm : m*(q u-p u) = z.2 v-z.1 v - c⁻¹*(q v - p v + H ⬝ᵥ (trans q-trans p)) :=
    div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  rw [dotProduct_sub] at hm
  have hh : (q u-p u) • H = trans z.2-trans z.1-(trans q-trans p) :=
    smul_inv_smul₀ (sub_pos.mpr h).ne' _
  rw [sub_smul] at hh
  have hx : trans q + q u • H + X = trans z.2 := by
    unfold X
    calc
      _ = trans q + (q u • H - p u • H) + trans z.1 - trans p := by abel
      _ = _ := by rw [hh]; abel
  refine ⟨b,?_⟩
  change glide ((c,d,m),H,X) b p = z.1 ∧ glide ((c,d,m),H,X) b q = z.2
  rw [glide_eq,glide_eq,show c*p u+d = z.1 u by unfold d; ring,
    show c⁻¹*(p v + H ⬝ᵥ trans p)+m*p u+b = z.1 v by unfold b; ring,
    show trans p+p u • H+X = trans z.1 by unfold X; abel,
    show c*q u+d = z.2 u by unfold d; linarith,
    show c⁻¹*(q v + H ⬝ᵥ trans q)+m*q u+b = z.2 v by unfold b; linarith,hx,
    co_trans,co_trans]
  exact ⟨rfl,rfl⟩

theorem Reach.robust (h : Reach (g D) p q) (hd : Continuous D)
    (hu : p u < q u) {r s : ℝ} (hs : r < s) :
    ∀ᶠ z : Point n × Point n in 𝓝 (verticalShift p r,verticalShift q s), Reach (g D) z.1 z.2 := by
  have ht := (glideData_cont hu r s).tendsto
  rw [glideData_base hu] at ht
  have hm := div_pos (sub_pos.mpr hs) (sub_pos.mpr hu)
  filter_upwards [ht.eventually (h.glide hd hm)] with z hz
  obtain ⟨b,hp,hq⟩ := glideData_exact hu z
  exact hp ▸ hq ▸ hz b

def coordinates (n : ℕ) : (FieldVec n × Label) ≃ₜ Point n where
  toFun := fun z => atLabel z.1 z.2
  invFun := fun p => (trans p,(p u,p v))
  left_inv := fun _ => rfl
  right_inv := co_trans
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i with
    | u => exact continuous_snd.fst
    | v => exact continuous_snd.snd
    | w i => exact (continuous_apply i).comp continuous_fst
  continuous_invFun := (continuous_pi fun i => continuous_apply (w i)).prodMk
    ((continuous_apply u).prodMk (continuous_apply v))

theorem event_embedding (S : Set (FieldVec n)) :
    Topology.IsEmbedding (event (S := S)) :=
  (coordinates n).isEmbedding.comp (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id)

theorem event_cont (S : Set (FieldVec n)) : Continuous (event (S := S)) :=
  (event_embedding S).continuous

theorem observedOrder.robust_left (h : observedOrder D x y) (hd : Continuous D)
    (hu : mu x < mu y) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 x, observedOrder D z (elevate y δ) := by
  have hh := Reach.robust h hd hu hδ
  have hp : verticalShift (event x) 0 = event x := by rw [verticalShift,add_zero,co_trans]
  rw [hp] at hh
  exact ((event_cont S).continuousAt.tendsto.prodMk_nhds tendsto_const_nhds).eventually hh

theorem observedOrder.robust_right (h : observedOrder D x y) (hd : Continuous D)
    (hu : mu x < mu y) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 y, observedOrder D (elevate x (-δ)) z := by
  have hh := Reach.robust h hd hu (neg_lt_zero.mpr hδ)
  have hp : verticalShift (event y) 0 = event y := by rw [verticalShift,add_zero,co_trans]
  rw [hp] at hh
  exact (tendsto_const_nhds.prodMk_nhds (event_cont S).continuousAt.tendsto).eventually hh

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D B E : ℝ → Mat n} {x y : Record S}

theorem observedOrder.phase (h : observedOrder D x y) : mu x ≤ mu y :=
  Reach.u_le h

theorem observedOrder.eq_on (hh : EqOn D E (Icc (mu x) (mu y))) :
    observedOrder D x y ↔ observedOrder E x y := reach_eq_on hh

theorem Forked.eq_on (h : Forked (observedOrder D) x y)
    (hh : EqOn D E (Icc (mu x) (mu y))) : Forked (observedOrder E) x y := by
  obtain ⟨hr,a,b,ha,ha',hb,hb',h₁,h₂⟩ := h
  have he {z w : Record S} (hl : mu x ≤ mu z) (hu : mu w ≤ mu y) :
      observedOrder D z w ↔ observedOrder E z w :=
    observedOrder.eq_on (hh.mono (Icc_subset_Icc hl hu))
  exact ⟨(observedOrder.eq_on hh).mp hr,a,b,(he le_rfl ha'.phase).mp ha,
    (he ha.phase le_rfl).mp ha',(he le_rfl hb'.phase).mp hb,
    (he hb.phase le_rfl).mp hb',mt (he ha.phase hb'.phase).mpr h₁,
    mt (he hb.phase ha'.phase).mpr h₂⟩

theorem Forked.near_slack (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ U ∈ 𝓝 r, ∀ x y : Record S, mu x ∈ U → mu y ∈ U → Forked (observedOrder D) x y →
      ∃ δ > 0, observedOrder D x (elevate y (-δ)) ∧ observedOrder D (elevate x δ) y := by
  obtain ⟨l,u,E,hr,he,ht,hf,hi⟩ := patch_model hd hs r
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  refine ⟨Ioo l u,Ioo_mem_nhds hr.1 hr.2,?_⟩
  intro x y hx hy h
  have hh : EqOn D E (Icc (mu x) (mu y)) := hi.mono (Icc_subset_Ioo hx.1 hy.2)
  obtain ⟨δ,hδ,h₁,h₂⟩ := (h.eq_on hh).slack he ht hb hf
  exact ⟨δ,hδ,(observedOrder.eq_on (x := x) (y := elevate y (-δ)) hh).mpr h₁,
    (observedOrder.eq_on (x := elevate x δ) (y := y) hh).mpr h₂⟩

def RichBefore {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ z : ℕ → X, (∀ k, R x (z k) ∧ R (z k) y) ∧ ∀ k, Forked R (z k) (z (k+1))

def RichAfter {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ z : ℕ → X, (∀ k, R x (z k) ∧ R (z k) y) ∧ ∀ k, Forked R (z (k+1)) (z k)

theorem RichBefore.allowance (h : RichBefore (observedOrder D) x y)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    ∃ a b δ, 0 < δ ∧ observedOrder D x a ∧ observedOrder D a (elevate b (-δ)) ∧
      observedOrder D b y ∧ mu b < mu y := by
  obtain ⟨z,hz,hk⟩ := h
  have hm : Monotone (fun k => mu (z k)) :=
    monotone_nat_of_le_succ (fun k => (hk k).phase.le)
  have hb : BddAbove (range (fun k => mu (z k))) :=
    ⟨mu y,forall_mem_range.mpr fun k => (hz k).2.phase⟩
  have ht := tendsto_atTop_ciSup hm hb
  obtain ⟨U,hu,hU⟩ := Forked.near_slack (S := S) hd hs (⨆ k, mu (z k))
  have he : ∀ᶠ k in atTop, mu (z k) ∈ U := ht hu
  obtain ⟨k,ha,hb⟩ := (he.and ((tendsto_add_atTop_nat 1).eventually he)).exists
  obtain ⟨δ,hδ,h₁,_⟩ := hU _ _ ha hb (hk k)
  exact ⟨z k,z (k+1),δ,hδ,(hz k).1,h₁,(hz _).2, (hk (k+1)).phase.trans_le (hz _).2.phase⟩

theorem RichAfter.allowance (h : RichAfter (observedOrder D) x y)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    ∃ a b δ, 0 < δ ∧ observedOrder D x a ∧ observedOrder D (elevate a δ) b ∧
      observedOrder D b y ∧ mu x < mu a := by
  obtain ⟨z,hz,hk⟩ := h
  have hm : Antitone (fun k => mu (z k)) :=
    antitone_nat_of_succ_le (fun k => (hk k).phase.le)
  have hb : BddBelow (range (fun k => mu (z k))) :=
    ⟨mu x,forall_mem_range.mpr fun k => (hz k).1.phase⟩
  have ht := tendsto_atTop_ciInf hm hb
  obtain ⟨U,hu,hU⟩ := Forked.near_slack (S := S) hd hs (⨅ k, mu (z k))
  have he : ∀ᶠ k in atTop, mu (z k) ∈ U := ht hu
  obtain ⟨k,ha,hb⟩ := (he.and ((tendsto_add_atTop_nat 1).eventually he)).exists
  obtain ⟨δ,hδ,_,h₁⟩ := hU _ _ hb ha (hk k)
  exact ⟨z (k+1),z k,δ,hδ,(hz _).1,h₁,(hz _).2,(hz _).1.phase.trans_lt (hk (k+1)).phase⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D B E : ℝ → Mat n} {x y : Record S}
  {l r a b M : ℝ}

theorem finite_fork (hu : mu x < mu y) (hf : FiniteFlight D (mu x) (mu y))
    (h : flight (Reach (g D)) (mu x) (mu y) x.1 y.1 < nu y - nu x) :
    Forked (observedOrder D) x y := by
  let k := flight (Reach (g D)) (mu x) (mu y) x.1 y.1
  let A := relocate x (mu x,nu y-k)
  let B := relocate y (mu y,nu x+k)
  have he (v w : ℝ) : observedOrder D (relocate x (mu x,v)) (relocate y (mu y,w)) ↔
      k ≤ w-v := hf x.1 y.1 v w
  have hh : k < nu y - nu x := h
  refine ⟨(he (nu x) (nu y)).mpr hh.le,A,B,?_,?_,?_,?_,?_,?_⟩
  · exact (vertical_iff_all D x.1 (mu x) (nu x) (nu y-k)).mpr (by linarith)
  · exact (he (nu y-k) (nu y)).mpr (by linarith)
  · exact (he (nu x) (nu x+k)).mpr (by linarith)
  · exact (vertical_iff_all D y.1 (mu y) (nu x+k) (nu y)).mpr (by linarith)
  · exact fun hr => (show ¬ k ≤ (nu x+k) - (nu y-k) by linarith) ((he _ _).mp hr)
  · exact fun hr => hu.not_ge hr.phase

def fixedLine (x : Record S) (M t : ℝ) : Record S :=
  relocate x (t,nu x+M*(t-mu x))

theorem fixedLine_self (x : Record S) (M : ℝ) : fixedLine x M (mu x) = x := by
  simp [fixedLine,relocate,mu,nu,event,atLabel,co]

theorem fixedLine_cont (x : Record S) (M : ℝ) :
    Continuous (fun t => event (fixedLine x M t)) :=
  (c1_co (U := id) (V := fun t => nu x + M*(t-mu x)) (y := fun _ => x.1.val) contDiff_id (contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const))) contDiff_const).continuous

theorem fixedLine_cost (x : Record S) (hab : a < b)
    (hM : ∀ t ∈ Icc a b, profile D (co t 0 x.1.val) ≤ 2*M) :
    observedOrder D (fixedLine x M a) (fixedLine x M b) := by
  let P (t : ℝ) := event (fixedLine x M t)
  have hc : ContDiff ℝ 1 P := c1_co (U := id) (V := fun t => nu x + M*(t-mu x)) (y := fun _ => x.1.val) contDiff_id (contDiff_const.add
    (contDiff_const.mul (contDiff_id.sub contDiff_const))) contDiff_const
  refine ⟨a,b,P,hab.le,rfl,rfl,hc.contDiffOn.absolutelyContinuousOnInterval,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  have hm : HasDerivAt (fun t : ℝ => nu x + M*(t-mu x)) M t := by
    simpa using (((hasDerivAt_id' t).sub_const (mu x)).const_mul M).const_add (nu x)
  refine ⟨co 1 M 0,point_rate_iff.mpr ⟨hasDerivAt_id' t,hm,hasDerivAt_const t x.1.val⟩,
    zero_le_one,?_,fun h => (one_ne_zero h).elim⟩
  have hh : profile D (P t) ≤ 2*M := hM t ht
  simp only [pair_formula,co,trans_co,zero_dotProduct]
  linarith

theorem local_line (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (x : Record S) :
    ∃ (M l r : ℝ), l < mu x ∧ mu x < r ∧
      ∀ a b, l < a → a < b → b < r →
      Forked (observedOrder D) (fixedLine x M a) (fixedLine x M b) := by
  obtain ⟨U,hu,hU⟩ := finite_flight_near hd hs (mu x)
  let F (t : ℝ) := profile D (co t 0 x.1.val)
  have hc : Continuous F :=
    ((continuous_const.dotProduct (hd.matrix_mulVec continuous_const)).neg)
  let K := F (mu x) + 1
  have hk : ∀ᶠ t in 𝓝 (mu x), F t < K :=
    hc.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨l,r,hr,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu hk)
  refine ⟨K/2+1,l,r,hr.1,hr.2,?_⟩
  intro a b hl hab ha
  have ho : Icc a b ⊆ U ∩ {t | F t < K} := (Icc_subset_Ioo hl ha).trans hi
  have hf := hU _ (ho (left_mem_Icc.mpr hab.le)).1 _ (ho (right_mem_Icc.mpr hab.le)).1 hab
  have hw : observedOrder D (fixedLine x (K/2) a) (fixedLine x (K/2) b) :=
    fixedLine_cost x hab (fun t ht => by
      change F t ≤ 2 * (K/2)
      linarith [(show F t < K from (ho ht).2)])
  have h₁ := (hf x.1 x.1 (nu (fixedLine x (K/2) a)) (nu (fixedLine x (K/2) b))).mp hw
  refine finite_fork hab hf ?_
  apply h₁.trans_lt
  change nu x + K/2*(b-mu x) - (nu x + K/2*(a-mu x)) <
    nu x + (K/2+1)*(b-mu x) - (nu x + (K/2+1)*(a-mu x))
  linarith

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

section
variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
  {F : X → Y} {p q : X}

theorem Forked.map (h : Forked R p q) (e : ∀ a b, R a b ↔ S (F a) (F b)) :
    Forked S (F p) (F q) := by
  obtain ⟨hp,a,b,ha,ha',hb,hb',h₁,h₂⟩ := h
  exact ⟨(e _ _).mp hp,F a,F b,(e _ _).mp ha,(e _ _).mp ha',(e _ _).mp hb,(e _ _).mp hb',
    mt (e _ _).mpr h₁,mt (e _ _).mpr h₂⟩

theorem RichBefore.map (h : RichBefore R p q) (e : ∀ a b, R a b ↔ S (F a) (F b)) :
    RichBefore S (F p) (F q) := by
  obtain ⟨z,hz,hk⟩ := h
  exact ⟨F ∘ z,fun k => ⟨(e _ _).mp (hz k).1,(e _ _).mp (hz k).2⟩,fun k => (hk k).map e⟩

theorem RichAfter.map (h : RichAfter R p q) (e : ∀ a b, R a b ↔ S (F a) (F b)) :
    RichAfter S (F p) (F q) := by
  obtain ⟨z,hz,hk⟩ := h
  exact ⟨F ∘ z,fun k => ⟨(e _ _).mp (hz k).1,(e _ _).mp (hz k).2⟩,fun k => (hk k).map e⟩

theorem rich_line {p q : ℝ} (h : p < q) (L : ℝ → X)
    (hl : ∀ a b, p ≤ a → a < b → b ≤ q → Forked R (L a) (L b)) :
    RichBefore R (L p) (L q) ∧ RichAfter R (L p) (L q) := by
  let z : ℕ → ℝ := Nat.rec ((p+q)/2) (fun _ x => (x+q)/2)
  have hz (k : ℕ) : p < z k ∧ z k < q := by
    induction k with
    | zero => change p < (p+q)/2 ∧ (p+q)/2 < q; constructor <;> linarith
    | succ k ih =>
      change p < (z k+q)/2 ∧ (z k+q)/2 < q
      constructor <;> linarith [ih.1,ih.2]
  have hs (k : ℕ) : z k < z (k+1) := by
    change z k < (z k+q)/2
    linarith [(hz k).2]
  constructor
  · exact ⟨L ∘ z,fun k => ⟨(hl _ _ le_rfl (hz k).1 (hz k).2.le).1,
      (hl _ _ (hz k).1.le (hz k).2 le_rfl).1⟩,
      fun k => hl _ _ (hz k).1.le (hs k) (hz (k+1)).2.le⟩
  · refine ⟨fun k => L (p+q-z k),?_,?_⟩
    · intro k
      have ht := hz k
      exact ⟨(hl _ _ le_rfl (by linarith [ht.2]) (by linarith [ht.1])).1,
        (hl _ _ (by linarith [ht.2]) (by linarith [ht.1]) le_rfl).1⟩
    · intro k
      exact hl _ _ (by linarith [(hz (k+1)).2]) (by linarith [hs k]) (by linarith [(hz k).1])

end

variable {n : ℕ} {S : Set (FieldVec n)} {D : ℝ → Mat n} {l r M : ℝ} {x : Record S}

theorem rich_around (hl : l < mu x) (hr : mu x < r)
    (hf : ∀ a b, l < a → a < b → b < r →
      Forked (observedOrder D) (fixedLine x M a) (fixedLine x M b)) :
    (∀ᶠ s in 𝓝[<] (mu x), RichBefore (observedOrder D) (fixedLine x M s) x) ∧
    (∀ᶠ t in 𝓝[>] (mu x), RichAfter (observedOrder D) x (fixedLine x M t)) := by
  constructor
  · have hs : ∀ᶠ s in 𝓝[<] (mu x), s < mu x := self_mem_nhdsWithin
    filter_upwards [hs,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)] with s hst hu
    have hh := (rich_line hst (fixedLine x M)
      (fun a b ha hab hb => hf a b (lt_of_lt_of_le hu ha) hab (hb.trans_lt hr))).1
    rwa [fixedLine_self] at hh
  · have ht : ∀ᶠ t in 𝓝[>] (mu x), mu x < t := self_mem_nhdsWithin
    filter_upwards [ht,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t hst hu
    have hh := (rich_line hst (fixedLine x M)
      (fun a b ha hab hb => hf a b (hl.trans_le ha) hab (lt_of_le_of_lt hb hu))).2
    rwa [fixedLine_self] at hh

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {p q : Point n} {y : ℝ → FieldVec n}

def conePatch (B : ℝ → Mat n) (p q : Point n) (y : ℝ → FieldVec n) (R : ℝ) :
    Set (ℝ × FieldVec n) :=
  {z | 1 < 2 * (z.2 ⬝ᵥ residual B y z.1) ∧
    height B q - barrier B y p + y z.1 ⬝ᵥ residual B y z.1 < R}

theorem patch_open (hd : Continuous D) (hb : WholeBeam B D)
    (hy : GlobalField D y) (R : ℝ) :
    IsOpen (conePatch B p q y R) := by
  have hw : Continuous (fun z : ℝ × FieldVec n => residual B y z.1) :=
    (residual_C1 hd hb hy).continuous.comp continuous_fst
  exact (isOpen_lt (continuous_const (y := 1))
    ((continuous_const (y := (2:ℝ))).mul (continuous_snd.dotProduct hw))).inter
    (isOpen_lt ((continuous_const (y := height B q - barrier B y p)).add
      ((hy.1.continuous.comp continuous_fst).dotProduct hw)) (continuous_const (y := R)))

theorem uniform_patch (hd : Continuous D) (hb : WholeBeam B D) (p q : Point n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (p u) (q u), ∀ x : FieldVec n, ‖x‖ = 1 →
      ∃ y, GlobalField D y ∧ (t,x) ∈ conePatch B p q y R := by
  let S := {y : ℝ → FieldVec n // GlobalField D y}
  let U (R : ℝ) := ⋃ y : S, conePatch B p q y.1 R
  let K := Icc (p u) (q u) ×ˢ Metric.sphere (0 : FieldVec n) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have ho : ∀ R, IsOpen (U R) := fun R =>
    isOpen_iUnion fun y => patch_open hd hb y.2 R
  have hm : Monotone U := by
    intro a b hab z hz
    obtain ⟨y,hz⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨y,hz.1,hz.2.trans_le hab⟩
  have hc : K ⊆ ⋃ R, U R := by
    rintro ⟨t,x⟩ ⟨_,hx⟩
    have hh : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
    have hpos : x ⬝ᵥ x ≠ 0 := mt dotProduct_self_eq_zero.mp hn
    obtain ⟨y,hy,h₀,h₁⟩ := field_initial hd t 0 ((x ⬝ᵥ x)⁻¹ • x)
    refine mem_iUnion.mpr ⟨height B q - barrier B y p + 1,
      mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩⟩
    change (t,x) ∈ conePatch B p q y _
    simp [conePatch,Parallel.residual,h₀,h₁,dotProduct_smul,hpos]
  obtain ⟨R,hR⟩ := hK.elim_directed_cover U ho hc hm.directed_le
  refine ⟨max R 0,le_max_right _ _,fun t ht x hx => ?_⟩
  have hk : (t,x) ∈ K := ⟨ht,by simpa [Metric.mem_sphere] using hx⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hm (le_max_left R 0) (hR hk))
  exact ⟨y,y.2,hy⟩

theorem transverse_bound (hd : Continuous D) (hb : WholeBeam B D) (p q : Point n) :
    ∃ R : ℝ, ∀ z ∈ diamond (g D) p q, ‖trans z‖ ≤ R := by
  obtain ⟨R,hR,hr⟩ := uniform_patch hd hb p q
  refine ⟨R,?_⟩
  rintro z ⟨hp,hq⟩
  by_cases hn : trans z = 0
  · simpa [hn] using hR
  have hpos := norm_pos_iff.mpr hn
  obtain ⟨y,hy,h₀,h₁⟩ := hr (z u) ⟨hp.u_le,hq.u_le⟩ (‖trans z‖⁻¹ • trans z)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne'])
  simp only [smul_dotProduct,smul_eq_mul] at h₀
  have h₂ : ‖trans z‖ < 2 * (trans z ⬝ᵥ residual B y (z u)) := by
    rw [← div_eq_inv_mul,← mul_div_assoc,one_lt_div hpos] at h₀
    exact h₀
  have h₃ := hp.barrier_le hd hb hy
  unfold barrier at h₃
  change height B q - barrier B y p + y (z u) ⬝ᵥ residual B y (z u) < R at h₁
  unfold barrier at h₁
  linarith [hq.height_le hd hb]

def unheight (B : ℝ → Mat n) (z : ℝ × ℝ × FieldVec n) : Point n :=
  co z.1 ((z.2.1 + z.2.2 ⬝ᵥ (B z.1 *ᵥ z.2.2))/2) z.2.2

theorem unheight_cont (hb : WholeBeam B D) : Continuous (unheight B) := by
  apply continuous_pi
  intro i
  cases i with
  | u => exact continuous_fst
  | v =>
    have hx : Continuous (fun z : ℝ × ℝ × FieldVec n => z.2.2) :=
      continuous_snd.snd
    exact (continuous_snd.fst.add (hx.dotProduct
      ((hb.cont.comp continuous_fst).matrix_mulVec hx))).div_const 2
  | w i => exact (continuous_apply i).comp continuous_snd.snd

theorem compact_of_beam (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    CompactDiamonds (g D) := by
  intro p q
  obtain ⟨R,hr⟩ := transverse_bound hd hb p q
  let K := Icc (p u) (q u) ×ˢ Icc (height B p) (height B q) ×ˢ
    Metric.closedBall (0 : FieldVec n) R
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine (hk.image (unheight_cont hb)).of_isClosed_subset (diamond_closed hd hb ha p q) ?_
  rintro z ⟨hp,hq⟩
  refine ⟨(z u,height B z,trans z),⟨⟨hp.u_le,hq.u_le⟩,
    ⟨hp.height_le hd hb,hq.height_le hd hb⟩,?_⟩,?_⟩
  · simpa [Metric.mem_closedBall] using hr z ⟨hp,hq⟩
  · simp only [unheight,height]
    rw [sub_add_cancel,mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num),co_trans]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {G inv : MetricField n} {a b : ℝ}

theorem conjugate_noncompact (hd : Continuous D) (hc : Conjugate D a b) :
    ¬ IsCompact (diamond (g D) (axis n a) (axis n b)) := by
  obtain ⟨hab,Y,hY,h₀,h₁,i,t,ht,hne⟩ := hc
  obtain ⟨y,hy,he⟩ := hY.extend hd hab
  have hn : y t i ≠ 0 := by rw [he t ht i]; exact hne
  have ha : y a = 0 := funext fun j => (he a (left_mem_Icc.mpr hab.le) j).trans (h₀ j)
  have hb : y b = 0 := funext fun j => (he b (right_mem_Icc.mpr hab.le) j).trans (h₁ j)
  let Z (c : ℝ) := arc (fun s => c • y s) 0 0
  have hm (c : ℝ) : Z c t ∈ diamond (g D) (axis n a) (axis n b) := by
    have hu : Z c a = axis n a := by simp [Z,arc,axis,ha]
    have hv : Z c b = axis n b := by simp [Z,arc,axis,hb]
    rw [← hu,← hv]
    exact ⟨reach_arc (hy.smul c) 0 le_rfl ht.1,reach_arc (hy.smul c) 0 le_rfl ht.2⟩
  intro hk
  obtain ⟨z,_,hz⟩ := hk.exists_isMaxOn ⟨_,hm 0⟩ (continuous_apply (w i)).continuousOn
  have hl : (z (w i) + 1)/(y t i) * y t i ≤ z (w i) := hz (hm _)
  rw [div_mul_cancel₀ _ hn] at hl
  linarith

theorem compact_diamonds_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    CompactDiamonds (g D) ↔ ∀ a b, ¬ Conjugate D a b := by
  refine ⟨fun hk _ _ hc => conjugate_noncompact hd hc (hk _ _),fun ha => ?_⟩
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  exact compact_of_beam hd hb ha

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {p q z : Point n}

theorem shrinking_diamonds (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) {V : Set (Point n)} (hv : IsOpen V) (hz : z ∈ V)
    (p q : Point n) :
    ∀ᶠ w : Point n × Point n in 𝓝 (z,z),
      Reach (g D) p w.1 → Reach (g D) w.2 q → diamond (g D) w.1 w.2 ⊆ V := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  have hc := reach_closed hd hb ha
  obtain ⟨_,htr,han⟩ := reach_order hd hb ha
  let K := diamond (g D) p q \ V
  have hk : IsCompact K := ((compact_diamonds_iff hd hs).mpr ha p q).diff hv
  let U := {w : (Point n × Point n) × Point n |
    Reach (g D) w.1.1 w.2 ∧ Reach (g D) w.2 w.1.2}
  have hu : IsClosed U :=
    (hc.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hc.preimage (continuous_snd.prodMk continuous_fst.snd))
  have hh (r : Point n) (hr : r ∈ K) : ((z,z),r) ∈ Uᶜ := by
    intro he
    have eq : r = z := han r z he.2 he.1
    exact hr.2 (eq.symm ▸ hz)
  filter_upwards [compact_eventually hk hu.isOpen_compl hh] with w hw
  intro hp hq r hr
  by_contra hn
  have hm : r ∈ K := ⟨⟨htr _ _ _ hp hr.1,htr _ _ _ hr.2 hq⟩,hn⟩
  exact hw r hm hr

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

def ThreeLinks {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ a b, R x a ∧ R a b ∧ R b y

def orderBox {X : Type*} (R : X → X → Prop) (a b : X) : Set X :=
  {z | ThreeLinks R a z ∧ ThreeLinks R z b}

variable {n : ℕ} {S : Set (FieldVec n)} {D B E : ℝ → Mat n} {x y : Record S}
  {l r M : ℝ}

theorem ThreeLinks.phase (h : ThreeLinks (observedOrder D) x y) : mu x ≤ mu y := by
  obtain ⟨_,_,ha,hb,hc⟩ := h
  exact ha.phase.trans (hb.phase.trans hc.phase)

theorem ThreeLinks.collapse (h : ThreeLinks (observedOrder D) x y)
    (hi : EqOn D E (Icc (mu x) (mu y))) (hc : CausalOrder (g E)) :
    observedOrder E x y := by
  obtain ⟨a,b,ha,hb,hr⟩ := h
  have he {s t : Record S} (h : observedOrder D s t) (hs : mu x ≤ mu s) (ht : mu t ≤ mu y) :
      observedOrder E s t := (observedOrder.eq_on (hi.mono (Icc_subset_Icc hs ht))).mp h
  exact hc.2.1 _ _ _ (he ha le_rfl (hb.phase.trans hr.phase))
    (hc.2.1 _ _ _ (he hb ha.phase hr.phase) (he hr (ha.phase.trans hb.phase) le_rfl))

theorem orderBox_collapse (hi : EqOn D E (Icc (mu x) (mu y))) (hc : CausalOrder (g E)) :
    orderBox (observedOrder D) x y ⊆ event ⁻¹' diamond (g E) (event x) (event y) := by
  rintro z ⟨h₁,h₂⟩
  exact ⟨h₁.collapse (hi.mono (Icc_subset_Icc le_rfl h₂.phase)) hc,
    h₂.collapse (hi.mono (Icc_subset_Icc h₁.phase le_rfl)) hc⟩

theorem has_small_box (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (x : Record S)
    {V : Set (Point n)} (hv : IsOpen V) (hx : event x ∈ V) :
    ∃ a b, RichBefore (observedOrder D) a x ∧ RichAfter (observedOrder D) x b ∧
      orderBox (observedOrder D) a b ⊆ event ⁻¹' V := by
  obtain ⟨l,r,E,hr,he,ht,hf,hi⟩ := patch_model hd hs (mu x)
  obtain ⟨A,hl,hu,ha,hb,hL⟩ := local_line hd hs x
  obtain ⟨B,hB⟩ := (whole_iff_disconjugate he ht).mpr hf
  have hc := reach_order he hB hf
  obtain ⟨s,h₁,h₂⟩ := exists_between (max_lt hr.1 ha)
  obtain ⟨t,h₃,h₄⟩ := exists_between (lt_min hr.2 hb)
  let L (w : ℝ) := fixedLine x A w
  have hm (a b : ℝ) (ha : s ≤ a) (hb : b ≤ t) (hab : a < b) :
      observedOrder E (L a) (L b) := by
    have hh := max_lt_iff.mp h₁
    have hw := lt_min_iff.mp h₄
    have hp : EqOn D E (Icc (mu (L a)) (mu (L b))) :=
      hi.mono (Icc_subset_Ioo (hh.1.trans_le ha) (hb.trans_lt hw.1))
    exact (observedOrder.eq_on hp).mp (hL a b (hh.2.trans_le ha) hab (hb.trans_lt hw.2)).1
  have hk := shrinking_diamonds he ht hf hv hx (event (L s)) (event (L t))
  have hl : Tendsto (fun w : Label => (event (L w.1),event (L w.2)))
      ((𝓝[<] (mu x)) ×ˢ (𝓝[>] (mu x))) (𝓝 (event x,event x)) := by
    have hh := (fixedLine_cont x A).continuousAt (x := mu x) |>.tendsto
    rw [fixedLine_self] at hh
    exact (hh.mono_left nhdsWithin_le_nhds |>.comp tendsto_fst).prodMk_nhds
      (hh.mono_left nhdsWithin_le_nhds |>.comp tendsto_snd)
  obtain ⟨h₅,h₆⟩ := rich_around ha hb hL
  have hu : ∀ᶠ a in 𝓝[<] (mu x), s < a ∧ a < mu x :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₂)) self_mem_nhdsWithin
  have hv : ∀ᶠ b in 𝓝[>] (mu x), mu x < b ∧ b < t :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₃))
  obtain ⟨⟨a,b⟩,hK,⟨hₐ,hₐ'⟩,⟨hᵦ,hᵦ'⟩⟩ :=
    ((hl.eventually hk).and ((tendsto_fst.eventually (hu.and h₅)).and
      (tendsto_snd.eventually (hv.and h₆)))).exists
  have h₇ := hm s a le_rfl (hₐ.2.trans h₃).le hₐ.1
  have h₈ := hm b t (h₂.trans hᵦ.1).le le_rfl hᵦ.2
  have hi' : EqOn D E (Icc (mu (L a)) (mu (L b))) :=
    hi.mono (Icc_subset_Ioo ((max_lt_iff.mp h₁).1.trans hₐ.1)
      (hᵦ.2.trans (lt_min_iff.mp h₄).1))
  exact ⟨L a,L b,hₐ',hᵦ',(orderBox_collapse hi' hc).trans
    (preimage_mono (hK h₇ h₈))⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

def orderNeighborhood {X : Type*} (R : X → X → Prop) (x : X) (U : Set X) : Prop :=
  ∃ a b, RichBefore R a x ∧ RichAfter R x b ∧ orderBox R a b ⊆ U

theorem orderNeighborhood.preimage {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
    (F : X ≃ Y) (he : ∀ a b, R a b ↔ S (F a) (F b))
    (x : X) {U : Set Y} (h : orderNeighborhood S (F x) U) :
    orderNeighborhood R x (F ⁻¹' U) := by
  obtain ⟨a,b,ha,hb,hU⟩ := h
  have hh (u v : Y) : S u v ↔ R (F.symm u) (F.symm v) := by
    simpa using (he (F.symm u) (F.symm v)).symm
  have h₁ := ha.map hh
  have h₂ := hb.map hh
  rw [F.symm_apply_apply] at h₁ h₂
  have hm {p q : X} (hp : ThreeLinks R p q) : ThreeLinks S (F p) (F q) := by
    obtain ⟨r,s,hu,hv,hw⟩ := hp
    exact ⟨F r,F s,(he _ _).mp hu,(he _ _).mp hv,(he _ _).mp hw⟩
  refine ⟨F.symm a,F.symm b,h₁,h₂,?_⟩
  rintro y ⟨hy,hz⟩
  exact hU (show F y ∈ orderBox S a b from ⟨by simpa using hm hy,by simpa using hm hz⟩)

variable {n m : ℕ} {S : Set (FieldVec n)} {T : Set (FieldVec m)}
  {D : ℝ → Mat n} {E : ℝ → Mat m}

theorem order_nhds_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (x : Record S) (U : Set (Record S)) :
    U ∈ 𝓝 x ↔ orderNeighborhood (observedOrder D) x U := by
  constructor
  · intro hu
    rw [(event_embedding S).toIsInducing.nhds_eq_comap x] at hu
    obtain ⟨V,hv,hsub⟩ := hu
    obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hv
    obtain ⟨a,b,ha,hb,hc⟩ := has_small_box hd hs x ho hx
    exact ⟨a,b,ha,hb,hc.trans ((preimage_mono hw).trans hsub)⟩
  · rintro ⟨a,b,ha,hb,hU⟩
    obtain ⟨s,t,δ,hδ,ha₀,ha₁,ha₂,ha₃⟩ := ha.allowance hd hs
    obtain ⟨v,w,ε,hε,hb₀,hb₁,hb₂,hb₃⟩ := hb.allowance hd hs
    have hc : ∀ᶠ z in 𝓝 x, z ∈ U := by
      filter_upwards [ha₂.robust_right hd ha₃ hδ,hb₀.robust_left hd hb₃ hε] with z h₁ h₂
      exact hU ⟨⟨s,_,ha₀,ha₁,h₁⟩,⟨_,w,h₂,hb₁,hb₂⟩⟩
    exact hc

def OrderMatch (D : ℝ → Mat n) (E : ℝ → Mat m) (F : Record S ≃ Record T) : Prop :=
  ∀ x y, observedOrder D x y ↔ observedOrder E (F x) (F y)

variable {F : Record S ≃ Record T}

theorem OrderMatch.symm (h : OrderMatch D E F) : OrderMatch E D F.symm := by
  intro x y
  simpa using (h (F.symm x) (F.symm y)).symm

theorem OrderMatch.continuous (h : OrderMatch D E F)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x U hu
  exact (order_nhds_iff hd hs x _).mpr
    (orderNeighborhood.preimage F h x ((order_nhds_iff he ht (F x) _).mp hu))

def OrderMatch.homeomorph (h : OrderMatch D E F)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : Record S ≃ₜ Record T where
  toEquiv := F
  continuous_toFun := h.continuous hd hs he ht
  continuous_invFun := h.symm.continuous he ht hd hs

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {S : Set (FieldVec n)} {T : Set (FieldVec m)}
  {D : ℝ → Mat n} {E : ℝ → Mat m} {F : Record S ≃ Record T}

def imageStation (F : Record S ≃ Record T) (x : ↥S) : ↥T := (F (x,(0,0))).1

theorem same_station [TotallyDisconnectedSpace T] (hf : Continuous F)
    (x : ↥S) (p : Label) : (F (x,p)).1 = imageStation F x := by
  let f (z : Label) := (F (x,z)).1
  have hc : Continuous f := (hf.comp (continuous_const.prodMk continuous_id)).fst
  exact (isPreconnected_range hc).subsingleton (mem_range_self p) (mem_range_self (0,0))

theorem imageStation_left [TotallyDisconnectedSpace S] (hf : Continuous F.symm) (x : ↥S) :
    imageStation F.symm (imageStation F x) = x := by
  have hh := same_station hf (F (x,(0,0))).1 (F (x,(0,0))).2
  rw [Prod.mk.eta,F.symm_apply_apply] at hh
  exact hh.symm

def Permuted (D : ℝ → Mat n) (E : ℝ → Mat m) (σ : ↥S ≃ ↥T) (A : ↥S → Label ≃ₜ Label) : Prop :=
  ∀ (x y : ↥S) (p q : Label), Reach (g D) (atLabel x p) (atLabel y q) ↔
    Reach (g E) (atLabel (σ x) (A x p)) (atLabel (σ y) (A y q))

theorem OrderMatch.sheets [TotallyDisconnectedSpace S] [TotallyDisconnectedSpace T]
    (h : OrderMatch D E F) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ (σ : ↥S ≃ ↥T) (A : ↥S → Label ≃ₜ Label),
      (∀ x p, F (x,p) = (σ x,A x p)) ∧ Permuted D E σ A := by
  have hf := h.continuous hd hs he ht
  have hg := h.symm.continuous he ht hd hs
  let σ : ↥S ≃ ↥T := ⟨imageStation F,imageStation F.symm,imageStation_left hg,
    imageStation_left (F := F.symm) hf⟩
  let f (x : ↥S) (p : Label) := (F (x,p)).2
  let g (x : ↥S) (p : Label) := (F.symm (σ x,p)).2
  have h₁ (x : ↥S) (p : Label) : F (x,p) = (σ x,f x p) :=
    Prod.ext (same_station hf _ _) rfl
  have h₂ (x : ↥S) (p : Label) : F.symm (σ x,p) = (x,g x p) :=
    Prod.ext ((same_station hg _ _).trans (σ.symm_apply_apply _)) rfl
  have hi (x : ↥S) : Function.LeftInverse (g x) (f x) := by
    intro p
    have hh := F.symm_apply_apply (x,p)
    rw [h₁,h₂] at hh
    exact congrArg Prod.snd hh
  have hj (x : ↥S) : Function.RightInverse (g x) (f x) := by
    intro p
    have hh := F.apply_symm_apply (σ x,p)
    rw [h₂,h₁] at hh
    exact congrArg Prod.snd hh
  let A (x : ↥S) : Label ≃ₜ Label := {
    toEquiv := ⟨f x,g x,hi x,hj x⟩
    continuous_toFun := (hf.comp (continuous_const.prodMk continuous_id)).snd
    continuous_invFun := (hg.comp (continuous_const.prodMk continuous_id)).snd }
  refine ⟨σ,A,h₁,?_⟩
  intro x y p q
  have hh := h (x,p) (y,q)
  rw [h₁,h₁] at hh
  exact hh

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {S : Set (FieldVec n)} {T : Set (FieldVec m)}
  {D : ℝ → Mat n} {E : ℝ → Mat m} {F : Record S ≃ Record T}

theorem imageStation_cont (hf : Continuous F) : Continuous (imageStation F) :=
  (hf.comp (continuous_id.prodMk continuous_const)).fst

theorem imageStation_eq {σ : ↥S → ↥T} {A : ↥S → Label → Label}
    (h : ∀ x p, F (x,p) = (σ x,A x p)) : imageStation F = σ := by
  funext x
  exact congrArg Prod.fst (h x (0,0))

theorem stations_forced {σ τ : ↥S → ↥T} {A B : ↥S → Label → Label}
    (h : ∀ x p, F (x,p) = (σ x,A x p)) (k : ∀ x p, F (x,p) = (τ x,B x p)) :
    σ = τ ∧ A = B := by
  refine ⟨(imageStation_eq h).symm.trans (imageStation_eq k),?_⟩
  funext x p
  exact congrArg Prod.snd ((h x p).symm.trans (k x p))

theorem OrderMatch.sites [TotallyDisconnectedSpace S] [TotallyDisconnectedSpace T]
    (h : OrderMatch D E F) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ (σ : ↥S ≃ₜ ↥T) (A : ↥S → Label ≃ₜ Label),
      (∀ x p, F (x,p) = (σ x,A x p)) ∧ Permuted D E σ.toEquiv A := by
  obtain ⟨σ,A,hr,hp⟩ := h.sheets hd hs he ht
  have hc : Continuous σ := by
    have hh := imageStation_cont (h.continuous hd hs he ht)
    rwa [imageStation_eq (σ := σ) (A := fun x => A x) hr] at hh
  have hr' (x : ↥T) (p : Label) : F.symm (x,p) = (σ.symm x,(A (σ.symm x)).symm p) := by
    apply F.symm_apply_eq.mpr
    rw [hr,σ.apply_symm_apply,Homeomorph.apply_symm_apply]
  have hc' : Continuous σ.symm := by
    have hh := imageStation_cont (h.symm.continuous he ht hd hs)
    rwa [imageStation_eq (σ := σ.symm) (A := fun x => (A (σ.symm x)).symm) hr'] at hh
  exact ⟨⟨σ,hc,hc'⟩,A,hr,hp⟩

end Gravity.Plane
end
