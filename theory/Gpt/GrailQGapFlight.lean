import Gpt.GrailQGapRigid

/-! A true temporal gap yields a compact piece, with unchanged
conservation law even at both cutting surfaces. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

def norm3 (v : Vel) := Real.sqrt (a2 v)

lemma norm3_nonneg (v : Vel) : 0 ≤ norm3 v := Real.sqrt_nonneg _
lemma norm3_sq (v : Vel) : (norm3 v)^2 = a2 v := Real.sq_sqrt (a2_pos _)
@[simp] lemma norm3_zero : norm3 0 = 0 := by simp [norm3,a2]
@[simp] lemma norm3_neg (v : Vel) : norm3 (-v) = norm3 v := by simp [norm3,a2]
@[fun_prop] lemma norm3_cont : Continuous norm3 := a2_cont.sqrt
lemma norm3_small (v : Vel) : norm3 v < 1 ↔ a2 v < 1 := by
  rw [norm3,Real.sqrt_lt (a2_pos _) zero_le_one,one_pow]

lemma norm3_sup (v : Vel) : ‖v‖ ≤ norm3 v := by
  rw [pi_norm_le_iff_of_nonneg (norm3_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq ((sq_abs _).trans_le ((coord_sq _ _).trans_eq
    (norm3_sq _).symm)) (norm3_nonneg _)

lemma norm3_mul (s : ℝ) (v : Vel) : norm3 (s • v) = |s| * norm3 v := by
  simp [norm3,a2,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

lemma norm3_add (v u : Vel) : norm3 (v+u) ≤ norm3 v + norm3 u := by
  have hh : (∑ i, v i*u i) ≤ norm3 v * norm3 u := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm3_nonneg _) (norm3_nonneg _))
    rw [mul_pow,norm3_sq,norm3_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
  refine le_of_sq_le_sq ?_ (add_nonneg (norm3_nonneg _) (norm3_nonneg _))
  rw [norm3_sq,add_sq,norm3_sq,norm3_sq]
  have he : a2 (v+u) = a2 v + 2*(∑ i, v i*u i) + a2 u := by
    simp [a2,add_sq,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [he]
  linarith

def Outer (S : Tensor) (c L : ℝ) : Prop :=
  ∀ p : Pt, S p ≠ 0 → norm3 (spatialPart p) ≤ c*|p 0| + L

def Quiet (S : Tensor) (A R : ℝ) : Prop :=
  ∀ p : Pt, R ≤ |p 0| → |p 0| ≤ A*R → S p = 0

def cut (S : Tensor) (R : ℝ) : Tensor := fun p => if |p 0| ≤ R then S p else 0

lemma cut_local {A : ℝ} (hg : Quiet S A R) (hA : 1 < A) (hr : 0 < R) (p : Pt) :
    cut S R =ᶠ[𝓝 p] S ∨ cut S R =ᶠ[𝓝 p] 0 := by
  have hc : Continuous (fun q : Pt => |q 0|) := (continuous_apply _).abs
  rcases le_or_gt |p 0| R with h|h
  · left
    have hu := h.trans_lt (lt_mul_of_one_lt_left hr hA)
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hu)] with q hq
    unfold cut
    split
    · rfl
    rename_i hn
    exact (hg q (le_of_not_ge hn) hq.le).symm
  right
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with q hq
  exact ite_eq_right (not_le_of_gt hq)

lemma cut_valid {A : ℝ} (hg : Quiet S A R) (hA : 1 < A) (hr : 0 < R) (h : C1 S) :
    C1 (cut S R) := by
  intro i j
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  rcases cut_local hg hA hr p with he|he
  · exact (h i j).contDiffAt.congr_of_eventuallyEq
      (he.mono fun _ hh => congrFun (congrFun hh i) j)
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (he.mono fun _ hh => congrFun (congrFun hh i) j)

lemma cut_symm (hs : Symmetric S) (R : ℝ) : Symmetric (cut S R) := by
  intro p i j
  unfold cut
  split
  · exact hs p i j
  rfl

lemma local_partial {T : Tensor} (he : S =ᶠ[𝓝 p] T) (k i j : Fin 4) :
    partialAt S p k i j = partialAt T p k i j := by
  have hc : Continuous (fun t => Function.update p k t) := by
    refine continuous_pi fun i => ?_
    by_cases h : i=k
    · subst i; simp; exact continuous_id
    simp [Function.update_of_ne h]; exact continuous_const
  have ht : Tendsto (fun t => Function.update p k t) (𝓝 (p k)) (𝓝 p) := by
    simpa using hc.tendsto (p k)
  exact (show (fun t => S (Function.update p k t) i j) =ᶠ[𝓝 (p k)]
      (fun t => T (Function.update p k t) i j) from
    (ht.eventually he).mono fun _ hh => congrFun (congrFun hh i) j).deriv_eq

lemma cut_conserved {A : ℝ} (hg : Quiet S A R) (hA : 1 < A) (hr : 0 < R)
    (hc : Conserved S) : Conserved (cut S R) := by
  intro p j
  rcases cut_local hg hA hr p with he|he
  · simp only [local_partial he]
    exact hc p j
  simp only [local_partial he]
  simp [partialAt]

lemma cut_compact (ho : Outer S c L) (hp : 0 ≤ c) (R : ℝ) : Compact (cut S R) := by
  intro i j
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_closedBall (0:Vel) (c*R+L)))
  intro z hz
  change cut S R (flat z) i j ≠ 0 at hz
  rw [cut] at hz
  split at hz
  next ht =>
    have he := ho (flat z) (fun h => hz (congrFun (congrFun h _) _))
    exact ⟨abs_le.mp ht,mem_closedBall_zero_iff.mpr
      ((norm3_sup z.2).trans (he.trans (add_le_add_left (mul_le_mul_of_nonneg_left ht hp) _)))⟩
  exact False.elim (hz rfl)

end Gravity.QEI.Gap

/-! Scale separation transfers the full line test to the cut piece. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

variable {A B δ : ℝ}

def Running (S : Tensor) : Prop :=
  ∀ v : Vel, a2 v < 1 → ∀ b : Vel, Integrable (line S v b) ∧ 0 ≤ amount S v b

def EmptyAt (S : Tensor) (v : Vel) (r N : ℝ) :=
  ∀ u : Vel, norm3 (u-v) < r → ∀ t : ℝ, N ≤ |t| → S (flat (t,t • u)) = 0

def Hit (S : Tensor) (A R : ℝ) :=
  ∃ p : Pt, R ≤ |p 0| ∧ |p 0| ≤ A*R ∧ S p ≠ 0

lemma intercept (ho : Outer S c L) (hp : 0 ≤ c) (hu : norm3 u ≤ M)
    (hx : |t| ≤ R) (he : S (flat (shear u (t,b))) ≠ 0) :
    norm3 b ≤ c*R+L+M*R := by
  have hh := ho _ he
  rw [show spatialPart (flat (shear u (t,b))) = b+t • u from rfl,flat_time] at hh
  change norm3 (b+t • u) ≤ c*|t|+L at hh
  have hd := norm3_add (b+t • u) (-(t • u))
  rw [add_neg_cancel_right,norm3_neg,norm3_mul] at hd
  have hm := (norm3_nonneg u).trans hu
  linarith only [hh,hd,mul_le_mul_of_nonneg_left hx hp,
    mul_le_mul_of_nonneg_left hu (abs_nonneg t),mul_le_mul_of_nonneg_right hx hm]

lemma away {N : ℝ} (hf : EmptyAt S v r N) (hu : norm3 (u-v) < δ)
    (hA : 1 < A) (hr : 0 < R) (hn : N ≤ A*R)
    (hb : 0 ≤ B) (hd : B/A + δ ≤ r)
    (hx : A*R ≤ |t|) (he : norm3 b ≤ B*R) :
    S (flat (shear u (t,b))) = 0 := by
  have ha := zero_lt_one.trans hA
  have ht := (mul_pos ha hr).trans_le hx
  let w := t⁻¹ • b + u
  have hh : norm3 (t⁻¹ • b) ≤ B/A := by
    rw [norm3_mul,abs_inv,← div_eq_inv_mul,div_le_div_iff₀ ht ha]
    exact (mul_le_mul_of_nonneg_right he ha.le).trans
      ((show B*R*A = B*(A*R) by ring).trans_le (mul_le_mul_of_nonneg_left hx hb))
  have hw : norm3 (w-v) < r := by
    rw [show w-v = t⁻¹ • b+(u-v) by unfold w; abel]
    exact (norm3_add _ _).trans_lt ((add_lt_add_of_le_of_lt hh hu).trans_le hd)
  have he' : b+t • u = t • w := by
    rw [show w = t⁻¹ • b + u from rfl,smul_add,smul_inv_smul₀ (abs_pos.mp ht)]
  change S (flat (t,b+t • u)) = 0
  rw [he']
  exact hf _ hw _ (hn.trans hx)

lemma cut_sign {N : ℝ} (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hf : EmptyAt S v r N) (hg : Quiet S A R)
    (hu : norm3 (u-v) < δ) (hu' : a2 u < 1) (hm : norm3 u ≤ M)
    (hA : 1 < A) (hr : 0 < R) (hn : N ≤ A*R)
    (hb : 0 ≤ B) (hd : B/A + δ ≤ r) (hk : c*R+L+M*R ≤ B*R) :
    nonnegative (cut S R) u := by
  intro b
  by_cases hh : ∃ t : ℝ, |t| ≤ R ∧ S (flat (shear u (t,b))) ≠ 0
  · obtain ⟨t,ht,he⟩ := hh
    have hu'' := (intercept ho hp hm ht he).trans hk
    have heq : line (cut S R) u b = line S u b := by
      funext s
      have hh' : cut S R (flat (shear u (s,b))) = S (flat (shear u (s,b))) := by
        unfold cut
        split
        · rfl
        rename_i hs
        symm
        rcases le_total |s| (A*R) with hx|hx
        · exact hg _ (le_of_not_ge hs) hx
        exact away hf hu hA hr hn hb hd hx hu''
      simp only [line,reading,hh']
    rw [amount,heq]
    exact (ha u hu' b).2
  have hz (t : ℝ) : line (cut S R) u b t = 0 := by
    have he : cut S R (flat (shear u (t,b))) = 0 := by
      unfold cut
      split
      · rename_i ht
        exact not_ne_iff.mp (fun hn => hh ⟨t,ht,hn⟩)
      rfl
    simp [line,reading,he]
  simp [amount,hz]

theorem isolate {N : ℝ} (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hf : EmptyAt S v r N) (hg : Quiet S A R)
    (hδ : 0 < δ) (hu : ∀ u, norm3 (u-v) < δ → a2 u < 1 ∧ norm3 u ≤ M)
    (hA : 1 < A) (hr : 0 < R) (hn : N ≤ A*R)
    (hb : 0 ≤ B) (hd : B/A + δ ≤ r) (hk : c*R+L+M*R ≤ B*R) :
    cut S R = 0 := by
  have he : IsOpen {u : Vel | norm3 (u-v) < δ} :=
    isOpen_lt (norm3_cont.comp (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨d,h₀,h₁⟩ := Metric.isOpen_iff.mp he v (by simpa using hδ)
  refine compact_rigidity (v := v) (cut_valid hg hA hr h) (cut_compact ho hp R)
    (cut_conserved hg hA hr hc) (cut_symm hs R) ?_ h₀
  intro u hx
  obtain ⟨hu',hm⟩ := hu u (h₁ hx)
  exact ⟨hu',cut_sign ha ho hp hf hg (h₁ hx) hu' hm hA hr hn hb hd hk⟩

lemma hit_of_isolate {N : ℝ} (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hf : EmptyAt S v r N) (hz : S p ≠ 0) (ht : |p 0| ≤ R)
    (hδ : 0 < δ) (hu : ∀ u, norm3 (u-v) < δ → a2 u < 1 ∧ norm3 u ≤ M)
    (hA : 1 < A) (hr : 0 < R) (hn : N ≤ A*R)
    (hb : 0 ≤ B) (hd : B/A + δ ≤ r) (hk : c*R+L+M*R ≤ B*R) :
    Hit S A R := by
  by_contra he
  have hg : Quiet S A R :=
    fun p h₁ h₂ => not_ne_iff.mp (fun h₃ => he ⟨p,h₁,h₂,h₃⟩)
  have he' := isolate h hc hs ha ho hp hf hg hδ hu hA hr hn hb hd hk
  apply hz
  simpa only [cut,ite_eq_left ht,Pi.zero_apply] using congrFun he' p

lemma some_point (h : S ≠ 0) : ∃ p, S p ≠ 0 := by
  by_contra! h'
  exact h (funext h')

theorem repeated {N : ℝ} (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hz : S ≠ 0) (hf : EmptyAt S v r N) (hr : 0 < r)
    (hv : ∀ u, norm3 (u-v) < r → a2 u < 1) :
    ∃ A : ℝ, 1 < A ∧ ∀ᶠ R in atTop, Hit S A R := by
  let B := c+L+1
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨p,hz'⟩ := some_point hz
  obtain ⟨A,hA,hA'⟩ := exists_gt (max (1:ℝ) (B/(r/2))) |>.imp fun _ h => max_lt_iff.mp h
  have hd : B/A + r/2 ≤ r := by
    have hh : B/A < r/2 := by
      rw [div_lt_iff₀ (zero_lt_one.trans hA),mul_comm]
      exact (div_lt_iff₀ (half_pos hr)).mp hA'
    linarith
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop N,
    eventually_ge_atTop |p 0|] with R hR hN hP
  have hr' := zero_lt_one.trans_le hR
  refine hit_of_isolate (M := 1) h hc hs ha ho hp hf hz' hP (half_pos hr) ?_ hA hr'
    (hN.trans (le_mul_of_one_le_left hr'.le hA.le)) hb hd ?_
  · intro u hu
    have hh := hv u (hu.trans (half_lt_self hr))
    exact ⟨hh,((norm3_small u).mpr hh).le⟩
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hR hl]

end Gravity.QEI.Gap

/-! A lacunary, nonzero tensor must meet a residual family of
subluminal lines through the vertex at unbounded absolute times. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

abbrev Speeds := {v : Vel // a2 v < 1}

def active (S : Tensor) (N : ℕ) : Set Speeds :=
  {u | ∃ t : ℝ, (N:ℝ) ≤ |t| ∧ S (flat (t,t • u.val)) ≠ 0}

def recurrent (S : Tensor) : Set Speeds := ⋂ N : ℕ, active S N

def Gaps (S : Tensor) := ∀ A : ℝ, 1 < A → ∀ T : ℝ, ∃ R ≥ T, Quiet S A R

lemma speed_open : IsOpen {v : Vel | a2 v < 1} :=
  isOpen_lt a2_cont continuous_const

lemma active_open (h : C1 S) (N : ℕ) : IsOpen (active S N) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro v ⟨t,ht,he⟩
  have hc : Continuous S :=
    continuous_pi fun i => continuous_pi fun j => (h i j).continuous
  have hh : Continuous (fun u : Speeds => S (flat (t,t • u.val))) :=
    hc.comp (flat_cont.comp (continuous_const.prodMk (continuous_subtypeVal.const_smul t)))
  filter_upwards [hh.continuousAt.eventually_ne he] with u hu
  exact ⟨t,ht,hu⟩

lemma active_dense (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hz : S ≠ 0) (hg : Gaps S) (N : ℕ) : Dense (active S N) := by
  apply dense_iff_inter_open.mpr
  rintro W hw ⟨v,hv⟩
  have he : IsOpen ((Subtype.val : Speeds → Vel) '' W) :=
    speed_open.isOpenMap_subtypeVal W hw
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp he v.val ⟨v,hv,rfl⟩
  have hb (u : Vel) (hh : norm3 (u-v.val) < r) : u ∈ Subtype.val '' W :=
    hu (show dist u v.val < r from by rw [dist_eq_norm]; exact (norm3_sup _).trans_lt hh)
  have ht (u : Vel) (hh : norm3 (u-v.val) < r) : a2 u < 1 := by
    obtain ⟨w,_,rfl⟩ := hb u hh
    exact w.property
  by_contra hn
  have hf : EmptyAt S v.val r N := by
    intro u hh t ht
    obtain ⟨w,hw,rfl⟩ := hb u hh
    exact not_ne_iff.mp fun hh => hn ⟨w,hw,t,ht,hh⟩
  obtain ⟨A,hA,hR⟩ := repeated h hc hs ha ho hp hl hz hf hr ht
  obtain ⟨T,he⟩ := eventually_atTop.1 hR
  obtain ⟨R,hr,hq⟩ := hg A hA T
  obtain ⟨p,h₁,h₂,h₃⟩ := he R hr
  exact h₃ (hq p h₁ h₂)

theorem residual_flights (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hz : S ≠ 0) (hg : Gaps S) : IsGδ (recurrent S) ∧ Dense (recurrent S) := by
  let _ : BaireSpace Speeds := speed_open.baireSpace
  exact ⟨IsGδ.iInter_of_isOpen (active_open h),
    dense_iInter_of_isOpen (active_open h) (active_dense h hc hs ha ho hp hl hz hg)⟩

def CompactLine (S : Tensor) (u : Speeds) :=
  ∀ i j : Fin 4, HasCompactSupport (fun t : ℝ => S (flat (t,t • u.val)) i j)

theorem flight_iff (u : Speeds) : u ∈ recurrent S ↔ ¬ CompactLine S u := by
  constructor
  · intro hm hc
    let F (i j : Fin 4) := tsupport (fun t : ℝ => S (flat (t,t • u.val)) i j)
    have hK : IsCompact (⋃ i, ⋃ j, F i j) :=
      isCompact_iUnion fun i => isCompact_iUnion fun j => hc i j
    obtain ⟨r,hr⟩ := hK.isBounded.subset_ball 0
    obtain ⟨N,hN⟩ := exists_nat_gt r
    obtain ⟨t,ht,he⟩ := mem_iInter.mp hm N
    apply he
    funext i j
    by_contra hn
    have hh := hr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,
      subset_closure (show t ∈ Function.support
        (fun t : ℝ => S (flat (t,t • u.val)) i j) from hn)⟩⟩)
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at hh
    exact (hN.trans_le ht).not_ge hh.le
  intro hn
  refine mem_iInter.mpr fun N => ?_
  by_contra hm
  apply hn
  intro i j
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(N:ℝ)) (b := N))
  intro t ht
  apply abs_le.mp
  by_contra! h
  exact hm ⟨t,h.le,fun hh => ht (congrFun (congrFun hh i) j)⟩

theorem gaps_rigidity (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hg : Gaps S) (hf : ∀ u, CompactLine S u) : S = 0 := by
  let _ : Nonempty Speeds := ⟨⟨0,by simp [a2]⟩⟩
  by_contra hn
  obtain ⟨u,hu⟩ := (residual_flights h hc hs ha ho hp hl hn hg).2.nonempty
  exact (flight_iff _).mp hu (hf u)

end Gravity.QEI.Gap

/-! A sharper threshold uses the ratio between outer and inner
support speeds. Neither the speed bound nor the gap length is rounded. -/

noncomputable section
namespace Gravity.QEI.Gap

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp)

variable {S : Tensor} {q p Z U V : Pt} {v u n b : Vel} {z : Chart}
variable {t s a c r M R L : ℝ} {i j k : Fin 4}

variable {A : ℝ}

def Hollow (S : Tensor) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ N : ℝ, EmptyAt S 0 r N

theorem radial_overlap {N : ℝ} (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hz : S p ≠ 0) (ht : |p 0| ≤ R) (hf : EmptyAt S 0 r N)
    (hr : 0 < r) (hr' : r ≤ 1) (hA : 1 < A) (hR : 0 < R)
    (hn : N ≤ A*R) (ha' : c*R+L < r*(A*R)) : Hit S A R := by
  let C := c+L/R
  have he : 0 < A := zero_lt_one.trans hA
  have hC : 0 ≤ C := by unfold C; positivity
  have hC' : C*R = c*R+L := by unfold C; rw [add_mul,div_mul_cancel₀ _ hR.ne']
  have hu : C < A*r := lt_of_mul_lt_mul_right
    (by rw [hC']; linarith only [ha']) hR.le
  let d := (A*r-C)/(A+1)
  have hd : 0 < d := div_pos (sub_pos.mpr hu) (by positivity)
  have hd' : d*(A+1) = A*r-C := div_mul_cancel₀ _ (by positivity)
  have hd'' : d < r := by
    unfold d
    rw [div_lt_iff₀ (by positivity : 0 < A+1)]
    linarith
  have hk : (C+d)/A + d ≤ r := by
    rw [← le_sub_iff_add_le,div_le_iff₀ he]
    linarith
  refine hit_of_isolate (M := d) h hc hs ha ho hp hf hz ht hd ?_ hA hR hn
    (add_nonneg hC hd.le) hk ?_
  · intro u hu
    rw [sub_zero] at hu
    exact ⟨(norm3_small u).mp ((hu.trans hd'').trans_le hr'),hu.le⟩
  rw [add_mul,hC']

theorem aperture {N : ℝ} (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hz : S ≠ 0) (hf : EmptyAt S 0 r N)
    (hr : 0 < r) (hr' : r ≤ 1) (hA : 1 < A) (ha' : c < A*r) :
    ∀ᶠ R in atTop, Hit S A R := by
  obtain ⟨p,hz'⟩ := some_point hz
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop |p 0|,
    eventually_ge_atTop N,eventually_gt_atTop (L/(A*r-c))] with R hR hP hN hL
  refine radial_overlap h hc hs ha ho hp hl hz' hP hf hr hr' hA hR
    (hN.trans (le_mul_of_one_le_left hR.le hA.le)) ?_
  linarith only [(div_lt_iff₀ (sub_pos.mpr ha')).mp hL]

theorem no_fixed_gap (h : C1 S) (hc : Conserved S) (hs : Symmetric S)
    (ha : Running S) (ho : Outer S 1 L) (hl : 0 ≤ L) (hz : S ≠ 0)
    (hf : Hollow S) (A : ℝ) (hA : 1 < A) :
    ∀ᶠ R in atTop, Hit S A R := by
  have he : 0 < A := zero_lt_one.trans hA
  have hr : 1/A < 1 := (div_lt_iff₀ he).mpr (by simpa using hA)
  obtain ⟨r,hr₁,hr₂⟩ := exists_between hr
  have hr₃ : 0 < r := (one_div_pos.mpr he).trans hr₁
  obtain ⟨N,hn⟩ := hf r hr₃ hr₂
  exact aperture h hc hs ha ho zero_le_one hl hz hn hr₃ hr₂.le hA
    (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hr₁)

#print axioms residual_flights
#print axioms gaps_rigidity
#print axioms aperture
#print axioms no_fixed_gap

end Gravity.QEI.Gap
