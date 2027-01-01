import Gpt.GrailQNearShell

/-! Compact moment recovery and the lower bound on all sufficiently
late multiplicative time windows. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


def Blind (f : ℝ → ℝ) := ∀ n : ℕ, (∫ t, t^n * f t) = 0

def powers : Subalgebra ℝ C(ℝ,ℝ) where
  carrier := {g | ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Blind f → Blind (fun z => g z * f z)}
  mul_mem' {p q} hp hq := by
    intro f hf hk he
    have hh := hp (fun z => q z * f z) (q.continuous.mul hf) hk.mul_left (hq _ hf hk he)
    simpa only [mul_apply,mul_assoc] using hh
  add_mem' {p q} hp hq := by
    intro f hf hk he n
    have hi (g : C(ℝ,ℝ)) : Integrable (fun z => z^n * (g z * f z)) :=
      ((continuous_id.pow n).mul (g.continuous.mul hf)).integrable_of_hasCompactSupport
        hk.mul_left.mul_left
    simp only [add_apply,add_mul,mul_add]
    rw [integral_add (hi p) (hi q),hp f hf hk he n,hq f hf hk he n,zero_add]
  algebraMap_mem' c := by
    intro f hf hk he n
    change (∫ z, z^n * (c*f z)) = 0
    simp_rw [mul_left_comm (_^n) c]
    rw [integral_const_mul,he n,mul_zero]

lemma separates : powers.SeparatesPoints := by
  intro x y h
  have he : (⟨id,continuous_id⟩ : C(ℝ,ℝ)) ∈ powers := by
    intro f hf hk hw n
    change (∫ t, t^n * (t*f t)) = 0
    simpa only [pow_succ,mul_assoc] using hw (n+1)
  exact ⟨_,⟨_,he,rfl⟩,h⟩

lemma Blind.test {f : ℝ → ℝ} (h : Blind f) (hf : Continuous f) (hk : HasCompactSupport f)
    {g : C(ℝ,ℝ)} (hg : g ∈ powers) : (∫ z, g z * f z) = 0 := by
  simpa only [pow_zero,one_mul] using hg _ hf hk h 0

theorem Blind.zero {f : ℝ → ℝ} (h : Blind f)
    (hf : Continuous f) (hk : HasCompactSupport f) (z : ℝ) : f z = 0 := by
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) hk
  have hh : Integrable (fun z => f z * f z) :=
    (hf.mul hf).integrable_of_hasCompactSupport hk.mul_left
  let I := ∫ z, f z * f z
  have hp : 0 ≤ (fun z => f z * f z) := fun _ => mul_self_nonneg _
  have hn : 0 ≤ I := integral_nonneg hp
  have hI : I = 0 := by
    apply le_antisymm _ hn
    apply le_of_not_gt
    intro ht
    let B := ∫ z, ‖f z‖
    have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
    let ε := I/(1+B)
    have hε : 0 < ε := div_pos ht (by linarith)
    obtain ⟨g,hg,hg'⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        separates ⟨f,hf⟩ hk hε
    have he : ‖∫ z, (g z * f z - f z * f z)‖ ≤ ∫ z, ε * ‖f z‖ := by
      refine norm_integral_le_of_norm_le (hi.norm.const_mul ε) ?_
      filter_upwards with x
      by_cases hx : f x = 0
      · simp [hx]
      rw [← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (hg' _ (subset_tsupport _ hx)).le (norm_nonneg _)
    have hj : Integrable (fun z => g z * f z) :=
      (g.continuous.mul hf).integrable_of_hasCompactSupport hk.mul_left
    rw [integral_sub hj hh,h.test hf hk hg,zero_sub,norm_neg,Real.norm_eq_abs,
      abs_of_nonneg hn,integral_const_mul] at he
    have hq : ε * (1+B) = I := div_mul_cancel₀ _ (by linarith)
    change I ≤ ε * B at he
    linarith
  have ha := (integral_eq_zero_iff_of_nonneg hp hh).mp hI
  have hu := Measure.eq_of_ae_eq ha (hf.mul hf) continuous_const
  exact mul_self_eq_zero.mp (congrFun hu z)

lemma partial_dark (h : C1 S) (hs : Symmetric S) (hc : Conserved S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hw : Small S) (hv : v ∈ Patch S) (p : Pt) :
    pair (S p) (driver v) (driver v) = 0 := by
  let b := spatialPart p - p 0 • v
  have hh : Blind (line S v b) := by
    intro n
    rw [read_power h hv.1 n]
    exact (all_orders h hs hc ho hp hl hw n).1 v hv b
  have he := hh.zero (read_continuous h v b) (read_compact hv.1 b) (p 0)
  have he' : flat (shear v (p 0,b)) = p := by
    rw [show shear v (p 0,b) = split4 p from by simp [b,shear,split4]]
    exact flat_split4 p
  rw [Gap.line,he'] at he
  exact he

theorem rigidity (h : C1 S) (hs : Symmetric S) (hc : Conserved S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hw : Small S) (hn : (Patch S).Nonempty) : S = 0 := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp (patch_open S) v hv
  ext p i j
  apply split_component (hs p) _ i j
  intro Z
  exact polar (mem_ball_self hr) (q := 0) (v := v) (by simp [dot4])
    (fun _ hw' _ => partial_dark h hs hc ho hp hl hw (hu hw') p) (by simp [dot4])

def Lower (S : Tensor) : Prop :=
  ∃ A : ℝ, 1 < A ∧ ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ R in atTop, ε ≤ R^n * window S A R

lemma small_iff : Small S ↔ ¬ Lower S := by
  simp only [Small,Lower,not_exists,not_and,eventually_atTop,not_forall,not_le,exists_prop]

theorem lower_window (h : C1 S) (hs : Symmetric S) (hc : Conserved S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hn : S ≠ 0) (hv : (Patch S).Nonempty) : Lower S :=
  Classical.byContradiction fun hh => hn (rigidity h hs hc ho hp hl (small_iff.mpr hh) hv)

end Gravity.QEI.Near

/-! A geometric alternative in the space of all affine timelike
lines. Failure of recurrence forces strictly negative, uniformly
compactly supported measurements on an open six-dimensional ball. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


def Adverse (S : Tensor) : Prop :=
  ∃ q : Vel × Vel, ∃ r : ℝ, 0 < r ∧ ∃ N : ℝ, 0 < N ∧ ∃ ε : ℝ, 0 < ε ∧
  ∀ p ∈ ball q r, a2 p.1 < 1 ∧
    (∀ t : ℝ, N ≤ |t| → S (chart p.2 p.1 t) = 0) ∧
    Integrable (line S p.1 p.2) ∧ amount S p.1 p.2 ≤ -ε

def Tested (S : Tensor) : Prop :=
  ∀ q : Vel × Vel, a2 q.1 < 1 → ∀ r : ℝ, 0 < r →
    ∃ p ∈ ball q r, a2 p.1 < 1 ∧ Integrable (line S p.1 p.2) ∧ 0 ≤ amount S p.1 p.2

lemma running_tested (ha : Running S) : Tested S := by
  intro q hq r hr
  exact ⟨q,mem_ball_self hr,hq,ha q.1 hq q.2⟩

lemma tested_safe (ha : Tested S) : ¬ Adverse S := by
  rintro ⟨q,r,hr,N,_,ε,hε,hu⟩
  obtain ⟨p,hp,_,_,hp'⟩ := ha q (hu q (mem_ball_self hr)).1 r hr
  exact (not_le_of_gt (neg_neg_of_pos hε)) (hp'.trans (hu p hp).2.2.2)

lemma bounded_times (hv : v ∈ Stable S) (b : Vel) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ p in 𝓝 (v,b), ∀ t : ℝ, N ≤ |t| → S (chart p.2 p.1 t) = 0 := by
  obtain ⟨C,hC,hh⟩ := stable_tail hv
  have hn := norm3_nonneg b
  refine ⟨C*(1+(norm3 b+1)),by positivity,?_⟩
  have he : Continuous (fun p : Vel × Vel => norm3 p.2) := norm3_cont.comp continuous_snd
  filter_upwards [continuous_fst.continuousAt.eventually hh,
    he.continuousAt.eventually (gt_mem_nhds (show norm3 b < norm3 b+1 by linarith))] with p hp hu
  intro t ht
  have hq : norm3 p.2 < norm3 b+1 := hu
  exact hp p.2 t ((mul_le_mul_of_nonneg_left (add_le_add_right hq.le 1) hC.le).trans ht)

lemma amount_local (h : C1 S) (hv : v ∈ Stable S) (b : Vel) :
    ContinuousAt (fun p : Vel × Vel => amount S p.1 p.2) (v,b) := by
  let f (p : Vel × Vel) (t : ℝ) := line S p.1 p.2 t
  have hf : ContDiff ℝ 1 f.uncurry := by
    have hc : ContDiff ℝ 1 (fun z : (Vel × Vel) × ℝ => chart z.1.2 z.1.1 z.2) :=
      chart_smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
    have hd (i : Fin 4) : ContDiff ℝ 1 (fun z : (Vel × Vel) × ℝ => driver z.1.1 i) :=
      (contDiff_pi.mp driver_smooth i).comp (contDiff_fst.comp contDiff_fst)
    change ContDiff ℝ 1 (fun z : (Vel × Vel) × ℝ =>
      ∑ i, ∑ j, driver z.1.1 i * S (chart z.1.2 z.1.1 z.2) i j * driver z.1.1 j)
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hd i).mul ((h i j).comp hc)).mul (hd j)
  have hk : Local f (v,b) := by
    obtain ⟨N,_,ht⟩ := bounded_times hv b
    refine ⟨Icc (-N) N,isCompact_Icc,?_⟩
    filter_upwards [ht] with p hp t hh
    change reading S (chart p.2 p.1 t) (driver p.1) = 0
    simp [reading,hp t (not_le.mp (mt abs_le.mp hh)).le]
  exact (hk.smooth volume hf).continuousAt

lemma adverse (h : C1 S) (hv : v ∈ Stable S) (ha : amount S v b < 0) :
    Adverse S := by
  obtain ⟨N,hN,he⟩ := bounded_times hv b
  have hh : ∀ᶠ p in 𝓝 (v,b), p.1 ∈ Stable S ∧
      (∀ t : ℝ, N ≤ |t| → S (chart p.2 p.1 t) = 0) ∧
      amount S p.1 p.2 < -(-amount S v b/2) := by
    refine (continuous_fst.continuousAt.eventually ((stable_open S).mem_nhds hv)).and
      (he.and ((amount_local h hv b).eventually (gt_mem_nhds ?_)))
    dsimp
    linarith
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨(v,b),r,hr,N,hN,-amount S v b/2,by linarith,?_⟩
  intro p hp
  obtain ⟨hv',hh',ha'⟩ := hu (show dist p (v,b) < r from hp)
  exact ⟨hv'.1,hh',(read_continuous h p.1 p.2).integrable_of_hasCompactSupport
    (read_compact hv' p.2),ha'.le⟩

lemma stable_patch (h : C1 S) (ha : ¬ Adverse S) : Stable S ⊆ Patch S := by
  intro v hv
  refine ⟨hv,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [(stable_open S).mem_nhds hv] with u hu
  intro b
  exact le_of_not_gt fun hh => ha (adverse h hu hh)

lemma stable_back (hv : v ∈ Stable (shift S o)) : v ∈ Stable S := by
  let c (u : Vel) := o 0 • u - spatialPart o
  have hc : Continuous (fun u => (u,c u)) := by unfold c; fun_prop
  obtain ⟨N,_,ht⟩ := bounded_times hv (c v)
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually ht)
  refine ⟨hv.1,r,hr,N+|o 0|,?_⟩
  intro u hh t hh'
  have he : |t| ≤ |t-o 0| + |o 0| := by
    simpa using abs_add_le (t-o 0) (o 0)
  have hy : o + chart (c u) u (t-o 0) = flat (t,t • u) := by
    ext i
    cases i using Fin.cases with
    | zero => change o 0 + (t-o 0) = t; ring
    | succ i =>
      change o i.succ+(o 0*u i-o i.succ+(t-o 0)*u i) = t*u i
      ring
  have hq : dist u v < r := by rw [dist_eq_norm]; exact (norm3_sup _).trans_lt hh
  rw [← hy]
  exact hu hq (t-o 0) (by linarith only [he,hh'])

def Recurrence (S : Tensor) : Prop :=
  ∀ o : ℕ → Pt, IsGδ {u | ∀ n : ℕ, InfiniteAt S (o n) u} ∧
    Dense {u | ∀ n : ℕ, InfiniteAt S (o n) u}

lemma no_patch_dense (h : ¬ (Stable S).Nonempty) (o : Pt) (N : ℕ) :
    Dense (active (shift S o) N) := by
  apply dense_iff_inter_open.mpr
  rintro W hw ⟨v,hv⟩
  have he : IsOpen ((Subtype.val : Speeds → Vel) '' W) :=
    speed_open.isOpenMap_subtypeVal W hw
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp he v.val ⟨v,hv,rfl⟩
  by_contra hn
  apply h
  refine ⟨v.val,stable_back (o := o) ⟨v.property,r,hr,N,?_⟩⟩
  intro u hh t ht
  obtain ⟨w,hw',rfl⟩ := hu (show dist u v.val < r from by
    rw [dist_eq_norm]; exact (norm3_sup _).trans_lt hh)
  exact not_ne_iff.mp fun hh => hn ⟨w,hw',t,ht,hh⟩

lemma recurrence_of_no_patch (h : C1 S) (hn : ¬ (Stable S).Nonempty) : Recurrence S := by
  let _ : BaireSpace Speeds := speed_open.baireSpace
  have he (o : Pt) : IsGδ {u | InfiniteAt S o u} ∧ Dense {u | InfiniteAt S o u} := by
    rw [show {u | InfiniteAt S o u} = recurrent (shift S o) from Set.ext (infinite_iff S o)]
    have hu := active_open (shift_valid h o)
    exact ⟨IsGδ.iInter_of_isOpen hu,
      dense_iInter_of_isOpen hu (no_patch_dense hn o)⟩
  intro o
  constructor
  · rw [ofPred_forall]
    exact IsGδ.iInter fun i => (he (o i)).1
  apply dense_of_mem_residual
  exact eventually_countable_forall.mpr fun i => residual_of_dense_Gδ (he (o i)).1 (he (o i)).2

theorem alternative (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hn : S ≠ 0) (hw : Small S) :
    Recurrence S ∨ Adverse S := by
  by_cases ha : Adverse S
  · exact Or.inr ha
  left
  apply recurrence_of_no_patch h
  rintro ⟨v,hv⟩
  exact hn (rigidity h hs hc ho hp hl hw ⟨v,stable_patch h ha hv⟩)

theorem recurrent_tests (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hn : S ≠ 0) (hw : Small S)
    (ha : Tested S) : Recurrence S :=
  (alternative h hs hc ho hp hl hn hw).resolve_right (tested_safe ha)

end Gravity.QEI.Near

/-! The two alternatives exclude each other even before the field
equation and sign assumptions are imposed. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


set_option maxHeartbeats 470000 in
theorem incompatible (h : Recurrence S) : ¬ Adverse S := by
  rintro ⟨q,r,hr,N,_,_,_,ht⟩
  let o := flat (0,q.2)
  let W := {u : Speeds | (u.val,q.2) ∈ ball q r}
  have hc : Continuous (fun u : Speeds => (u.val,q.2)) :=
    continuous_subtypeVal.prodMk continuous_const
  have hw : IsOpen W := isOpen_ball.preimage hc
  have he : W.Nonempty := by
    refine ⟨⟨q.1,(ht q (mem_ball_self hr)).1⟩,?_⟩
    change q ∈ ball q r
    exact mem_ball_self hr
  obtain ⟨u,hu,hu'⟩ := dense_iff_inter_open.mp (h (fun _ => o)).2 W hw he
  obtain ⟨k,hk⟩ := exists_nat_gt N
  have hh := (infinite_iff S o u).mp (hu' 0)
  obtain ⟨t,ht',hs⟩ := mem_iInter.mp hh k
  apply hs
  have hy : o + flat (t,t • u.val) = chart q.2 u.val t := by
    ext i
    cases i using Fin.cases with
    | zero => change 0+t=t; ring
    | succ i => rfl
  rw [shift,hy]
  exact (ht (u.val,q.2) hu).2.1 t (hk.le.trans ht')

theorem dichotomy (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hn : S ≠ 0) (hw : Small S) :
    Recurrence S ↔ ¬ Adverse S :=
  ⟨incompatible,fun ha => (alternative h hs hc ho hp hl hn hw).resolve_right ha⟩

end Gravity.QEI.Near
