import Gpt.GravityAuditPulsePreserve

/-!
One prescribed origin per order and per affine line. Superlinear shifts
suffice even for very sparse unbounded sets of orders. The proof bounds
the tail of a translated moment by a geometric comparison to the first
nonzero ordinary moment. There is no common support radius assumption.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Far
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open Higher Velocity

variable {f : ℝ → ℝ} {a : ℕ → ℝ} {J : Set ℕ} {S T : Field} {U : Event}

def Escapes (J : Set ℕ) (a : ℕ → ℝ) :=
  ∀ C : ℝ, ∀ N : ℕ, ∃ j ∈ J, N < j ∧ C * j < |a j|

def origin (j : ℕ) := ((j:ℝ)+1)^2

lemma quadratic (h : ¬ BddAbove J) : Escapes J origin := by
  intro C N
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨j,hj,hk'⟩ := not_bddAbove_iff.mp h (max k N)
  have he : (k:ℝ) < j := by exact_mod_cast (le_max_left k N).trans_lt hk'
  refine ⟨j,hj,(le_max_right k N).trans_lt hk',?_⟩
  rw [origin,abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_right (hk.trans he).le (Nat.cast_nonneg (α:=ℝ) j)]

private lemma ratio (j i : ℕ) : (j.choose (i+1):ℝ) ≤ (j.choose i:ℝ)*j := by
  have he : j.choose (i+1) ≤ j.choose i * j := by
    have hh := Nat.choose_succ_right_eq j i
    calc
      _ ≤ j.choose (i+1) * (i+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos i)
      _ = _ := hh
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact_mod_cast he

private lemma tail {j : ℕ} {u w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ w i)
    (hs : ∀ i < j, 2*w (i+1) ≤ w i) {k : ℕ} (hk : k ≤ j) :
    |∑ i ∈ Finset.Ico k (j+1), u i| ≤ 2*w k := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < j+1)]
    simp only [Finset.Ico_self,Finset.sum_empty,add_zero]
    linarith [hu j,hw j]
  | of_succ k h ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < j+1)]
    exact (abs_add_le _ _).trans (by linarith [hu k,hs k h])

def mom (f : ℝ → ℝ) (i : ℕ) := ∫ t : ℝ, t^i*f t

private lemma bound (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧ ∀ i : ℕ, |mom f i| ≤ R^i * M := by
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.subset_closedBall (0:ℝ)
  let r := max R 1
  refine ⟨r,∫ t, |f t|,lt_of_lt_of_le one_pos (le_max_right _ _),
    integral_nonneg (fun _ => abs_nonneg _),fun i => ?_⟩
  have h (t : ℝ) : ‖t^i*f t‖ ≤ r^i * |f t| := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    by_cases hz : f t = 0
    · simp [hz]
    have hh := hR (show t ∈ tsupport f from subset_closure (show t ∈ Function.support f from hz))
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hh
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hh.trans
      (le_max_left _ _)) _) (abs_nonneg _)
  rw [mom,← Real.norm_eq_abs,← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((hf.integrable_of_hasCompactSupport hs).abs.const_mul _) (Eventually.of_forall h)

def term (j : ℕ) (a : ℝ) (m : ℕ → ℝ) (i : ℕ) :=
  (j.choose i:ℝ) * a^(j-i) * m i

lemma translated (j : ℕ) (a : ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ t, (t+a)^j * f t) = ∑ i ∈ Finset.range (j+1), term j a (mom f) i := by
  have he (t : ℝ) : (t+a)^j * f t =
      ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * a^(j-i) * (t^i*f t) := by
    rw [add_pow,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (Twins.int_mul i hf hs).const_mul
    ((j.choose i:ℝ) * a^(j-i)))]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

private lemma first_term {m : ℕ → ℝ} {R M : ℝ} (hr : 0 < R) (hm : 0 ≤ M)
    (hb : ∀ i, |m i| ≤ R^i * M) {j k : ℕ} (hk : k < j)
    (hz : ∀ i < k, m i = 0) {a : ℝ} (ha : 2*R*j < |a|)
    (hs : (∑ i ∈ Finset.range (j+1), term j a m i) = 0) :
    |m k| * |a| ≤ 2*R^(k+1)*M*j := by
  let w := term j |a| (fun i => R^i*M)
  have hw (i : ℕ) : 0 ≤ w i := by unfold w term; positivity
  have hu (i : ℕ) : |term j a m i| ≤ w i := by
    simp only [w,term,abs_mul,abs_pow,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hb i) (by positivity)
  have he (i : ℕ) (hi : i < j) : w (i+1)*|a| ≤ (j:ℝ)*R*w i := by
    have hh := mul_le_mul_of_nonneg_right (ratio j i)
      (show 0 ≤ |a|^(j-(i+1))*|a| * (R^i*R*M) by positivity)
    simp only [w,term,show j-i=j-(i+1)+1 by omega,pow_succ]
    linarith
  have hp : 0 < |a| := lt_of_le_of_lt (by positivity) ha
  have ht (i : ℕ) (hi : i < j) : 2*w (i+1) ≤ w i := by
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith [he i hi,mul_le_mul_of_nonneg_right ha.le (hw i)]
  have hs₀ : (∑ i ∈ Finset.range k, term j a m i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [term,hz i (Finset.mem_range.mp hi),mul_zero]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ j+1),hs₀,zero_add,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : k < j+1)] at hs
  have hs₁ : |term j a m k| ≤ 2*w (k+1) := by
    rw [eq_neg_of_add_eq_zero_left hs,abs_neg]
    exact tail hw hu ht hk
  have hh : |term j a m k| * |a| ≤ 2*((j:ℝ)*R*w k) :=
    (mul_le_mul_of_nonneg_right hs₁ hp.le).trans (by linarith [he k hk])
  have hj : 0 < (j.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  apply (mul_le_mul_iff_right₀ (show 0 < (j.choose k:ℝ) * |a|^(j-k) by positivity)).mp
  simp only [w,term,abs_mul,abs_pow,Nat.abs_cast] at hh
  rw [pow_succ]
  linarith

theorem scalar (hf : Continuous f) (hs : HasCompactSupport f)
    (he : Escapes J a) (hz : ∀ j ∈ J, (∫ t, (t+a j)^j*f t) = 0) : f = 0 := by
  obtain ⟨R,M,hr,hm,hb⟩ := bound hf hs
  apply Higher.compact_moments hf hs
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    change mom f k = 0
    by_contra hn
    have hp := abs_pos.mpr hn
    obtain ⟨j,hj,hk,ha⟩ := he (max (2*R) (2*R^(k+1)*M/|mom f k|)) k
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _),max_lt_iff] at ha
    have hh := first_term hr hm hb hk ih ha.1 ((translated j (a j) hf hs).symm.trans (hz j hj))
    have hx := ha.2
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp] at hx
    linarith

/-- Exactly one affine origin on each geometric line, prescribed by its
intersection with the plane of coordinate time zero and by the order. -/
def Read (J : Set ℕ) (a : ℕ → ℝ) (U : Event) (S T : Field) :=
  ∀ b : Space, ∀ j ∈ J,
    Twins.measured j S ((0,b)-a j • U) U U U =
      Twins.measured j T ((0,b)-a j • U) U U U

theorem read_all (hm : AllMatching J S T) (hu : ‖U.2‖ < |U.1|) : Read J a U S T :=
  fun _ j hj => hm _ _ hu _ _ j hj

theorem read_eq (he : gap S T U U = 0) : Read J a U S T := by
  intro b j _
  have hx (p : Event) : S p U U = T p U U := sub_eq_zero.mp (congrFun he p)
  simp only [Twins.measured,Twins.moment,hx]

theorem Read.equal (h : Read J a U S T) (hs : ScalarShell S) (ht : ScalarShell T)
    (hu : ‖U.2‖ < |U.1|) (he : Escapes J a) : gap S T U U = 0 := by
  have ha := data_of_shell hs hu
  have hb := data_of_shell ht hu
  funext p
  let τ := p.1/U.1
  let b := p.2 - τ • U.2
  have hh : ray (0,b) U τ = p := by
    apply Prod.ext
    · change 0+τ*U.1 = p.1
      rw [zero_add]
      exact div_mul_cancel₀ _ (abs_pos.mp ((norm_nonneg _).trans_lt hu))
    exact sub_add_cancel _ _
  let f := fun t => gap S T U U (ray (0,b) U t)
  have hc : Continuous f := (ha (0,b) U U).1.sub (hb (0,b) U U).1
  have hd : HasCompactSupport f := (ha (0,b) U U).2.sub (hb (0,b) U U).2
  have hf : f = 0 := by
    refine scalar hc hd he fun j hj => ?_
    let q : Event := (0,b)-a j • U
    have hu' (t : ℝ) : ray q U (a j + t) = ray (0,b) U t := by
      unfold q
      rw [ray,ray,add_smul,← add_assoc,sub_add_cancel]
    have hm : (∫ t, t^j * gap S T U U (ray q U t)) = 0 := by
      simp only [gap,mul_sub]
      rw [integral_sub (Twins.int_mul j (ha q U U).1 (ha q U U).2)
        (Twins.int_mul j (hb q U U).1 (hb q U U).2)]
      exact sub_eq_zero.mpr (h b j hj)
    rw [← integral_add_left_eq_self (fun t => t^j * gap S T U U (ray q U t)) (a j)] at hm
    simp only [hu'] at hm
    simpa only [add_comm (a j)] using hm
  simpa only [f,hh,Pi.zero_apply] using congrFun hf τ

/-- The same count will hold for every class between the weak and
strong ends. A true flag means that the class is trace free. -/
def Between (traceFree : Bool) (ε : ℝ) (C : Field → Prop) :=
  (∀ S, C S → ScalarShell S ∧ (traceFree = true → ZeroTrace S)) ∧
  (∀ S, Strong ε S → (traceFree = true → ZeroTrace S) → C S)

def Panel (k : ℕ) (J : Set ℕ) (a : ℕ → ℝ) (C : Field → Prop) :=
  ∃ V : Fin k → Event, (∀ i, ‖(V i).2‖ < |(V i).1|) ∧
    ∀ S T, C S → C T → (∀ i, Read J a (V i) S T) → S = T

def Personal (k : ℕ) (J : Set ℕ) (a : ℕ → ℝ) (C : Field → Prop) :=
  ∀ S, C S → ∃ V : Fin k → Event, (∀ i, ‖(V i).2‖ < |(V i).1|) ∧
    ∀ T, C T → (∀ i, Read J a (V i) S T) → S = T

def count (traceFree : Bool) := if traceFree then 5 else 6

variable {k : ℕ} {C : Field → Prop} {traceFree : Bool} {ε : ℝ}

theorem Panel.personal (h : Panel k J a C) : Personal k J a C := by
  obtain ⟨V,hv,hh⟩ := h
  exact fun _ hs => ⟨V,hv,fun _ ht => hh _ _ hs ht⟩

theorem design (hc : Between traceFree ε C) (hk : count traceFree ≤ k)
    (he : Escapes J a) : Panel k J a C := by
  have hJ : ¬ BddAbove J := by
    rintro ⟨n,hn⟩
    obtain ⟨j,hj,hk',_⟩ := he 0 n
    exact (not_le_of_gt hk') (hn hj)
  have hd : Determines k J C := by
    cases traceFree
    · exact Velocity.monotone (C:=ScalarShell) ((six_iff k J).mpr ⟨hk,hJ⟩)
        fun _ h => (hc.1 _ h).1
    exact Velocity.monotone (((five_iff k J).2).mpr ⟨hk,hJ⟩)
      fun _ h => ⟨(hc.1 _ h).1,(hc.1 _ h).2 rfl⟩
  obtain ⟨V,hv,hr⟩ := hd
  refine ⟨V,hv,fun S T hs ht hh => hr _ _ hs ht fun i => ?_⟩
  exact read_of_equal ((hh i).equal (hc.1 _ hs).1 (hc.1 _ ht).1 (hv i) he)

open Mask in
theorem necessary (hc : Between traceFree ε C) (he : 0 < ε)
    (h : Personal k J a C) : count traceFree ≤ k ∧ ¬ BddAbove J := by
  constructor
  · by_contra hk
    obtain ⟨S,hs,hs',hh⟩ := strong_fibre he
    obtain ⟨V,_,ho⟩ := h S (hc.2 _ hs (fun _ => hs'))
    cases traceFree
    · obtain ⟨T,ht,ht',hz,_⟩ := hh (fun i => dual (V i) (V i)) (by simp [count] at hk;omega)
      apply ht
      symm
      refine ho T (hc.2 _ ht' (by simp)) fun i => read_eq ?_
      funext p
      have hu := hz p i
      rw [dual_test,dual_test] at hu
      exact sub_eq_zero.mpr hu.symm
    let L : Fin (k+1) → Test := Fin.cases traceTest (fun i => dual (V i) (V i))
    obtain ⟨T,ht,ht',hz,_⟩ := hh L (by simp [count] at hk;omega)
    have htr : ZeroTrace T := by
      intro p
      rw [← trace_test]
      exact (hz p 0).trans ((trace_test S p).trans (hs' p))
    apply ht
    symm
    refine ho T (hc.2 _ ht' (fun _ => htr)) fun i => read_eq ?_
    funext p
    have hu : tested (dual (V i) (V i)) T p = tested (dual (V i) (V i)) S p := hz p i.succ
    rw [dual_test,dual_test] at hu
    exact sub_eq_zero.mpr hu.symm
  intro hJ
  obtain ⟨S,T,hs,ht,hs',ht',hm,hn⟩ := finite_trace he hJ
  obtain ⟨V,hv,ho⟩ := h S (hc.2 _ hs (fun _ => hs'))
  exact hn (ho _ (hc.2 _ ht (fun _ => ht')) fun i => read_all hm (hv i))

theorem optimum (hc : Between traceFree ε C) (he : 0 < ε) (k : ℕ) (J : Set ℕ) :
    (Panel k J origin C ↔ count traceFree ≤ k ∧ ¬ BddAbove J) ∧
    (Personal k J origin C ↔ count traceFree ≤ k ∧ ¬ BddAbove J) := by
  have hh (h : count traceFree ≤ k ∧ ¬ BddAbove J) : Panel k J origin C :=
    design hc h.1 (quadratic h.2)
  exact ⟨⟨fun h => necessary hc he h.personal,hh⟩,
    ⟨necessary hc he,fun h => (hh h).personal⟩⟩

theorem classification (k : ℕ) (J : Set ℕ) (he : 0 < ε) :
    (Panel k J origin ScalarShell ↔ 6 ≤ k ∧ ¬ BddAbove J) ∧
    (Panel k J origin (fun S => ScalarShell S ∧ ZeroTrace S) ↔ 5 ≤ k ∧ ¬ BddAbove J) ∧
    (Panel k J origin (Strong ε) ↔ 6 ≤ k ∧ ¬ BddAbove J) ∧
    (Panel k J origin (fun S => Strong ε S ∧ ZeroTrace S) ↔ 5 ≤ k ∧ ¬ BddAbove J) ∧
    (Personal k J origin (Strong ε) ↔ 6 ≤ k ∧ ¬ BddAbove J) ∧
    (Personal k J origin (fun S => Strong ε S ∧ ZeroTrace S) ↔ 5 ≤ k ∧ ¬ BddAbove J) := by
  have h₀ : Between false ε ScalarShell :=
    ⟨fun _ h => ⟨h,by simp⟩,fun _ h _ => h.1.scalar⟩
  have h₁ : Between true ε (fun S => ScalarShell S ∧ ZeroTrace S) :=
    ⟨fun _ h => ⟨h.1,fun _ => h.2⟩,fun _ h ht => ⟨h.1.scalar,ht rfl⟩⟩
  have h₂ : Between false ε (Strong ε) :=
    ⟨fun _ h => ⟨h.1.scalar,by simp⟩,fun _ h _ => h⟩
  have h₃ : Between true ε (fun S => Strong ε S ∧ ZeroTrace S) :=
    ⟨fun _ h => ⟨h.1.1.scalar,fun _ => h.2⟩,fun _ h ht => ⟨h,ht rfl⟩⟩
  exact ⟨(optimum h₀ he k J).1,(optimum h₁ he k J).1,(optimum h₂ he k J).1,
    (optimum h₃ he k J).1,(optimum h₂ he k J).2,(optimum h₃ he k J).2⟩

#print axioms quadratic
#print axioms translated
#print axioms scalar
#print axioms Read.equal
#print axioms design
#print axioms necessary
#print axioms optimum
#print axioms classification

end Gravity.Flash.Pulse.Far
