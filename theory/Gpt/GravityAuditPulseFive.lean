import Gpt.GravityAuditPulseLocal

/-!
Known trace lowers the optimal fixed-velocity count to five. A missing
mixed component is determined by the trace. The remaining transport
equation has speed 13/4 and the shell forces its solution to vanish.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Mask
open Gravity.Flash.Virial
open scoped RealInnerProductSpace ContDiff

variable {k : ℕ} {S T : Field} {o : Event} {r : ℝ}

def traceTest : Test := fun i j => if i = j then (if i = 0 then -1 else 1) else 0

def tested (L : Test) (S : Field) (p : Event) :=
  ∑ i, ∑ j, L i j * S p (axis i) (axis j)

theorem trace_test (S : Field) (p : Event) : tested traceTest S p = Trace S p := by
  simp only [tested,traceTest,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fin.sum_univ_succ]
  simp [Trace,Idx]

lemma cart_vector (x : Event) : cart (vector x) = x := rfl

theorem dual_test (S : Field) (p x y : Event) : tested (dual x y) S p = S p x y := by
  have he (u : Event) : ∑ i, vector u i • axis i = u := (cart_sum _).trans (cart_vector u)
  have hc : S p x y = S p (∑ i, vector x i • axis i) (∑ j, vector y j • axis j) := by
    rw [he,he]
  rw [hc]
  simp only [tested,dual,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Four arbitrary fixed linear readings and the trace still have a
smooth local nullspace at any prescribed scale. -/
theorem blind_trace (L : Fin k → Test) (hk : k ≤ 4) (o : Event) (hr : 0 < r) :
    ∃ V : Field, V ≠ 0 ∧ Regular V ∧ (∀ x y, ContDiff ℝ ∞ (fun p => V p x y)) ∧
      (∀ p, r ≤ sqDist p o → V p = 0) ∧ (∀ p, Trace V p = 0) ∧
      ∀ p a, tested (L a) V p = 0 := by
  let L' : Fin (k+1) → Test := Fin.cases traceTest L
  obtain ⟨V,hv,hk',hs,ho,hz⟩ := local_kernel L' (by omega) o hr
  exact ⟨V,hv,hk',hs,ho,fun p => (trace_test V p).symm.trans (hz p 0),
    fun p a => hz p a.succ⟩

lemma trace_add (S T : Field) (p : Event) :
    Trace (S+T) p = Trace S p + Trace T p := by
  simp only [Trace,Pi.add_apply,LinearMap.add_apply,Finset.sum_add_distrib]
  ring

theorem trace_failure (v : Fin k → Event) (hk : k ≤ 4) (hs : ScalarShell S) :
    ∃ T : Field, T ≠ S ∧ ScalarShell T ∧ (∀ p, Trace T p = Trace S p) ∧
      (∀ p a, T p (v a) (v a) = S p (v a) (v a)) ∧
      ∀ p ∈ patch, ∀ U : Event, ‖U.2‖ ≤ |U.1| → ∀ t, T (ray p U t) = S (ray p U t) := by
  obtain ⟨V,hv,hk',_,ho,htr,hz⟩ := blind_trace (fun a => dual (v a) (v a)) hk centre
    (r:=1/16) (by norm_num)
  have he := exterior ho
  refine ⟨S+V,perturbed_ne hv,he.preserve hk' hs,fun p => ?_,?_,?_⟩
  · rw [trace_add,htr,add_zero]
  · intro p a
    rw [Pi.add_apply,LinearMap.add_apply,LinearMap.add_apply,← dual_test V p,hz,add_zero]
  intro p hp U hu t
  rw [Pi.add_apply,he.zero hp hu,add_zero]

end Gravity.Flash.Pulse.Mask

namespace Gravity.Flash.Pulse.Velocity
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open Higher

variable {k : ℕ} {S T : Field} {J : Set ℕ}

def five : Fin 5 → Event :=
  ![probe 0 true,probe 0 false,probe 1 true,probe 1 false,probe 2 true]

theorem five_time (i : Fin 5) : ‖(five i).2‖ < |(five i).1| := by
  fin_cases i <;> simp [five] <;> exact timelike _ _

structure Five (S T : Field) : Prop where
  left : ScalarShell S
  right : ScalarShell T
  trace : ∀ p, Trace S p = Trace T p
  read : ∀ i, gap S T (five i) (five i) = 0

namespace Five

private lemma form (h : Five S T) (p : Event) (i : Fin 3) (a : Bool) :
    gap S T (probe i a) (probe i a) p =
      4*gap S T clock clock p + (if a then 4 else -4)*gap S T (spatialAxis i) clock p
        + gap S T (spatialAxis i) (spatialAxis i) p := by
  cases a <;> simp only [gap,probe,ite_true,Bool.false_eq_true,ite_false,map_add,map_neg,
    map_smul,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,
    h.left.regular.symmetric p clock (spatialAxis i),
    h.right.regular.symmetric p clock (spatialAxis i)] <;> ring

private lemma relation (h : Five S T) (p : Event) :
    gap S T (spatialAxis 0) clock p = 0 ∧ gap S T (spatialAxis 1) clock p = 0 ∧
    gap S T (spatialAxis 2) clock p = -(13/4)*gap S T clock clock p := by
  have hh : -gap S T clock clock p +
      (∑ i, gap S T (spatialAxis i) (spatialAxis i) p) = 0 := by
    simp only [gap,clock,spatialAxis,Finset.sum_sub_distrib]
    have he := h.trace p
    unfold Trace at he
    linarith
  rw [Fin.sum_univ_three] at hh
  have h₀ := congrFun (h.read 0) p
  have h₁ := congrFun (h.read 1) p
  have h₂ := congrFun (h.read 2) p
  have h₃ := congrFun (h.read 3) p
  have h₄ := congrFun (h.read 4) p
  simp [five,h.form] at h₀ h₁ h₂ h₃ h₄
  refine ⟨by linarith,by linarith,by linarith⟩

def drift := clock + (13/4:ℝ) • spatialAxis 2

lemma transport (h : Five S T) (p : Event) :
    d drift (gap S T clock clock) p = 0 := by
  have hd := (h.left.regular.smooth clock clock).sub (h.right.regular.smooth clock clock)
  have hm : DifferentiableAt ℝ (gap S T clock clock) p := hd.differentiable one_ne_zero p
  have he (x : Event) : d x (gap S T x clock) p =
      fderiv ℝ (fun q => S q x clock) p x - fderiv ℝ (fun q => T q x clock) p x := by
    unfold d gap
    rw [fderiv_fun_sub ((h.left.regular.smooth x clock).differentiable one_ne_zero p)
      ((h.right.regular.smooth x clock).differentiable one_ne_zero p)]
    rfl
  have hc : d clock (gap S T clock clock) p =
      ∑ i, d (spatialAxis i) (gap S T (spatialAxis i) clock) p := by
    simp only [he,Finset.sum_sub_distrib]
    exact congrArg₂ (·-·) (h.left.regular.conserved clock p) (h.right.regular.conserved clock p)
  have h₀ : gap S T (spatialAxis 0) clock = 0 := funext fun q => (h.relation q).1
  have h₁ : gap S T (spatialAxis 1) clock = 0 := funext fun q => (h.relation q).2.1
  have h₂ : gap S T (spatialAxis 2) clock = fun q => -(13/4)*gap S T clock clock q :=
    funext fun q => (h.relation q).2.2
  rw [Fin.sum_univ_three,h₀,h₁,h₂] at hc
  simp [d,fderiv_const_mul hm] at hc
  simp only [d,drift,map_add,map_smul,smul_eq_mul]
  linarith

lemma energy (h : Five S T) : gap S T clock clock = 0 := by
  have hd := (h.left.regular.smooth clock clock).sub (h.right.regular.smooth clock clock)
  funext p
  have hh (t : ℝ) : HasDerivAt (fun s => gap S T clock clock (p+s • drift)) 0 t := by
    have hu : HasDerivAt (fun s => p+s • drift) drift t := by
      simpa using (((hasDerivAt_id' t).smul_const drift).const_add p)
    have hx : Differentiable ℝ (gap S T clock clock) := hd.differentiable one_ne_zero
    rw [← h.transport (p+t • drift)]
    exact (hx _).hasFDerivAt.comp_hasDerivAt _ hu
  let a := 2+|p.1|+‖p.2‖
  have ha : 0 < a := by unfold a; positivity
  have ho : p+a • drift ∉ shell := by
    intro hm
    change abs (‖p.2 + a • drift.2‖ - |p.1 + a*drift.1|) ≤ 3/2 at hm
    have hs : drift.2 = (13/4:ℝ) • axes 2 := by simp [drift,spatialAxis,clock]
    have ht : drift.1 = 1 := by simp [drift,spatialAxis,clock]
    have hu := norm_sub_le (p.2 + a • drift.2) p.2
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha,hs,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 13/4),axes.norm_eq_one,mul_one] at hu
    rw [ht,mul_one,hs] at hm
    have hx := abs_add_le p.1 a
    rw [abs_of_pos ha] at hx
    unfold a at *
    linarith [(abs_le.mp hm).2,abs_nonneg p.1,norm_nonneg p.2]
  have hz : gap S T clock clock (p+a • drift) = 0 :=
    sub_eq_zero.mpr ((h.left.shell_support _ ho _ _).trans (h.right.shell_support _ ho _ _).symm)
  have he := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) 0 a
  simpa only [zero_smul,add_zero,hz,Pi.zero_apply] using he

theorem unique (h : Five S T) : S = T := by
  refine Six.unique ⟨h.left,h.right,?_⟩
  intro i a
  have hp (j : Fin 3) : gap S T (probe j true) (probe j true) = 0 := by
    fin_cases j
    · exact h.read 0
    · exact h.read 2
    exact h.read 4
  have hz : gap S T (spatialAxis i) clock = 0 := by
    funext p
    have he := h.relation p
    rw [h.energy,Pi.zero_apply,mul_zero] at he
    fin_cases i
    · exact he.1
    · exact he.2.1
    exact he.2.2
  funext p
  have he := congrFun (hp i) p
  rw [h.form,hz,Pi.zero_apply,mul_zero] at he
  rw [h.form,hz,Pi.zero_apply,mul_zero]
  exact he

end Five

theorem five_unique (hs : ScalarShell S) (ht : ScalarShell T) (hJ : ¬ BddAbove J)
    (he : ∀ p, Trace S p = Trace T p) (hr : ∀ i, Read J (five i) S T) : S = T :=
  Five.unique ⟨hs,ht,he,fun i => (hr i).equal hs ht (five_time i) hJ⟩

def Calibrated (k : ℕ) (J : Set ℕ) :=
  ∃ V : Fin k → Event, (∀ i, ‖(V i).2‖ < |(V i).1|) ∧
    ∀ S T, ScalarShell S → ScalarShell T → (∀ p, Trace S p = Trace T p) →
      (∀ i, Read J (V i) S T) → S = T

def Determines (k : ℕ) (J : Set ℕ) (C : Field → Prop) :=
  ∃ V : Fin k → Event, (∀ i, ‖(V i).2‖ < |(V i).1|) ∧
    ∀ S T, C S → C T → (∀ i, Read J (V i) S T) → S = T

def ZeroTrace (S : Field) := ∀ p, Trace S p = 0

def Strong (ε : ℝ) (S : Field) :=
  Twins.Positive S ∧ LinearBound S ∧ Twins.Small S ε

lemma monotone {C D : Field → Prop} (h : Determines k J C) (hcd : ∀ S, D S → C S) :
    Determines k J D := by
  obtain ⟨V,hv,he⟩ := h
  exact ⟨V,hv,fun _ _ hs ht => he _ _ (hcd _ hs) (hcd _ ht)⟩

lemma Calibrated.tracefree (h : Calibrated k J) :
    Determines k J (fun S => ScalarShell S ∧ ZeroTrace S) := by
  obtain ⟨V,hv,he⟩ := h
  exact ⟨V,hv,fun _ _ hs ht => he _ _ hs.1 ht.1 fun p => (hs.2 p).trans (ht.2 p).symm⟩

theorem sufficient (hk : 5 ≤ k) (hJ : ¬ BddAbove J) : Calibrated k J := by
  let e : Fin 5 ↪ Fin k := Fin.castLEEmb hk
  let V := Function.extend e five (fun _ => clock)
  have hv (a : Fin 5) : V (e a) = five a := e.injective.extend_apply five _ _
  refine ⟨V,?_,fun _ _ hs ht he hr => five_unique hs ht hJ he ?_⟩
  · intro l
    by_cases h : ∃ a, e a = l
    · obtain ⟨a,rfl⟩ := h
      rw [hv]
      exact five_time _
    have he : V l = clock := Function.extend_apply' five (fun _ => clock) l h
    simp [he,clock]
  intro i
  rw [← hv]
  exact hr _

theorem strong_background (h : Model S) (hl : LinearBound S) {ε c : ℝ}
    (hc : 0 < c) (hb : c * Dust.allowance ≤ 1) (he : c * Dust.allowance < ε) :
    Strong ε (augmented S c) ∧ ZeroTrace (augmented S c) := by
  have ht := h.augmented_strict hc hb
  refine ⟨⟨⟨ht.1.scalar,ht.1.smooth,fun p U hu => (ht.1.time p U hu).1,
    ht.1.light,ht.2.1,h.augmented_tests hc,ht.2.2⟩,hl.augmented c,?_⟩,ht.1.traceless⟩
  intro p hp v hv
  have hx : measured (augmented S c) p v = c * Dust.mean p v :=
    h.augmented_time c p (1,v) (hv.trans_eq abs_one.symm)
  rw [hx]
  exact ⟨mul_pos hc (Dust.mean_pos hp hv.le),
    (mul_le_mul_of_nonneg_left (Dust.mean_bound hp hv.le) hc.le).trans_lt he⟩

lemma small_amplitude {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c*Dust.allowance ≤ 1 ∧ c*Dust.allowance < ε := by
  have hd := Dust.allowance_pos
  refine ⟨min 1 (ε/2)/Dust.allowance,by positivity,?_,?_⟩
  · rw [div_mul_cancel₀ _ hd.ne']
    exact min_le_left _ _
  rw [div_mul_cancel₀ _ hd.ne']
  exact (min_le_right _ _).trans_lt (half_lt_self he)

/-- Even when both alternatives are trace free, a bounded set of orders
is insufficient on all timelike lines simultaneously. -/
theorem finite_trace {ε : ℝ} (he : 0 < ε) (hJ : BddAbove J) :
    ∃ S T, Strong ε S ∧ Strong ε T ∧ ZeroTrace S ∧ ZeroTrace T ∧
      AllMatching J S T ∧ S ≠ T := by
  obtain ⟨K⟩ := mollifier_exists
  obtain ⟨n,hn⟩ := hJ
  obtain ⟨c,hc,hb,he'⟩ := small_amplitude he
  have hu (m : ℕ) := strong_background (upper K m) (paired K m).2.2.2.1 hc hb he'
  have ht (p U : Event) (ht : ‖U.2‖ < |U.1|) (x y : Event) (j : ℕ) :=
    shifted_difference (upper K n).shell (upper K (n+1)).shell c p ht x y j
  refine ⟨_,_,(hu n).1,(hu (n+1)).1,(hu n).2,(hu (n+1)).2,?_,?_⟩
  · intro p U hu x y j hj
    have hh : j ≤ n := hn hj
    rw [← sub_eq_zero,ht p U hu,(zeros K n p hu x y j (by omega)).2,
      (zeros K (n+1) p hu x y j (by omega)).2,sub_zero]
  intro hz
  have hd := ht 0 clock (by simp [clock]) clock clock (n+4)
  have h₀ : Twins.measured (n+4) (low K n) 0 clock clock clock = 0 := by
    have hh (p : Event) : low K n p clock clock = 0 := by
      change stress (wave (raiseBy n (K.avg (weighted raw)))) 0 0 p = 0
      simp [stress,spatial,grad,show ((0,0):Event) = 0 by rfl]
    simp [Twins.measured,Twins.moment,hh]
  rw [hz,sub_self,(zeros K (n+1) 0 (U:=clock) (by simp [clock]) clock clock (n+4)
    (by omega)).2,sub_zero] at hd
  have hg := leading K n 0
  rw [h₀,← hd,sub_zero] at hg
  exact (mul_pos (multiplier_pos n) (by norm_num : (0:ℝ) < 960)).ne hg

theorem five_iff (k : ℕ) (J : Set ℕ) :
    (Calibrated k J ↔ 5 ≤ k ∧ ¬ BddAbove J) ∧
    (Determines k J (fun S => ScalarShell S ∧ ZeroTrace S) ↔ 5 ≤ k ∧ ¬ BddAbove J) := by
  have he (h : Determines k J (fun S => ScalarShell S ∧ ZeroTrace S)) :
      5 ≤ k ∧ ¬ BddAbove J := by
    obtain ⟨V,hv,hr⟩ := h
    constructor
    · by_contra hk
      obtain ⟨K⟩ := mollifier_exists
      have hs := (model K).shell.scalar
      have ht := (model K).traceless
      obtain ⟨_,hn,hT,htr,hz,_⟩ := Mask.trace_failure V (by omega) hs
      exact hn (hr _ _ ⟨hT,fun p => (htr p).trans (ht p)⟩ ⟨hs,ht⟩ fun i =>
        read_of_equal (funext fun p => sub_eq_zero.mpr (hz p i)))
    intro hJ
    obtain ⟨_,_,hs,ht,ht₁,ht₂,hm,hn⟩ := finite_trace one_pos hJ
    exact hn (hr _ _ ⟨hs.1.scalar,ht₁⟩ ⟨ht.1.scalar,ht₂⟩ fun i => read_of_matching hm (hv i))
  exact ⟨⟨fun h => he h.tracefree,fun h => sufficient h.1 h.2⟩,
    ⟨he,fun h => (sufficient h.1 h.2).tracefree⟩⟩

#print axioms Mask.blind_trace
#print axioms Mask.trace_failure
#print axioms Five.transport
#print axioms Five.energy
#print axioms Five.unique
#print axioms five_unique
#print axioms strong_background
#print axioms finite_trace
#print axioms five_iff

end Gravity.Flash.Pulse.Velocity
