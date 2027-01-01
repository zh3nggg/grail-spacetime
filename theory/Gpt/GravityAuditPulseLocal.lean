import Gpt.GravityAuditPulseMask

/-!
The polynomial ambiguity can be placed inside any ball. For the physical
example choose a small ball in the allowed outer part of the shell,
spacelike separated from every event in the observation patch. All fields
are built from actual Cartesian derivatives and true affine line integrals.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Mask
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open MvPolynomial

variable {n k : ℕ} {S T : Field} {o p U : Event} {r : ℝ} {B : Coeffs n}

def vector : Event →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Fin.cases p.1 (fun i : Fin 3 => p.2 i)
      map_add' := by
        intro x y
        funext i
        cases i using Fin.cases <;> rfl
      map_smul' := by
        intro a x
        funext i
        cases i using Fin.cases <;> rfl }

lemma vector_cart (x : Vec) : vector (cart x) = x := by
  funext i
  cases i using Fin.cases <;> rfl

lemma vector_axis (i : Idx) : vector (axis i) = Pi.single i 1 :=
  vector_cart _

def dual (v w : Event) : Test := fun i j => vector v i * vector w j

def assemble (A : Event → Test) : Field := fun p =>
  LinearMap.mk₂ ℝ (fun x y : Event => ∑ i, ∑ j, dual x y i j * A p i j)
    (fun x y z => by simp only [dual,map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib])
    (fun a x y => by simp only [dual,map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum])
    (fun x y z => by simp only [dual,map_add,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib])
    (fun a x y => by
      simp only [dual,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,mul_assoc,Finset.mul_sum])

lemma assemble_apply (A : Event → Test) (p x y : Event) :
    assemble A p x y = ∑ i, ∑ j, dual x y i j * A p i j := rfl

lemma assemble_row (A : Event → Test) (p : Event) (i : Idx) (y : Event) :
    assemble A p (axis i) y = ∑ j, vector y j * A p i j := by
  rw [assemble_apply,Finset.sum_eq_single i]
  · simp [dual,vector_axis]
  · intro l _ hl
    simp [dual,vector_axis,Pi.single_eq_of_ne hl]
  simp

lemma assemble_entry (A : Event → Test) (p : Event) (i j : Idx) :
    assemble A p (axis i) (axis j) = A p i j := by
  rw [assemble_row]
  simp [vector_axis,Pi.single_apply]

def localValues (B : Coeffs n) (r : ℝ) (o : Event) : Event → Test :=
  fun p i j => bump r (entry B i j) (vector (p-o))

def localField (B : Coeffs n) (r : ℝ) (o : Event) : Field :=
  assemble (localValues B r o)

lemma local_smooth (B : Coeffs n) (r : ℝ) (o x y : Event) :
    ContDiff ℝ ∞ (fun p => localField B r o p x y) := by
  simp only [localField,assemble_apply,localValues]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul ?_
  exact (bump_smooth r _).comp (vector.contDiff.comp (contDiff_id.sub contDiff_const))

lemma local_symm (B : Coeffs n) (r : ℝ) (o p x y : Event) :
    localField B r o p x y = localField B r o p y x := by
  simp only [localField,assemble_apply,dual,localValues]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [entry_symm B i j,mul_comm (vector x i)]

lemma local_ne (hb : B ≠ 0) (hr : 0 < r) (o : Event) : localField B r o ≠ 0 := by
  intro h
  obtain ⟨x,i,j,hij⟩ := bump_nonzero hb hr
  have he : localField B r o (o+cart x) (axis i) (axis j) = 0 := by rw [h]; rfl
  rw [localField,assemble_entry,localValues,add_sub_cancel_left,vector_cart] at he
  exact hij he

lemma local_invisible {L : Fin k → Test} (hs : ∀ i, sample (L i) B = 0) (r : ℝ)
    (o p : Event) (a : Fin k) :
    (∑ i, ∑ j, L a i j * localField B r o p (axis i) (axis j)) = 0 := by
  simp only [localField,assemble_entry]
  exact bump_sample (hs a) r _

lemma local_deriv (B : Coeffs n) (r : ℝ) (o p w : Event) (i : Idx) :
    d (axis i) (fun q => localField B r o q (axis i) w) p =
      ∑ j, vector w j * (scale r (vector (p-o)) *
        eval (vector (p-o)) (radial r i (entry B i j))) := by
  have ht := ray_deriv (local_smooth B r o (axis i) w) p (axis i) 0
  simp only [zero_smul,add_zero] at ht
  apply ht.unique
  have he (t : ℝ) : vector (p + t • axis i - o) =
      vector (p-o) + t • Pi.single i 1 := by
    rw [add_sub_right_comm,map_add,map_smul,vector_axis]
  simp only [localField,assemble_row,localValues,he]
  exact HasDerivAt.fun_sum fun j _ =>
    (bump_deriv r (entry B i j) (vector (p-o)) i).const_mul (vector w j)

theorem local_regular (hc : ∀ j, balance r j B = 0) (o : Event) :
    Regular (localField B r o) := by
  refine ⟨fun x y => (local_smooth B r o x y).of_le (by simp),local_symm B r o,?_⟩
  intro w p
  have he : d (axis 0) (fun q => localField B r o q (axis 0) w) p =
      ∑ i : Fin 3, d (axis i.succ) (fun q => localField B r o q (axis i.succ) w) p := by
    simp only [local_deriv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [balance_zero (hc j),map_sum,Finset.mul_sum,Finset.mul_sum]
  simpa only [d,axis_time,axis_space] using he

def sqDist (p o : Event) := (p.1-o.1)^2 + ‖p.2-o.2‖^2

lemma shape_space (r : ℝ) (p o : Event) :
    eval (vector (p-o)) (shape r) = r-sqDist p o := by
  have he : ‖p.2-o.2‖^2 = ∑ i : Fin 3, ((p.2-o.2) i)^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs,sq_abs]
  rw [shape_value,Fin.sum_univ_succ,sqDist,he]
  rfl

lemma outside (B : Coeffs n) (hp : r ≤ sqDist p o) : localField B r o p = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [localField,assemble_apply,localValues,bump,shape_space,
    expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hp),zero_mul,mul_zero,
    Finset.sum_const_zero,LinearMap.zero_apply]

/-- Every positive radius and centre allow a smooth nonzero ambiguity.
The constants defining the k scalar probes are completely arbitrary. -/
theorem local_kernel (L : Fin k → Test) (hk : k ≤ 5) (o : Event) (hr : 0 < r) :
    ∃ V : Field, V ≠ 0 ∧ Regular V ∧ (∀ x y, ContDiff ℝ ∞ (fun p => V p x y)) ∧
      (∀ p, r ≤ sqDist p o → V p = 0) ∧
      ∀ p a, (∑ i, ∑ j, L a i j * V p (axis i) (axis j)) = 0 := by
  obtain ⟨B,hb,hs,hc⟩ := kernel L hk r
  exact ⟨_,local_ne hb hr o,local_regular hc o,local_smooth B r o,fun _ => outside B,
    fun p a => local_invisible hs r o p a⟩

theorem blind (v w : Fin k → Event) (hk : k ≤ 5) (o : Event) (hr : 0 < r) :
    ∃ V : Field, V ≠ 0 ∧ Regular V ∧ (∀ x y, ContDiff ℝ ∞ (fun p => V p x y)) ∧
      (∀ p, r ≤ sqDist p o → V p = 0) ∧ ∀ p a, V p (v a) (w a) = 0 := by
  obtain ⟨B,hb,hs,hc⟩ := kernel (fun a => dual (v a) (w a)) hk r
  exact ⟨_,local_ne hb hr o,local_regular hc o,local_smooth B r o,fun _ => outside B,
    fun p a => bump_sample (hs a) r (vector (p-o))⟩

def centre : Event := (0,axes 0)

def Exterior (V : Field) :=
  ∀ p : Event, V p ≠ 0 → p ∈ shell ∧ 1/2 < ‖p.2‖ - |p.1|

lemma exterior {V : Field} (h : ∀ p, 1/16 ≤ sqDist p centre → V p = 0) :
    Exterior V := by
  intro p hp
  have ht := lt_of_not_ge (mt (h p) hp)
  change (p.1-0)^2 + ‖p.2-axes 0‖^2 < 1/16 at ht
  rw [sub_zero] at ht
  have ha : |p.1| < 1/4 := by
    have := sq_abs p.1
    nlinarith [sq_nonneg ‖p.2-axes 0‖]
  have hb : ‖p.2-axes 0‖ < 1/4 := by nlinarith [sq_nonneg p.1]
  have hm := abs_norm_sub_norm_le p.2 (axes 0)
  rw [axes.norm_eq_one] at hm
  obtain ⟨hx,hy⟩ := abs_le.mp hm
  refine ⟨?_,by linarith⟩
  change abs (‖p.2‖ - |p.1|) ≤ 3/2
  exact abs_le.mpr ⟨by linarith,by linarith [abs_nonneg p.1]⟩

lemma Exterior.zero {V : Field} (h : Exterior V) (hp : p ∈ patch)
    (hu : ‖U.2‖ ≤ |U.1|) (t : ℝ) : V (ray p U t) = 0 := by
  by_contra he
  have hh := (h _ he).2
  change 1/2 < ‖p.2+t • U.2‖ - |p.1+t*U.1| at hh
  have ha := norm_add_le p.2 (t • U.2)
  rw [norm_smul,Real.norm_eq_abs] at ha
  have hb := abs_sub (p.1+t*U.1) p.1
  rw [add_sub_cancel_left,abs_mul] at hb
  change |p.1|+‖p.2‖ < 1/2 at hp
  linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg t)]

lemma add_regular (h : Regular S) (k : Regular T) : Regular (S+T) := by
  refine ⟨fun x y => (h.smooth x y).add (k.smooth x y),
    fun p x y => congrArg₂ (·+·) (h.symmetric p x y) (k.symmetric p x y),?_⟩
  intro w p
  have he (x : Event) : fderiv ℝ (fun q => (S+T) q x w) p x =
      fderiv ℝ (fun q => S q x w) p x + fderiv ℝ (fun q => T q x w) p x := by
    simp only [Pi.add_apply,LinearMap.add_apply]
    rw [fderiv_fun_add ((h.smooth x w).differentiable one_ne_zero p)
      ((k.smooth x w).differentiable one_ne_zero p)]
    rfl
  simp only [he,Finset.sum_add_distrib,h.conserved w p,k.conserved w p]

open Gravity.QEI.Flux in
theorem Exterior.preserve (he : Exterior T) (hk : Regular T) (h : ScalarShell S) :
    ScalarShell (S+T) := by
  have hh (p : Event) (hp : p ∈ patch) (v : Vel) (hv : a2 v ≤ 1) :
      (fun t => W (coords (S+T) p) 0 (t,v)) = (fun t => W (coords S p) 0 (t,v)) := by
    have hu : ‖spatialVec v‖ ≤ |(1:ℝ)| := by
      rw [norm_spatial,abs_one]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv
    funext t
    rw [read_line,read_line,Pi.add_apply,he.zero hp (U:=(1,spatialVec v)) hu,add_zero]
  refine ⟨add_regular h.regular hk,?_,?_,?_⟩
  · intro p hp x y
    have hz : T p = 0 := by_contra fun ht => hp (he _ ht).1
    rw [Pi.add_apply,hz,add_zero,h.shell_support _ hp x y]
  · intro p hp
    filter_upwards [h.observers p hp] with v hv ha
    rw [hh p hp v ha.le]
    exact hv ha
  intro p hp v hv
  unfold Gravity.QEI.Flux.Virial.response
  rw [hh p hp v hv.le]
  exact h.null p hp v hv

lemma perturbed_ne {V : Field} (hv : V ≠ 0) : S + V ≠ S := by
  intro he
  apply hv
  funext p
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hh : S p x y + V p x y = S p x y := congrArg (fun A : Field => A p x y) he
  exact add_left_cancel (hh.trans (add_zero _).symm)

/-- No fibre of any list of up to five pointwise linear measurements is
a singleton on ScalarShell. The perturbation is identically zero at every
event causally connected by a straight line to the patch. -/
theorem local_failure (L : Fin k → Test) (hk : k ≤ 5) (hs : ScalarShell S) :
    ∃ T : Field, T ≠ S ∧ ScalarShell T ∧
    (∀ p a, (∑ i, ∑ j, L a i j * T p (axis i) (axis j)) =
      ∑ i, ∑ j, L a i j * S p (axis i) (axis j)) ∧
    (∀ p ∈ patch, ∀ U : Event, ‖U.2‖ ≤ |U.1| → ∀ t, T (ray p U t) = S (ray p U t)) := by
  obtain ⟨V,hv,hk',_,ho,hz⟩ := local_kernel L hk centre (r:=1/16) (by norm_num)
  have he := exterior ho
  refine ⟨S+V,perturbed_ne hv,he.preserve hk' hs,?_,?_⟩
  · intro p a
    simp only [Pi.add_apply,LinearMap.add_apply,mul_add,Finset.sum_add_distrib,hz,add_zero]
  intro p hp U hu t
  rw [Pi.add_apply,he.zero hp hu,add_zero]

theorem squares_failure (v : Fin k → Event) (hk : k ≤ 5) (hs : ScalarShell S) :
    ∃ T : Field, T ≠ S ∧ ScalarShell T ∧ (∀ p a, T p (v a) (v a) = S p (v a) (v a)) ∧
    (∀ p ∈ patch, ∀ U : Event, ‖U.2‖ ≤ |U.1| → ∀ t, T (ray p U t) = S (ray p U t)) := by
  obtain ⟨V,hv,hk',_,ho,hz⟩ := blind v v hk centre (r:=1/16) (by norm_num)
  have he := exterior ho
  refine ⟨S+V,perturbed_ne hv,he.preserve hk' hs,?_,?_⟩
  · intro p a
    rw [Pi.add_apply,LinearMap.add_apply,LinearMap.add_apply,hz,add_zero]
  intro p hp U hu t
  rw [Pi.add_apply,he.zero hp hu,add_zero]

end Gravity.Flash.Pulse.Mask

namespace Gravity.Flash.Pulse.Velocity
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open Higher

variable {k : ℕ} {S T : Field} {J : Set ℕ}

def Identifiable (k : ℕ) (J : Set ℕ) :=
  ∃ V : Fin k → Event, (∀ i, ‖(V i).2‖ < |(V i).1|) ∧
    ∀ S T, ScalarShell S → ScalarShell T → (∀ i, Read J (V i) S T) → S = T

private theorem collection (hk : 6 ≤ k) :
    ∃ V : Fin k → Event, (∀ i, ‖(V i).2‖ < |(V i).1|) ∧
      ∀ i sign, ∃ l, V l = probe i sign := by
  let e : (Fin 3 × Bool) ↪ Fin k :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hk))
  let v : Fin 3 × Bool → Event := fun a => probe a.1 a.2
  let V := Function.extend e v (fun _ => clock)
  have hv (a : Fin 3 × Bool) : V (e a) = v a := e.injective.extend_apply v _ _
  refine ⟨V,?_,fun i sign => ⟨e (i,sign),hv (i,sign)⟩⟩
  intro l
  by_cases h : ∃ a, e a = l
  · obtain ⟨a,rfl⟩ := h
    rw [hv]
    exact timelike _ _
  have he : V l = clock := Function.extend_apply' v (fun _ => clock) l h
  simp [he,clock]

theorem six_iff (k : ℕ) (J : Set ℕ) :
    Identifiable k J ↔ 6 ≤ k ∧ ¬ BddAbove J := by
  constructor
  · rintro ⟨V,hv,he⟩
    constructor
    · by_contra hk
      obtain ⟨K⟩ := mollifier_exists
      have hs := (Twins.shell K).scalar
      obtain ⟨T,ht,ht',hz,_⟩ := Mask.squares_failure V (by omega) hs
      apply ht
      apply he _ _ ht' hs
      intro i
      exact read_of_equal (funext fun p => sub_eq_zero.mpr (hz p i))
    rintro ⟨n,hn⟩
    obtain ⟨S,T,hf,hs⟩ := sharp_ladder n
    have hm := hs.matches (J:=J) (fun _ hh => hn hh)
    exact hs.distinct (he _ _ hf.base.1.scalar hf.base.2.2.1.shell.scalar fun i =>
      read_of_matching hm (hv i))
  rintro ⟨hk,hJ⟩
  obtain ⟨V,hv,hh⟩ := collection hk
  refine ⟨V,hv,fun _ _ hs ht hz => six_unique hs ht hJ ?_⟩
  intro i sign
  obtain ⟨a,ha⟩ := hh i sign
  rw [← ha]
  exact hz a

#print axioms Mask.local_ne
#print axioms Mask.local_regular
#print axioms Mask.local_kernel
#print axioms Mask.blind
#print axioms Mask.Exterior.preserve
#print axioms Mask.local_failure
#print axioms Mask.squares_failure
#print axioms six_iff

end Gravity.Flash.Pulse.Velocity
