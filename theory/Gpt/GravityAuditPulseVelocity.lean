import Gpt.GravityAuditPulseInfinite

/-!
Scalar timelike measurements. Six fixed velocities suffice by conservation.
Three spatial off-diagonal entries solve a symmetric first order system.
Its uniqueness proof below uses C¹ only, by integrating on a rectangle
and differentiating a compact line integral once.
-/
noncomputable section
namespace Gravity.Flash.Pulse.Velocity
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
open Gravity.Flash.Virial
open Higher

variable {F G H : Event → ℝ} {S T : Field} {U X Y Z p : Event} {R : ℝ} {J : Set ℕ}

private lemma d_cont (hf : ContDiff ℝ 1 F) (x : Event) : Continuous (d x F) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma along (h : ContDiff ℝ 1 F) (p x : Event) (a t : ℝ) :
    HasDerivAt (fun s => F (p + (a+s) • x)) (d x F (p+(a+t) • x)) t := by
  have he : HasDerivAt (fun s => p+(a+s) • x) x t := by
    simpa using ((((hasDerivAt_id' t).const_add a).smul_const x).const_add p)
  exact ((h.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt _ he

private def prim (X : Event) (R : ℝ) (F : Event → ℝ) (p : Event) :=
  ∫ t in Icc (-R) R, F (p+(R+t) • X)

private lemma prim_neg (X : Event) (R : ℝ) (F : Event → ℝ) (p : Event) :
    prim X R (-F) p = -prim X R F p := by simp only [prim,Pi.neg_apply,integral_neg]

private lemma prim_d (hf : ContDiff ℝ 1 F) (hR : 0 ≤ R) (p X : Event) :
    prim X R (d X F) p = F (p+(R+R) • X) - F p := by
  have hc : Continuous (fun t => d X F (p+(R+t) • X)) :=
    (d_cont hf _).comp (show Continuous (fun t => p+(R+t) • X) by fun_prop)
  rw [prim,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => along hf p X R t)
      (hc.intervalIntegrable _ _),add_neg_cancel,zero_smul,add_zero]

private lemma prim_deriv (hf : ContDiff ℝ 1 F) (p X Y : Event) (a R s : ℝ) :
    HasDerivAt (fun r => prim X R F (p+(a+r) • Y))
      (prim X R (d Y F) (p+(a+s) • Y)) s := by
  let L : ℝ → ℝ → Event := fun r t => p+(a+r) • Y+(R+t) • X
  have hc : Continuous (Function.uncurry L) := by unfold Function.uncurry L; fun_prop
  have hd (r t : ℝ) : HasDerivAt (fun u => F (L u t)) (d Y F (L r t)) r := by
    simp only [L,add_right_comm p ((a+_) • Y)]
    exact along hf _ Y a r
  exact finite_deriv (F:=fun r t => F (L r t)) (G:=fun r t => d Y F (L r t))
    (hf.continuous.comp hc) ((d_cont hf Y).comp hc) hd s R

/-- Integrating first along X, then using Y as a parameter, gives the
boundary identity. Varying the rectangle along Z recovers twice F(p). -/
theorem triangle (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G) (hh : ContDiff ℝ 1 H)
    (hR : 0 ≤ R) (p X Y Z : Event)
    (h₁ : d Z G = -d Y F) (h₂ : d Z H = -d X F) (h₃ : d Y H = -d X G)
    (hx : ∀ s t : ℝ, G (p+s • Z+t • Y+(R+R) • X) = 0)
    (hy : ∀ s t : ℝ, H (p+s • Z+(R+R) • Y+t • X) = 0)
    (hfx : F (p+(R+R) • X) = 0) (hfy : F (p+(R+R) • Y) = 0) : F p = 0 := by
  have he (s : ℝ) : prim Y R G (p+s • Z) = -prim X R H (p+s • Z) := by
    have hc : Continuous (fun t => G (p+s • Z+(R+t) • Y)) :=
      hg.continuous.comp (show Continuous (fun t => p+s • Z+(R+t) • Y) by fun_prop)
    have hd (t : ℝ) : HasDerivAt (fun u => prim X R H (p+s • Z+(R+u) • Y))
        (G (p+s • Z+(R+t) • Y)) t := by
      have ha := prim_deriv hh (p+s • Z) X Y R R t
      rw [h₃,prim_neg,prim_d hg hR,hx,zero_sub,neg_neg] at ha
      exact ha
    have hz : prim X R H (p+s • Z+(R+R) • Y) = 0 := by
      simp only [prim,hy,integral_zero]
    rw [prim,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
      hz,add_neg_cancel,zero_smul,add_zero,zero_sub]
  have ha := prim_deriv hg p Y Z 0 R 0
  have hb := prim_deriv hh p X Z 0 R 0
  simp only [zero_add,zero_smul,add_zero] at ha hb
  have ht := ha.unique (hb.neg.congr_of_eventuallyEq (Eventually.of_forall he))
  rw [h₁,h₂,prim_neg,prim_neg,prim_d hf hR,prim_d hf hR,hfx,hfy] at ht
  linarith

def spatialAxis (i : Fin 3) : Event := (0,axes i)

/-- The positive and negative readings are taken on distinct timelike
lines at speeds ±1/2, both with future orientation. -/
def probe (i : Fin 3) (sign : Bool) : Event :=
  (2:ℝ) • clock + if sign then spatialAxis i else -spatialAxis i

theorem timelike (i : Fin 3) (sign : Bool) :
    ‖(probe i sign).2‖ < |(probe i sign).1| := by
  cases sign <;> norm_num [probe,clock,spatialAxis,axes.norm_eq_one]

def gap (S T : Field) (x y : Event) := fun p => S p x y - T p x y

structure Six (S T : Field) : Prop where
  left : ScalarShell S
  right : ScalarShell T
  read : ∀ i sign, gap S T (probe i sign) (probe i sign) = 0

namespace Six

lemma smooth (h : Six S T) (x y : Event) : ContDiff ℝ 1 (gap S T x y) :=
  (h.left.regular.smooth x y).sub (h.right.regular.smooth x y)

lemma symm (h : Six S T) (x y : Event) : gap S T x y = gap S T y x := by
  funext p
  exact congrArg₂ (·-·) (h.left.regular.symmetric p x y) (h.right.regular.symmetric p x y)

lemma off (h : Six S T) (hp : p ∉ shell) (x y : Event) : gap S T x y p = 0 :=
  sub_eq_zero.mpr ((h.left.shell_support p hp x y).trans (h.right.shell_support p hp x y).symm)

lemma cons (h : Six S T) (w p : Event) :
    d clock (gap S T clock w) p =
      ∑ i, d (spatialAxis i) (gap S T (spatialAxis i) w) p := by
  have he (x : Event) : d x (gap S T x w) p =
      fderiv ℝ (fun q => S q x w) p x - fderiv ℝ (fun q => T q x w) p x := by
    unfold d gap
    rw [fderiv_fun_sub ((h.left.regular.smooth x w).differentiable one_ne_zero p)
      ((h.right.regular.smooth x w).differentiable one_ne_zero p)]
    rfl
  simp only [he,Finset.sum_sub_distrib,spatialAxis,clock,
    h.left.regular.conserved w p,h.right.regular.conserved w p]

lemma linear (h : Six S T) (i : Fin 3) (p : Event) :
    gap S T clock (spatialAxis i) p = 0 ∧
    gap S T (spatialAxis i) (spatialAxis i) p = -4 * gap S T clock clock p := by
  have ha := congrFun (h.read i true) p
  have hb := congrFun (h.read i false) p
  simp only [gap,probe,ite_true,Bool.false_eq_true,ite_false,map_add,map_neg,map_smul,
    LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,Pi.zero_apply,
    h.left.regular.symmetric p (spatialAxis i) clock,
    h.right.regular.symmetric p (spatialAxis i) clock] at ha hb
  unfold gap
  constructor <;> linarith

lemma mixed (h : Six S T) (i : Fin 3) : gap S T (spatialAxis i) clock = 0 := by
  rw [h.symm]
  exact funext (fun p => (h.linear i p).1)

lemma energy (h : Six S T) : gap S T clock clock = 0 := by
  have he (p : Event) : d clock (gap S T clock clock) p = 0 := by
    rw [h.cons]
    simp [h.mixed,d]
  funext p
  have hd (s : ℝ) : HasDerivAt (fun t => gap S T clock clock (p+t • clock)) 0 s := by
    simpa only [zero_add,he] using along (h.smooth clock clock) p clock 0 s
  let a := 2+|p.1|+‖p.2‖
  have ho : p+a • clock ∉ shell := by
    intro hm
    change abs (‖p.2+a • (0:Space)‖ - |p.1+a*1|) ≤ 3/2 at hm
    rw [smul_zero,add_zero,mul_one] at hm
    have := (abs_le.mp hm).1
    unfold a at *
    linarith [neg_le_abs p.1,le_abs_self (p.1+(2+|p.1|+‖p.2‖))]
  have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 0 a
  simpa only [zero_smul,add_zero,h.off ho,Pi.zero_apply] using hh

lemma diagonal (h : Six S T) (i : Fin 3) : gap S T (spatialAxis i) (spatialAxis i) = 0 := by
  funext p
  rw [(h.linear i p).2,h.energy,Pi.zero_apply,mul_zero]

lemma skew (h : Six S T) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    d (spatialAxis k) (gap S T (spatialAxis i) (spatialAxis k)) =
    -d (spatialAxis j) (gap S T (spatialAxis i) (spatialAxis j)) := by
  have he : ({i,j,k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hij,hik,hjk]
  funext p
  have hv := h.cons (spatialAxis i) p
  rw [h.symm clock,h.mixed,← he,Finset.sum_insert (by simp [hij,hik]),
    Finset.sum_insert (by simp [hjk]),Finset.sum_singleton,h.diagonal,
    h.symm (spatialAxis k) (spatialAxis i),h.symm (spatialAxis j) (spatialAxis i)] at hv
  simp [d] at hv
  simp only [Pi.neg_apply,d]
  linarith

private def L (p : Event) := 2+|p.1|+‖p.2‖

private lemma far (p q : Event) (i : Fin 3) (ht : q.1 = p.1)
    (hx : ⟪q.2,axes i⟫ = ⟪p.2,axes i⟫ + (L p+L p)) : q ∉ shell := by
  have hp := abs_real_inner_le_norm p.2 (axes i)
  have hq := abs_real_inner_le_norm q.2 (axes i)
  rw [axes.norm_eq_one,mul_one] at hp hq
  intro hh
  change abs (‖q.2‖ - |q.1|) ≤ 3/2 at hh
  rw [ht] at hh
  have hb := (le_abs_self _).trans hq
  have ha := (neg_le_abs _).trans hp
  unfold L at hx
  linarith [(abs_le.mp hh).2,norm_nonneg p.2,abs_nonneg p.1]

private lemma frontier (p : Event) (i : Fin 3) :
    p+(L p+L p) • spatialAxis i ∉ shell := by
  apply far p _ i
  · simp [spatialAxis]
  simp only [spatialAxis,Prod.snd_add,Prod.smul_snd,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,axes.norm_eq_one,one_pow,mul_one]

lemma cross (h : Six S T) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    gap S T (spatialAxis i) (spatialAxis j) = 0 := by
  funext p
  have h₁ := h.skew hij hik hjk
  have h₂ := h.skew hij.symm hjk hik
  have h₃ := h.skew hik.symm hjk.symm hij
  rw [h.symm (spatialAxis j) (spatialAxis i)] at h₂
  rw [h.symm (spatialAxis k) (spatialAxis j),h.symm (spatialAxis k) (spatialAxis i)] at h₃
  refine triangle (h.smooth _ _) (h.smooth _ _) (h.smooth _ _)
    (show 0 ≤ L p by unfold L; positivity) p _ _ _ h₁ h₂ h₃ ?_ ?_
    (h.off (frontier p i) _ _) (h.off (frontier p j) _ _)
  · intro s t
    apply h.off
    apply far p _ i
    · simp [spatialAxis]
    simp only [spatialAxis,Prod.snd_add,Prod.smul_snd,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,axes.norm_eq_one,one_pow,mul_one,
      axes.orthonormal.inner_eq_zero hik.symm,axes.orthonormal.inner_eq_zero hij.symm,
      mul_zero,add_zero]
  intro s t
  apply h.off
  apply far p _ j
  · simp [spatialAxis]
  simp only [spatialAxis,Prod.snd_add,Prod.smul_snd,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,axes.norm_eq_one,one_pow,mul_one,
    axes.orthonormal.inner_eq_zero hjk.symm,axes.orthonormal.inner_eq_zero hij,
    mul_zero,add_zero]

lemma spatial (h : Six S T) (i j : Fin 3) :
    gap S T (spatialAxis i) (spatialAxis j) = 0 := by
  by_cases he : i = j
  · rw [he,h.diagonal]
  obtain ⟨k,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin 3)).card < Finset.univ.card by simp [he])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact h.cross he (Ne.symm hk.2.1) (Ne.symm hk.2.2)

lemma entries (h : Six S T) (i j : Fin 4) : gap S T (axis i) (axis j) = 0 := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rw [axis_time]; exact h.energy
    | succ j => rw [axis_time,axis_space,h.symm]; exact h.mixed _
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [axis_time,axis_space]; exact h.mixed _
    | succ j => rw [axis_space,axis_space]; exact h.spatial _ _

theorem unique (h : Six S T) : S = T := by
  funext p
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have he (i j : Fin 4) : S p (axis i) (axis j) = T p (axis i) (axis j) :=
    sub_eq_zero.mp (congrFun (h.entries i j) p)
  let a : Fin 4 → ℝ := Fin.cases x.1 (fun i : Fin 3 => x.2 i)
  let b : Fin 4 → ℝ := Fin.cases y.1 (fun i : Fin 3 => y.2 i)
  have hx : x = ∑ i, a i • axis i := (cart_sum a).symm
  have hy : y = ∑ i, b i • axis i := (cart_sum b).symm
  rw [hx,hy]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,he]

end Six

/-- Only the measured observer's own contraction is used. -/
def Read (J : Set ℕ) (U : Event) (S T : Field) :=
  ∀ p : Event, ∀ j ∈ J, ∃ Z : Finset ℝ, j < Z.card ∧ ∀ s ∈ Z,
    Twins.measured j S (p-s • U) U U U = Twins.measured j T (p-s • U) U U U

theorem read_of_matching (h : AllMatching J S T) (ht : ‖U.2‖ < |U.1|) : Read J U S T :=
  fun p j hj => h.sampled ht p U U j hj

theorem read_of_equal (h : gap S T U U = 0) : Read J U S T := by
  intro p j _
  refine ⟨(Finset.range (j+1)).image (fun i : ℕ => (i:ℝ)),?_,fun s _ => ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
    exact Nat.lt_succ_self j
  have he (q : Event) : S q U U = T q U U := sub_eq_zero.mp (congrFun h q)
  simp only [Twins.measured,Twins.moment,he]

theorem Read.equal (h : Read J U S T) (hs : ScalarShell S) (ht : ScalarShell T)
    (hu : ‖U.2‖ < |U.1|) (hJ : ¬ BddAbove J) : gap S T U U = 0 := by
  have ha := data_of_shell hs hu
  have hb := data_of_shell ht hu
  funext p
  let f := fun t => gap S T U U (ray p U t)
  have hc : Continuous f := (ha p U U).1.sub (hb p U U).1
  have hd : HasCompactSupport f := (ha p U U).2.sub (hb p U U).2
  have hf : f = 0 := by
    refine sparse_recovery hc hd hJ fun j hj => ?_
    obtain ⟨Z,hz,he⟩ := h p j hj
    refine ⟨Z,hz,fun s h₀ => ?_⟩
    let q := p-s • U
    have hu' (t : ℝ) : ray q U (s+t) = ray p U t := by
      unfold q
      rw [ray,ray,add_smul,← add_assoc,sub_add_cancel]
    have hm : (∫ t, t^j * gap S T U U (ray q U t)) = 0 := by
      simp only [gap,mul_sub]
      rw [integral_sub (Twins.int_mul j (ha q U U).1 (ha q U U).2)
        (Twins.int_mul j (hb q U U).1 (hb q U U).2)]
      exact sub_eq_zero.mpr (he s h₀)
    rw [← integral_add_left_eq_self (fun t => t^j*gap S T U U (ray q U t)) s] at hm
    simp only [hu'] at hm
    exact hm
  simpa only [f,ray,zero_smul,add_zero,Pi.zero_apply] using congrFun hf 0

theorem six_unique (hs : ScalarShell S) (ht : ScalarShell T) (hJ : ¬ BddAbove J)
    (he : ∀ i sign, Read J (probe i sign) S T) : S = T :=
  Six.unique ⟨hs,ht,fun i sign => (he i sign).equal hs ht (timelike i sign) hJ⟩

#print axioms triangle
#print axioms timelike
#print axioms Six.energy
#print axioms Six.cross
#print axioms Six.unique
#print axioms Read.equal
#print axioms six_unique

end Gravity.Flash.Pulse.Velocity
