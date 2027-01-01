import Gpt.GravityAuditVirial
import Gpt.RootFlashArea

/-!
Coordinate transfer for the trace-free obstruction. This file connects
the conserved bilinear fields with the Cartesian cone calculation.
All hypotheses are expressed using the original spacetime derivatives.
-/

noncomputable section
namespace Gravity.Flash.Virial
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Gravity.QEI.Cone Gravity.QEI.Flux
open Gravity.QEI.Flux.Virial

variable {S : Field} {o : Event} {r : ℝ}

def cart : Pt →L[ℝ] Event :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p 0, WithLp.toLp 2 (fun i : Fin 3 => p i.succ))
      map_add' := by
        intro x y
        ext <;> rfl
      map_smul' := by
        intro a x
        ext <;> rfl }

def axis (i : Fin 4) := cart (Pi.single i 1)

@[simp] lemma axis_time : axis 0 = (1,0) := by
  ext i
  · change (Pi.single (0:Fin 4) (1:ℝ) : Pt) 0 = 1
    simp
  · change (Pi.single (0:Fin 4) (1:ℝ) : Pt) i.succ = 0
    simp

@[simp] lemma axis_space (i : Fin 3) : axis i.succ = (0,axes i) := by
  apply Prod.ext
  · change (Pi.single i.succ (1:ℝ) : Pt) 0 = 0
    simp
  ext j
  change (Pi.single i.succ (1:ℝ) : Pt) j.succ = axes i j
  simp [axes,Pi.single_apply,EuclideanSpace.single]

def spatialVec (v : Vel) : Space := WithLp.toLp 2 v

lemma norm_spatial (v : Vel) : ‖spatialVec v‖ = Real.sqrt (a2 v) := by
  rw [EuclideanSpace.norm_eq]
  simp [spatialVec,a2,Real.norm_eq_abs]

lemma cart_split (t : ℝ) (v : Vel) : cart (Fin.cases t v) = (t,spatialVec v) := rfl
lemma cart_driver (v : Vel) : cart (driver v) = (1,spatialVec v) := rfl

lemma cart_sum (u : Pt) : ∑ i, u i • axis i = cart u := by
  have he : (∑ i, u i • (Pi.single i (1:ℝ) : Pt)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,axis] using congrArg cart he

def coords (S : Field) (o : Event) : Tensor :=
  fun p i j => S (o + cart p) (axis i) (axis j)

def Trace (S : Field) (p : Event) :=
  -S p (1,0) (1,0) + ∑ i : Fin 3, S p (0,axes i) (0,axes i)

structure Regular (S : Field) : Prop where
  smooth : ∀ u v, ContDiff ℝ 1 (fun p => S p u v)
  symmetric : ∀ p u v, S p u v = S p v u
  conserved : ∀ w p, fderiv ℝ (fun q => S q (1,0) w) p (1,0) =
    ∑ i : Fin 3, fderiv ℝ (fun q => S q (0,axes i) w) p (0,axes i)

lemma Regular.c1 (h : Regular S) (o : Event) : C1 (coords S o) :=
  fun i j => (h.smooth (axis i) (axis j)).comp (contDiff_const.add cart.contDiff)

lemma Regular.symm (h : Regular S) (o : Event) : Symmetric (coords S o) :=
  fun p i j => h.symmetric (o + cart p) (axis i) (axis j)

lemma Regular.partial (h : Regular S) (o : Event) (p : Pt) (k i j : Fin 4) :
    partialAt (coords S o) p k i j =
      fderiv ℝ (fun q => S q (axis i) (axis j)) (o + cart p) (axis k) := by
  rw [← (h.c1 o).actual]
  let a := fun x => S x (axis i) (axis j)
  let b := fun u => o + cart u
  have ha : Differentiable ℝ a := (h.smooth (axis i) (axis j)).differentiable one_ne_zero
  have hb : HasFDerivAt b cart p := cart.hasFDerivAt.const_add o
  have he := (ha (b p)).hasFDerivAt.comp p hb
  change fderiv ℝ (a ∘ b) p (Pi.single k 1) = _
  rw [he.fderiv]
  rfl

lemma Regular.cons (h : Regular S) (o : Event) : Conserved (coords S o) := by
  intro p j
  simp only [h.partial,axis_time,axis_space]
  exact neg_add_eq_zero.mpr (h.conserved (axis j) (o + cart p))

lemma trace_free (h : ∀ x, Trace S x = 0) (o : Event) : TraceFree (coords S o) := by
  intro p
  simp only [coords,axis_time,axis_space]
  have he := h (o + cart p)
  unfold Trace at he
  linarith

lemma read_coords (S : Field) (o : Event) (p u : Pt) :
    reading (coords S o) p u = S (o + cart p) (cart u) (cart u) := by
  rw [← cart_sum u]
  simp only [reading,coords,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma read_line (S : Field) (o : Event) (v : Vel) (t : ℝ) :
    W (coords S o) 0 (t,v) =
      S (Gravity.Flash.ray o (1,spatialVec v) t) (1,spatialVec v) (1,spatialVec v) := by
  have he : Gravity.QEI.Flux.ray (0:Pt) (t,v) = t • driver v := by
    funext i
    simp [Gravity.QEI.Flux.ray,affine]
  rw [W,he,read_coords,map_smul,cart_driver]
  rfl

def Energy (S : Field) (o : Event) : Prop :=
  ∀ U : Event, ‖U.2‖ < |U.1| → 0 ≤ ∫ t : ℝ, S (Gravity.Flash.ray o U t) U U

def Loss (S : Field) (o : Event) : Prop :=
  ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    Integrable (fun t => S (Gravity.Flash.ray o U t) U U) ∧ (∫ t : ℝ, S (Gravity.Flash.ray o U t) U U) < 0

def Core (S : Field) (o : Event) (r : ℝ) : Prop :=
  ∀ p : Event, ‖p.2‖ + r < |p.1| → ∀ u v, S (o+p) u v = 0

lemma core_transfer (h : Core S o r) : InteriorVoid (coords S o) 0 r := by
  intro t x hx i j
  rw [coords,zero_add,cart_split]
  exact h (t,spatialVec x) (by simpa only [norm_spatial] using hx) _ _

lemma energy_transfer (h : Energy S o) : AWEC (coords S o) 0 := by
  filter_upwards with v hv
  simp_rw [read_line]
  apply h
  change ‖spatialVec v‖ < |(1:ℝ)|
  rw [norm_spatial,abs_one,Real.sqrt_lt (a2_pos v) zero_le_one]
  simpa using hv

lemma loss_transfer (h : Loss S o) : NegativeCap (coords S o) 0 := by
  have hn : ![1,0,0] ∈ sky := by
    change a2 ![1,0,0] = 1
    norm_num [a2,Fin.sum_univ_succ]
  refine ⟨univ,isOpen_univ,⟨⟨_,hn⟩,mem_univ _⟩,?_⟩
  intro n _
  have hx : a2 n.val = 1 := n.property
  obtain ⟨hi,hl⟩ := h (1,spatialVec n.val) one_ne_zero
    (by change ‖spatialVec n.val‖ = |(1:ℝ)|; rw [norm_spatial,hx,Real.sqrt_one,abs_one])
  refine ⟨_,hl,?_⟩
  simp only [hard,primitive,read_line]
  exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id

/-- The nonzero components can be chosen in the original orthonormal frame. -/
def Peaks (S : Field) (o : Event) (r : ℝ) :=
  ∃ b : ℝ, 0 < b ∧ ∀ N : ℝ, ∃ p : Event, N < |p.1| ∧
    ‖p.2‖ < |p.1| ∧ |p.1| ≤ ‖p.2‖ + r ∧
    ∃ i j : Fin 4, b * |p.1| < |S (o+p) (axis i) (axis j)|

theorem cost (h : Regular S) (hz : ∀ x, Trace S x = 0)
    (ht : Energy S o) (hl : Loss S o) (hr : 0 < r) (hu : Core S o r) :
    Floored (coords S o) 0 ∧ PeakCost (coords S o) 0 r ∧ Peaks S o r := by
  obtain ⟨hb,hk⟩ := shell_peaks (h.c1 o) (h.cons o) (h.symm o) (trace_free hz o)
    (energy_transfer ht) hr (core_transfer hu) (loss_transfer hl)
  refine ⟨hb,hk,?_⟩
  obtain ⟨_,b,_,h₁,h₂⟩ := hk
  refine ⟨b,h₁,?_⟩
  intro N
  obtain ⟨t,ht,_,x,hx,hy,i,j,hij⟩ := h₂ N
  refine ⟨(t,spatialVec x),ht,?_,?_,i,j,?_⟩
  · simpa only [norm_spatial] using hx
  · simpa only [norm_spatial] using hy
  simpa only [coords,zero_add,cart_split] using hij

def Sublinear (S : Field) (o : Event) :=
  ∀ c : ℝ, 0 < c → ∃ N : ℝ, ∀ p : Event, N < |p.1| →
    ∀ i j : Fin 4, |S (o+p) (axis i) (axis j)| ≤ c * |p.1|

theorem forced_trace (h : Regular S) (ht : Energy S o) (hl : Loss S o)
    (hr : 0 < r) (hu : Core S o r) (hm : Sublinear S o) :
    ∃ p, Trace S p ≠ 0 := by
  by_contra! hz
  obtain ⟨b,hb,hp⟩ := (cost h hz ht hl hr hu).2.2
  obtain ⟨N,hN⟩ := hm b hb
  obtain ⟨p,hp,_,_,i,j,he⟩ := hp N
  exact he.not_ge (hN p hp i j)

theorem sublinear_bounded (o : Event)
    (h : ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |S p u w| ≤ C) :
    Sublinear S o := by
  choose C hc hd using h
  let M := ∑ i, ∑ j, C (axis i) (axis j)
  intro c hx
  refine ⟨M / c,?_⟩
  intro p hp i j
  have hh : C (axis i) (axis j) ≤ M := by
    refine (Finset.single_le_sum (f := fun a => C (axis i) (axis a))
      (fun a _ => hc _ _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun a => ∑ j, C (axis a) (axis j))
      (fun a _ => Finset.sum_nonneg fun b _ => hc _ _) (Finset.mem_univ i)
  exact (hd _ _ _).trans ((hh.trans ((div_lt_iff₀ hx).mp hp).le).trans_eq (mul_comm _ _))

theorem bounded_trace (h : Separates S)
    (hu : ∀ p ∉ shell, ∀ u w, S p u w = 0)
    (hb : ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |S p u w| ≤ C) :
    ∃ p, Trace S p ≠ 0 := by
  have h₀ : Regular S :=
    ⟨fun u v => (h.smooth u v).of_le (by simp),h.symm,h.conserved⟩
  have ht : Energy S 0 := by
    intro U hU
    exact (h.time 0 U hU U U).2.2.ge
  have hl : Loss S 0 := by
    intro U hU hV
    obtain ⟨hi,hj⟩ := h.light 0 patch_zero U hU hV
    exact ⟨(hi U U).2,hj.trans_lt (mul_neg_of_neg_of_pos (by norm_num) (abs_pos.mpr hU))⟩
  have hv : Core S 0 (3/2) := by
    intro p hp u v
    rw [zero_add]
    apply hu
    intro hh
    have hh' : abs (‖p.2‖ - |p.1|) ≤ 3/2 := hh
    linarith [(abs_le.mp hh').1]
  exact forced_trace h₀ ht hl (by norm_num : (0:ℝ) < 3/2) hv (sublinear_bounded _ hb)

/-- Nonvacuous contrast. There actually is a bounded field meeting
the line conditions, and every such field in this shell has nonzero trace. -/
theorem bounded_exists_with_trace : IsOpen patch ∧ (0 : Event) ∈ patch ∧
    ∃ S : Field, Separates S ∧ Total S ∧ (∀ p ∉ shell, ∀ u w, S p u w = 0) ∧
      (∀ t : ℝ, ∀ u w, HasCompactSupport (fun x : Space => S (t,x) u w)) ∧
      (∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |S p u w| ≤ C) ∧ ∃ p, Trace S p ≠ 0 := by
  obtain ⟨ho,hp,S,h,hm,hu,ht,hb⟩ := bounded_open
  exact ⟨ho,hp,S,h,hm,hu,ht,hb,bounded_trace h hu hb⟩

#print axioms cost
#print axioms forced_trace
#print axioms bounded_trace
#print axioms bounded_exists_with_trace

end Gravity.Flash.Virial

