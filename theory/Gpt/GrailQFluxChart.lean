import Gpt.GrailQConeField
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Velocity coordinates for a cone based at an arbitrary event.
All integrations by parts use the actual first derivative. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

abbrev Vel := Fin 3 → ℝ
abbrev Chart := ℝ × Vel

def C1 (S : Tensor) : Prop :=
  ∀ i j, ContDiff ℝ 1 (fun p => S p i j)

def a2 (v : Vel) := ∑ i, (v i)^2
def driver (v : Vel) : Pt := Fin.cases 1 v
def ray (o : Pt) (p : Chart) := affine o (driver p.2) p.1
def unitT : Chart := (1,0)
def unitX (i : Fin 3) : Chart := (0,Pi.single i 1)
def F (S : Tensor) (o : Pt) (i j : Fin 4) (p : Chart) := S (ray o p) i j
def W (S : Tensor) (o : Pt) (p : Chart) := reading S (ray o p) (driver p.2)
def gross (S : Tensor) (o : Pt) (p : Chart) := ∑ i, ∑ j, |F S o i j p|
def inside : Set Chart := {p | a2 p.2 < 1}
def mask (S : Tensor) (o : Pt) := inside.indicator (gross S o)
def FiniteCone (S : Tensor) (o : Pt) : Prop := Integrable (mask S o)

def AWEC (S : Tensor) (o : Pt) : Prop :=
  ∀ᵐ v : Vel, a2 v < 1 → 0 ≤ ∫ t : ℝ, W S o (t,v)

def sky : Set Vel := {v | a2 v = 1}

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

@[simp] lemma driver_time (v : Vel) : driver v 0 = 1 := rfl
@[simp] lemma driver_space (v : Vel) (i : Fin 3) : driver v i.succ = v i := rfl
@[simp] lemma sq_driver (v : Vel) : Cone.sq (driver v) = a2 v := rfl

lemma driver_light (hn : n ∈ sky) : Light (driver n) := by
  simpa [Light] using (show a2 n = 1 from hn)

lemma driver_future (hv : a2 v < 1) : Future (driver v) := by
  simpa [Future] using hv

@[fun_prop] lemma a2_smooth : ContDiff ℝ ∞ a2 := by unfold a2; fun_prop
@[fun_prop] lemma a2_cont : Continuous a2 := a2_smooth.continuous
@[fun_prop] lemma driver_smooth : ContDiff ℝ 1 driver := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i => exact (show ContDiff ℝ 1 (fun v : Vel => v i) by fun_prop)
@[fun_prop] lemma ray_smooth (o : Pt) : ContDiff ℝ 1 (ray o) := by
  change ContDiff ℝ 1 (fun p : Chart => o + p.1 • driver p.2)
  exact contDiff_const.add (contDiff_fst.smul (driver_smooth.comp contDiff_snd))

lemma C1.pull (h : C1 S) (o : Pt) (i j : Fin 4) : ContDiff ℝ 1 (F S o i j) :=
  (h i j).comp (ray_smooth o)

lemma C1.read_cont (h : C1 S) (o : Pt) : Continuous (W S o) := by
  have hd (i : Fin 4) := ((contDiff_pi.mp driver_smooth i).comp
    (contDiff_snd (E := ℝ))).continuous
  unfold W reading
  exact continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
    ((hd i).mul (h.pull o i j).continuous).mul (hd j)

lemma C1.total_cont (h : C1 S) (o : Pt) : Continuous (gross S o) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (h.pull o i j).continuous.abs

section Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {e x : E}

def D (e : E) (f : E → ℝ) (x : E) := fderiv ℝ f x e

lemma D.mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (e x : E) :
    D e (fun y => f y * g y) x = f x * D e g x + D e f x * g x := by
  unfold D
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _)]
  simp [mul_comm]

lemma D.add (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (e x : E) :
    D e (fun y => f y + g y) x = D e f x + D e g x := by
  unfold D
  rw [fderiv_fun_add (hf.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _)]
  rfl

lemma D.sum {ι : Type*} [Fintype ι] {h : ι → E → ℝ}
    (hh : ∀ i, ContDiff ℝ 1 (h i)) (e x : E) :
    D e (fun y => ∑ i, h i y) x = ∑ i, D e (h i) x := by
  unfold D
  rw [fderiv_fun_sum (fun i _ => (hh i).differentiable one_ne_zero x)]
  simp

lemma D.cont (hf : ContDiff ℝ 1 f) (e : E) : Continuous (D e f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma D.path (hf : ContDiff ℝ 1 f) (e x : E) :
    HasDerivAt (fun t : ℝ => f (x+t • e)) (D e f x) 0 := by
  have he : HasDerivAt (fun t : ℝ => x+t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  simpa [Function.comp_def,D] using
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 he)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
lemma D.integrable (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (e : E) :
    Integrable (D e f) μ :=
  (D.cont hf e).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e)

lemma D.zero (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (e : E) :
    (∫ x, D e f x ∂μ) = 0 := by
  have hi := D.integrable μ hf hc e
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ => (1:ℝ)) (g := f) (v := e)
    (by simp) (by simpa only [one_mul] using! hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc)
    (fun _ _ => by fun_prop) (fun x _ => hf.differentiable one_ne_zero x)
  simpa [D] using! he

end Directional

lemma volume_chart : (volume : Measure Chart).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Vel)).IsAddHaarMeasure
  infer_instance

#print axioms D.zero

end Gravity.QEI.Flux

/-! Conservation equations in the chart x = x₀ + tv.
There are no divisions by t, including at the vertex. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

def V (i : Fin 3) (p : Chart) := p.2 i
def Y (j : Fin 4) (p : Chart) := driver p.2 j
def T (p : Chart) := p.1

def stream (S : Tensor) (o : Pt) (i : Fin 3) (j : Fin 4) (p : Chart) :=
  F S o i.succ j p + V i p * F S o 0 j p

lemma V.smooth (i : Fin 3) : ContDiff ℝ 1 (V i) := by unfold V; fun_prop
lemma Y.smooth (j : Fin 4) : ContDiff ℝ 1 (Y j) :=
  (contDiff_pi.mp driver_smooth j).comp contDiff_snd
lemma T.smooth : ContDiff ℝ 1 T := contDiff_fst

lemma C1.stream_smooth (h : C1 S) (o : Pt) (i : Fin 3) (j : Fin 4) :
    ContDiff ℝ 1 (Flux.stream S o i j) :=
  (h.pull o i.succ j).add ((V.smooth i).mul (h.pull o 0 j))

lemma C1.actual (h : C1 S) (p : Pt) (k i j : Fin 4) :
    fderiv ℝ (fun x => S x i j) p (Pi.single k 1) = partialAt S p k i j := by
  have hh : HasDerivAt (fun u => Function.update p k u) (Pi.single k (1:ℝ)) (p k) := by
    rw [hasDerivAt_pi]
    intro a
    by_cases ha : a = k
    · subst a
      simpa using hasDerivAt_id' (p k)
    simpa [Function.update_of_ne,ha] using hasDerivAt_const (p k) (p a)
  have he := ((h i j).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (p k) hh
  simpa [partialAt,Function.comp_def] using he.deriv.symm

lemma direction_split (v : Vel) :
    driver v = Pi.single 0 1 + ∑ i : Fin 3, v i • (Pi.single i.succ 1 : Pt) := by
  funext k
  cases k using Fin.cases with
  | zero => simp [Finset.sum_apply]
  | succ k => simp [Finset.sum_apply,Pi.single_apply]

lemma C1.time (h : C1 S) (o : Pt) (i j : Fin 4) (p : Chart) :
    D unitT (F S o i j) p = partialAt S (ray o p) 0 i j +
      ∑ k : Fin 3, V k p * partialAt S (ray o p) k.succ i j := by
  have he (r : ℝ) : ray o (p + r • unitT) = ray o p + r • driver p.2 := by
    funext k
    simp [ray,affine,unitT]
    ring
  have hd := D.path (h.pull o i j) unitT p
  simp only [F,he] at hd
  have hx := hd.unique (D.path (h i j) (driver p.2) (ray o p))
  rw [hx,D,direction_split,map_add,map_sum,h.actual]
  simp only [map_smul,h.actual,smul_eq_mul,V]

lemma C1.space (h : C1 S) (o : Pt) (i j : Fin 4) (k : Fin 3) (p : Chart) :
    D (unitX k) (F S o i j) p = p.1 * partialAt S (ray o p) k.succ i j := by
  let e : Pt := Pi.single k.succ 1
  have he (r : ℝ) : ray o (p + r • unitX k) = ray o p + r • (p.1 • e) := by
    funext a
    cases a using Fin.cases with
    | zero => simp [ray,affine,unitX,e]
    | succ a =>
      by_cases ha : a = k <;> simp [ray,affine,unitX,e,ha]
      ring
  have hd := D.path (h.pull o i j) (unitX k) p
  simp only [F,he] at hd
  have hx := hd.unique (D.path (h i j) (p.1 • e) (ray o p))
  rw [hx,D,map_smul]
  simp only [e,h.actual,smul_eq_mul]

lemma D.V_self (i : Fin 3) (p : Chart) : D (unitX i) (V i) p = 1 := by
  have hd := D.path (V.smooth i) (unitX i) p
  have he (r : ℝ) : V i (p + r • unitX i) = p.2 i + r := by simp [V,unitX]
  simp only [he] at hd
  exact hd.unique ((hasDerivAt_id' (0:ℝ)).const_add (p.2 i))

lemma D.T_self (p : Chart) : D unitT T p = 1 := by
  have hd := D.path T.smooth unitT p
  have he (r : ℝ) : T (p + r • unitT) = p.1 + r := by simp [T,unitT]
  simp only [he] at hd
  exact hd.unique ((hasDerivAt_id' (0:ℝ)).const_add p.1)

lemma D.Y_time (j : Fin 4) (p : Chart) : D unitT (Y j) p = 0 := by
  have hd := D.path (Y.smooth j) unitT p
  have he (r : ℝ) : Y j (p + r • unitT) = Y j p := by simp [Y,unitT]
  simp only [he] at hd
  exact hd.unique (hasDerivAt_const 0 _)

lemma D.Y_space (i : Fin 3) (j : Fin 4) (p : Chart) :
    D (unitX i) (Y j) p = if j=i.succ then 1 else 0 := by
  by_cases hj : j = i.succ
  · subst j
    simp only [ite_true]
    exact D.V_self i p
  have hd := D.path (Y.smooth j) (unitX i) p
  have he (r : ℝ) : Y j (p + r • unitX i) = Y j p := by
    cases j using Fin.cases with
    | zero => simp [Y]
    | succ j =>
      have hn : j ≠ i := fun h => hj (congrArg Fin.succ h)
      simp [Y,unitX,hn]
  simp only [he] at hd
  simp only [hj,ite_false]
  exact hd.unique (hasDerivAt_const 0 _)

lemma C1.column (h : C1 S) (hc : Conserved S) (o : Pt) (j : Fin 4) (p : Chart) :
    (∑ i, D (unitX i) (stream S o i j) p) =
      3 * F S o 0 j p + p.1 * D unitT (F S o 0 j) p := by
  have he (i : Fin 3) :
      D (unitX i) (stream S o i j) p =
        F S o 0 j p + p.1 * partialAt S (ray o p) i.succ i.succ j +
        p.1 * (V i p * partialAt S (ray o p) i.succ 0 j) := by
    unfold stream
    rw [D.add (h.pull o _ _) ((V.smooth _).mul (h.pull o _ _)),
      D.mul (V.smooth _) (h.pull o _ _),h.space,h.space,D.V_self]
    ring
  have hh : (∑ i : Fin 3, partialAt S (ray o p) i.succ i.succ j) =
      partialAt S (ray o p) 0 0 j := by linarith only [hc (ray o p) j]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hh,h.time]
  simp
  ring

#print axioms C1.time
#print axioms C1.space
#print axioms C1.column

end Gravity.QEI.Flux

/-! The two exact, dimension-dependent self-similar flux identities. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

def density (S : Tensor) (o : Pt) (p : Chart) :=
  ∑ j : Fin 4, F S o 0 j p * Y j p

def J (S : Tensor) (o : Pt) (i : Fin 3) (p : Chart) :=
  ∑ j : Fin 4, stream S o i j p * Y j p

def correction (S : Tensor) (o : Pt) (p : Chart) :=
  ∑ i : Fin 3, stream S o i i.succ p

lemma C1.density_smooth (h : C1 S) (o : Pt) : ContDiff ℝ 1 (density S o) :=
  ContDiff.sum fun j _ => (h.pull o 0 j).mul (Y.smooth j)

lemma C1.J_smooth (h : C1 S) (o : Pt) (i : Fin 3) : ContDiff ℝ 1 (J S o i) :=
  ContDiff.sum fun j _ => (h.stream_smooth o i j).mul (Y.smooth j)

lemma C1.current_time (h : C1 S) (o : Pt) (p : Chart) :
    D unitT (density S o) p = ∑ j, D unitT (F S o 0 j) p * Y j p := by
  unfold density
  rw [D.sum (fun j => (h.pull o 0 j).mul (Y.smooth j))]
  simp only [D.mul (h.pull o _ _) (Y.smooth _),D.Y_time,mul_zero,zero_add]

lemma C1.current_space (h : C1 S) (o : Pt) (p : Chart) (i : Fin 3) :
    D (unitX i) (J S o i) p = stream S o i i.succ p +
      ∑ j, D (unitX i) (stream S o i j) p * Y j p := by
  unfold J
  rw [D.sum (fun j => (h.stream_smooth o i j).mul (Y.smooth j))]
  simp only [D.mul (h.stream_smooth o _ _) (Y.smooth _),D.Y_space,Finset.sum_add_distrib]
  simp [mul_ite]

theorem divergence (h : C1 S) (hc : Conserved S) (o : Pt) (p : Chart) :
    (∑ i, D (unitX i) (J S o i) p) =
      correction S o p + 3*density S o p + p.1 * D unitT (density S o) p := by
  simp only [h.current_space,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => D (unitX i) (stream S o i j) p * Y j p)]
  rw [h.current_time]
  simp only [← Finset.sum_mul,h.column hc,add_mul,mul_assoc,Finset.sum_add_distrib,
    ← Finset.mul_sum,correction,density]
  ring

theorem radial (S : Tensor) (o : Pt) (p : Chart) :
    (∑ i, V i p * J S o i p) =
      W S o p - (1 - a2 p.2) * density S o p := by
  have he (i : Fin 3) : V i p * J S o i p =
      (∑ j, driver p.2 i.succ * S (ray o p) i.succ j * driver p.2 j)
       + (p.2 i)^2 * density S o p := by
    simp only [J,density,stream,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [driver_space,F,V,Y]
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul]
  have hw : W S o p = density S o p +
      ∑ i : Fin 3, ∑ j, driver p.2 i.succ * S (ray o p) i.succ j * driver p.2 j := by
    rw [W,reading,Fin.sum_univ_succ]
    simp only [driver_time,one_mul,density,F,Y]
  rw [hw,a2]
  ring

#print axioms divergence
#print axioms radial

end Gravity.QEI.Flux

/-! No norm on the stress is changed while approaching light speed.
All estimates use the same sum of absolute coordinate entries. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

lemma a2_pos (v : Vel) : 0 ≤ a2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma coord_sq (v : Vel) (i : Fin 3) : (v i)^2 ≤ a2 v :=
  Finset.single_le_sum (f := fun i : Fin 3 => (v i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

lemma coord_le (hv : a2 v ≤ 1) (i : Fin 3) : |v i| ≤ 1 := by
  nlinarith only [coord_sq v i,hv,sq_abs (v i)]

lemma Y_le (hp : a2 p.2 ≤ 1) (j : Fin 4) : |Y j p| ≤ 1 := by
  cases j using Fin.cases with
  | zero => simp [Y]
  | succ j => exact coord_le hp j

lemma unit_ball : IsCompact {v | a2 v ≤ 1} := by
  refine (isCompact_closedBall (0 : Vel) 1).of_isClosed_subset
    (isClosed_le a2_cont continuous_const) ?_
  intro v hv
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact coord_le hv i

lemma sky_compact : IsCompact sky :=
  unit_ball.of_isClosed_subset (isClosed_eq a2_cont continuous_const)
    (fun _ hv => (show _ = (1:ℝ) from hv).le)

lemma gross_pos (S : Tensor) (o : Pt) (p : Chart) : 0 ≤ gross S o p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma mask_pos (S : Tensor) (o : Pt) (p : Chart) : 0 ≤ mask S o p :=
  Set.indicator_nonneg (fun _ _ => gross_pos S o _) _

lemma row_bound (S : Tensor) (o : Pt) (i : Fin 4) (p : Chart) :
    (∑ j, |F S o i j p|) ≤ gross S o p :=
  Finset.single_le_sum (f := fun i => ∑ j, |F S o i j p|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)

lemma entry_bound (S : Tensor) (o : Pt) (i j : Fin 4) (p : Chart) :
    |F S o i j p| ≤ gross S o p :=
  (Finset.single_le_sum (f := fun j => |F S o i j p|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (row_bound S o i p)

lemma density_bound (S : Tensor) (o : Pt) (hp : a2 p.2 ≤ 1) :
    |density S o p| ≤ gross S o p := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    (row_bound S o 0 p))
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Y_le hp j)

lemma W_bound (S : Tensor) (o : Pt) (hp : a2 p.2 ≤ 1) :
    |W S o p| ≤ gross S o p := by
  unfold W reading gross
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (Y_le hp j)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (Y_le hp i))

lemma stream_bound (S : Tensor) (o : Pt) (i : Fin 3) (j : Fin 4) (hp : a2 p.2 ≤ 1) :
    |stream S o i j p| ≤ 2 * gross S o p := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,two_mul]
  exact add_le_add (entry_bound _ _ _ _ _) ((mul_le_of_le_one_left (abs_nonneg _)
    (coord_le hp i)).trans (entry_bound _ _ _ _ _))

lemma J_bound (S : Tensor) (o : Pt) (i : Fin 3) (hp : a2 p.2 ≤ 1) :
    |J S o i p| ≤ 8 * gross S o p := by
  have he (j : Fin 4) : |stream S o i j p * Y j p| ≤ 2 * gross S o p := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Y_le hp j)).trans (stream_bound _ _ _ _ hp)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j _ => he j)).trans_eq ?_)
  simp
  ring

lemma correction_bound (S : Tensor) (o : Pt) (hp : a2 p.2 ≤ 1) :
    |correction S o p| ≤ 6 * gross S o p := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => stream_bound S o i i.succ hp)).trans_eq ?_)
  simp
  ring

#print axioms W_bound
#print axioms J_bound

end Gravity.QEI.Flux
