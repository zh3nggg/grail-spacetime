import Gpt.GrailQOneTest
import Gpt.GrailQNearCore

/-! Spatial mixed differences preserve the equation and every
previously stable velocity. Consequently all velocity derivatives
needed in the flux identity are evaluated on a common open set. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

def delta (S : Tensor) (w : Vel) : Tensor := Gap.shift S (flat (0,w)) - S

lemma delta_reg (h : C1 S) (w : Vel) : C1 (delta S w) :=
  fun i j => (shift_valid h _ i j).sub (h i j)

lemma delta_symm (hs : Symmetric S) (w : Vel) : Symmetric (delta S w) := by
  intro p i j
  change S (flat (0,w)+p) i j - S p i j = S (flat (0,w)+p) j i - S p j i
  rw [hs _ i j,hs p i j]

lemma delta_partial (h : C1 S) (w : Vel) (p : Pt) (k i j : Fin 4) :
    partialAt (delta S w) p k i j =
      partialAt (Gap.shift S (flat (0,w))) p k i j - partialAt S p k i j := by
  rw [← (delta_reg h w).actual,← (shift_valid h _).actual,← h.actual]
  have hg := ((((shift_valid h (flat (0,w))) i j).differentiable one_ne_zero p).hasFDerivAt.sub
    (((h i j).differentiable one_ne_zero p).hasFDerivAt)).fderiv
  exact congrArg (fun f : Pt →L[ℝ] ℝ => f (Pi.single k 1)) hg

lemma delta_conserved (h : C1 S) (hc : Conserved S) (w : Vel) : Conserved (delta S w) := by
  intro p j
  simp only [delta_partial h,Finset.sum_sub_distrib]
  linarith only [shift_conserved h hc (flat (0,w)) p j,hc p j]

lemma lifted (w b v : Vel) (t : ℝ) :
    flat (0,w)+chart b v t = chart (b+w) v t := by
  ext i
  cases i using Fin.cases with
  | zero => change 0+t=t; ring
  | succ i => change w i+(b i+t*v i) = b i+w i+t*v i; ring

lemma delta_chart (S : Tensor) (w b v : Vel) (t : ℝ) :
    delta S w (chart b v t) = S (chart (b+w) v t) - S (chart b v t) := by
  simp only [delta,Pi.sub_apply,Gap.shift,lifted]

lemma delta_stable (hv : v ∈ Stable S) (w : Vel) : v ∈ Stable (delta S w) := by
  obtain ⟨C,hC,hh⟩ := stable_tail hv
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨hv.1,r,hr,C*(1+norm3 w),?_⟩
  intro u hz t ht
  have hg := hu (show dist u v < r by rw [dist_eq_norm]; exact (norm3_sup _).trans_lt hz)
  rw [show flat (t,t • u) = chart 0 u t by unfold chart flat; rw [zero_add],
    delta_chart,zero_add,hg w t ht,hg 0 t,sub_zero]
  simp
  linarith [mul_nonneg hC.le (norm3_nonneg w)]

lemma delta_line (S : Tensor) (w b v : Vel) (t : ℝ) :
    line (delta S w) v b t = line S v (b+w) t - line S v b t := by
  change reading (delta S w) (chart b v t) (driver v) =
    reading S (chart (b+w) v t) (driver v) - reading S (chart b v t) (driver v)
  unfold reading
  simp only [delta_chart,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

lemma delta_ray (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (w b : Vel) :
    rayMoment (delta S w) n v b = rayMoment S n v (b+w) - rayMoment S n v b := by
  have hi (a : Vel) : Integrable (fun t => t^n * line S v a t) :=
    ((continuous_id.pow n).mul (read_continuous h v a)).integrable_of_hasCompactSupport
      (read_compact hv a).mul_left
  rw [← read_power (delta_reg h w) (delta_stable hv w),← read_power h hv,
    ← read_power h hv,← integral_sub (hi _) (hi _)]
  simp only [delta_line,mul_sub]

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

inductive Move (S : Tensor) : ℕ → Tensor → Prop
  | start : Move S 0 S
  | step {k : ℕ} {T : Tensor} (ht : Move S k T) (w : Vel) : Move S (k+1) (delta T w)

lemma Move.front (h : Move (delta S w) m T) : Move S (m+1) T := by
  induction h with
  | start => exact .step .start w
  | step _ u ih => exact .step ih u

lemma Move.reg (h : Move S m T) (hs : C1 S) : C1 T := by
  induction h with
  | start => exact hs
  | step _ w ih => exact delta_reg ih w

lemma Move.symmetry (h : Move S m T) (hs : Symmetric S) : Symmetric T := by
  induction h with
  | start => exact hs
  | step _ w ih => exact delta_symm ih w

lemma Move.conserved (h : Move S m T) (hs : C1 S) (hc : Conserved S) : Conserved T := by
  induction h with
  | start => exact hc
  | step hm w ih => exact delta_conserved (hm.reg hs) ih w

lemma Move.stable (h : Move S m T) (hv : v ∈ Stable S) : v ∈ Stable T := by
  induction h with
  | start => exact hv
  | step _ w ih => exact delta_stable ih w

lemma as_poly (h : C1 S) (hv : v ∈ Stable S) (n m : ℕ)
    (hh : ∀ T, Move S m T → ∀ b, rayMoment T n v b = 0) (a w : Vel) :
    ∃ P : Polynomial ℝ, P.degree < ↑m ∧ ∀ s, P.eval s = rayMoment S n v (a+s • w) := by
  induction m generalizing S with
  | zero =>
    exact ⟨0,by simp,fun _ => by rw [Polynomial.eval_zero, hh S .start]⟩
  | succ m ih =>
    apply by_steps
    · exact ((rayMoment_smooth h hv n).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable one_ne_zero
    intro x
    obtain ⟨Q,hq,hq'⟩ := ih (delta_reg h (x • w)) (delta_stable hv _)
      (fun T ht => hh T ht.front)
    refine ⟨Q,hq,fun s => ?_⟩
    rw [hq', delta_ray h hv,add_smul,add_assoc]

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

def ZeroOn (Ω : Set Vel) (S : Tensor) (n : ℕ) :=
  ∀ v ∈ Ω, ∀ b, rayMoment S n v b = 0

def SpentOn (Ω : Set Vel) (S : Tensor) (n : ℕ) :=
  ∀ v ∈ Ω, ∀ b, (n:ℝ)*row S (n-1) v 0 b = 0

lemma ZeroOn.gradient (ho : IsOpen Ω) (heΩ : Ω ⊆ Stable S) (hn : ZeroOn Ω S n) (h : C1 S) (hs : Symmetric S)
    (hv : v ∈ Ω) (b : Vel) (k : Fin 3) :
    D (ek k) (rayMoment S (n+1) v) b = -2 * row S n v k.succ b := by
  have he : (fun u => rayMoment S n u b) =ᶠ[𝓝 v] fun _ => (0:ℝ) :=
    by filter_upwards [ho.mem_nhds hv] with u hu using hn u hu b
  have hd := motion h hs (heΩ hv) n b k
  have hz : D (ek k) (fun u => rayMoment S n u b) v = 0 := by
    unfold D
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl
  linarith

lemma ZeroOn.spent (ho : IsOpen Ω) (heΩ : Ω ⊆ Stable S) (hn : ZeroOn Ω S n) (hn' : ZeroOn Ω S (n+1)) (h : C1 S)
    (hs : Symmetric S) : SpentOn Ω S (n+1) := by
  intro v hv b
  have hz : rayMoment S (n+1) v = fun _ => (0:ℝ) := funext (hn' v hv)
  have he (k : Fin 3) : row S n v k.succ b = 0 := by
    have hg := ZeroOn.gradient ho heΩ hn h hs hv b k
    rw [hz,Dconst] at hg
    linarith
  have h₀ := hn v hv b
  simp [dot_value,dot,lower,he] at h₀
  simp [h₀]

lemma ZeroOn.action_eq (ho : IsOpen Ω) (heΩ : Ω ⊆ Stable S) (hn : ZeroOn Ω S n) (h : C1 S) (hs : Symmetric S)
    (hv : v ∈ Ω) (z b : Vel) :
    action S n v (shield v) z b = defect v*(rim v z * D z (rayMoment S (n+1) v) b) := by
  have h₁ : D z (rayMoment S (n+1) v) b = -2 * dot z (lower S n v b) := by
    rw [expand_D,dot,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [ZeroOn.gradient ho heΩ hn h hs hv,lower]; ring
  have h₂ : action S n v (shield v) z b =
      -2 * rim v z * (defect v * (∑ k, z k * current S n v k b) +
        dot v z * (∑ k, v k * current S n v k b)) := by
    rw [action,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [shield_d]; ring
  rw [h₂,v_current,z_current,hn v hv,h₁]
  ring

lemma mean_slope (ho : IsOpen Ω) (heΩ : Ω ⊆ Stable S) (hn : ZeroOn Ω S n) (hp : SpentOn Ω S n) (h : C1 S) (hs : Symmetric S)
    (hc : Conserved S) (hv : v ∈ Ω) (a : Vel) (r : ℝ) :
    deriv (mean S (n+1) v a) r = 0 := by
  have hh := test_flux h hc (heΩ hv) n (shield_smooth v) (shield_compact (heΩ hv).1) a r
  have he (z : Vel) : action S n v (shield v) z (stretch a r z) =
      defect v * D 1 (fun s => Near.sample S (n+1) v a s z) r := by
    rw [ZeroOn.action_eq ho heΩ hn h hs hv,sample_slope h (heΩ hv)]
  simp_rw [he,hp v hv,mul_zero] at hh
  rw [integral_const_mul,integral_zero] at hh
  change D 1 (fun r => ∫ z, Near.sample S (n+1) v a r z) r = 0
  rw [(sample_local (heΩ hv) (n+1) a r).derive volume (sample_smooth h (heΩ hv) _ _)]
  exact (mul_eq_zero.mp hh).resolve_left (defect_pos (heΩ hv).1).ne'

lemma mean_value (ho : IsOpen Ω) (heΩ : Ω ⊆ Stable S) (hn : ZeroOn Ω S n) (hp : SpentOn Ω S n) (h : C1 S) (hs : Symmetric S)
    (hc : Conserved S) (hv : v ∈ Ω) (a : Vel) (r : ℝ) :
    mean S (n+1) v a r = (∫ z, rim v z) * rayMoment S (n+1) v a := by
  have hd : Differentiable ℝ (mean S (n+1) v a) :=
    fun s => ((sample_local (heΩ hv) _ a s).smooth volume (sample_smooth h (heΩ hv) _ _)).differentiableAt one_ne_zero
  rw [is_const_of_deriv_eq_zero hd (mean_slope ho heΩ hn hp h hs hc hv a) r 0]
  simp [mean,Near.sample,stretch,integral_mul_const]

end Gravity.QEI.Forward

/-! Move an arbitrary number of spatial differences onto the smooth
rim without differentiating the tensor twice. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

variable {χ ψ : ℝ → Vel → ℝ} {e : ℝ}

structure Kernel (χ : ℝ → Vel → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ.uncurry
  bound : ∃ K : ℝ, 0 < K ∧ ∀ e ∈ Icc (0:ℝ) 1, ∀ z, K < norm3 z → χ e z = 0

def brushed (χ : ℝ → Vel → ℝ) (w : Vel) (p : ℝ × Vel) (s : ℝ) :=
  D (-w) (χ p.1) (p.2 + s • (p.1 • (-w)))

def transfer (χ : ℝ → Vel → ℝ) (w : Vel) (e : ℝ) (z : Vel) :=
  ∫ s in Ioc (0:ℝ) 1, brushed χ w (e,z) s

lemma Kernel.slice (h : Kernel χ) (e : ℝ) : ContDiff ℝ ∞ (χ e) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma Kernel.brush (h : Kernel χ) (w : Vel) :
    ContDiff ℝ ∞ (brushed χ w).uncurry := by
  let f (p : (ℝ × Vel) × ℝ) := χ p.1.1
  have hf : ContDiff ℝ ∞ f.uncurry :=
    h.smooth.comp (((contDiff_fst.comp contDiff_fst).comp contDiff_fst).prodMk contDiff_snd)
  have hg : ContDiff ℝ ∞ (fun p : (ℝ × Vel) × ℝ => p.1.2 + p.2 • (p.1.1 • (-w))) :=
    (contDiff_snd.comp contDiff_fst).add
      (contDiff_snd.smul ((contDiff_fst.comp contDiff_fst).smul contDiff_const))
  exact hf.fderiv_apply hg contDiff_const (by simp)

lemma Kernel.pass (h : Kernel χ) (w : Vel) : Kernel (transfer χ w) := by
  constructor
  · have hk := isCompact_Icc (a := (0:ℝ)) (b := 1)
    exact ContDiff.parametric_integral (f := brushed χ w) hk Ioc_subset_Icc_self
      (measure_mono Ioc_subset_Icc_self |>.trans_lt hk.measure_lt_top).ne (h.brush w)
  obtain ⟨K,hK,hs⟩ := h.bound
  have hw := norm3_nonneg w
  refine ⟨K+norm3 w,by positivity,?_⟩
  intro e he z hz
  unfold transfer
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs'
  let u := s • (e • (-w))
  have hu : norm3 u ≤ norm3 w := by
    unfold u
    rw [norm3_mul,norm3_mul,abs_of_pos hs'.1,abs_of_nonneg he.1,norm3_neg]
    exact (mul_le_of_le_one_left (mul_nonneg he.1 hw) hs'.2).trans
      (mul_le_of_le_one_left hw he.2)
  have hh : K < norm3 (z+u) := by
    have hg := norm3_add (z+u) (-u)
    rw [add_neg_cancel_right,norm3_neg] at hg
    linarith
  have heq : χ e =ᶠ[𝓝 (z+u)] fun _ => (0:ℝ) := by
    filter_upwards [norm3_cont.continuousAt.eventually (lt_mem_nhds hh)] with y hy
    exact hs e he y hy
  change fderiv ℝ (χ e) (z+u) (-w) = 0
  rw [heq.fderiv_eq,fderiv_const_apply]
  rfl

lemma Kernel.step (h : Kernel χ) (e : ℝ) (z w : Vel) :
    χ e (z + e • (-w)) - χ e z = e * transfer χ w e z := by
  have hd (s : ℝ) : HasDerivAt (fun t => χ e (z+t • (e • (-w))))
      (e * brushed χ w (e,z) s) s := by
    have ht : HasDerivAt (fun t => z+t • (e • (-w))) (e • (-w)) s := by
      simpa using ((hasDerivAt_id' s).smul_const (e • (-w))).const_add z
    have hd' := ((h.slice e).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s ht
    simpa [brushed,D,map_smul,Function.comp_def] using hd'
  have hc : Continuous (fun s => e * brushed χ w (e,z) s) :=
    continuous_const.mul ((h.brush w).continuous.comp
      (continuous_const.prodMk continuous_id))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable (0:ℝ) 1)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    one_smul,zero_smul,add_zero] at ht
  exact ht.symm

lemma Kernel.compact (h : Kernel χ) (he : e ∈ Icc (0:ℝ) 1) :
    HasCompactSupport (χ e) := by
  obtain ⟨K,_,hk⟩ := h.bound
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) K) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm3_sup z).trans (not_lt.mp fun h => hz (hk e he z h))

lemma rim_kernel (hv : a2 v < 1) : Kernel (fun _ => rim v) := by
  constructor
  · have hd : ContDiff ℝ ∞ (dot v) :=
      ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_apply ℝ _ _)
    have ho : ContDiff ℝ ∞ (oval v) := (contDiff_const.mul a2_smooth).add (hd.pow 2)
    exact (smooth_slope.comp (ho.sub contDiff_const)).comp contDiff_snd
  exact ⟨span v,zero_lt_one.trans_le (span_le hv),fun _ _ _ hu =>
    Classical.byContradiction fun hz => hu.not_ge (rim_bounds hv hz).2⟩

end Gravity.QEI.Forward
