import Gpt.RootFlashOpen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The pulse gives bounded Cartesian components. The same compact kernel
provides a uniform bound at all points of spacetime and support in a
constant-width shell. In particular every spatial slice is compactly
supported.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff Convolution

local instance : Measure.IsAddHaarMeasure (volume : Measure Event) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Space))
  infer_instance

def blend (F : Event → ℝ) (p : Event) := ∫ q, F q * raw (p-q)

variable {F : Event → ℝ}

theorem blend_grad (h : ContDiff ℝ ∞ F) (s : HasCompactSupport F) (a : Space) :
    grad a (blend F) = blend (grad a F) := by
  funext p
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have E := s.hasFDerivAt_convolution_left L (h.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
    raw_input.local_int p
  have i := (s.fderiv ℝ).convolutionExists_left (L.precompL Event)
    (h.fderiv_right (m:=∞) (by simp)).continuous raw_input.local_int p
  change fderiv ℝ (F ⋆[L, volume] raw) p (0,a) = _
  rw [E.fderiv,convolution_def,ContinuousLinearMap.integral_apply i]
  rfl

theorem blend_spatial (h : ContDiff ℝ ∞ F) (s : HasCompactSupport F) (a b : Space) :
    spatial a b (blend F) = blend (spatial a b F) := by
  unfold spatial
  rw [blend_grad h s,blend_grad (grad_smooth h b) (s.fderiv_apply ℝ (0,b))]

theorem blend_bound (h : Continuous F) (s : HasCompactSupport F) (p : Event) :
    |blend F p| ≤ 2 * ∫ q, ‖F q‖ := by
  rw [blend,←Real.norm_eq_abs,←integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((h.integrable_of_hasCompactSupport s).norm.const_mul 2)
  filter_upwards with q
  rw [norm_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (raw_bound _) (norm_nonneg _)

def shell : Set Event := {p | abs (‖p.2‖ - |p.1|) ≤ 3/2}

theorem shell_closed : IsClosed shell :=
  isClosed_le (f:=fun p : Event => abs (‖p.2‖ - |p.1|)) (by fun_prop) continuous_const

theorem raw_miss {p q : Event} (hp : p ∉ shell)
    (hq : |q.1|+‖q.2‖ ≤ 1/2) : raw (p-q) = 0 := by
  apply raw_void
  simp only [Prod.snd_sub,Prod.fst_sub]
  have h₁ := abs_sub_abs_le_abs_sub p.1 q.1
  have h₂ := norm_sub_le p.2 q.2
  have h₃ := abs_sub p.1 q.1
  have h₄ := norm_sub_norm_le p.2 q.2
  change ¬ abs (‖p.2‖ - |p.1|) ≤ 3/2 at hp
  rcases not_and_or.mp (mt abs_le.mpr hp) with h|h
  · left; linarith [neg_le_abs (|p.1|-|q.1|)]
  · right; linarith

namespace Mollifier
variable (K : Mollifier)

theorem support_avg : tsupport (K.avg raw) ⊆ shell := by
  apply closure_minimal _ shell_closed
  intro p h
  by_contra hp
  have H (q : Event) : K.k q * raw (p-q) = 0 := by
    by_cases hq : K.k q = 0
    · simp [hq]
    exact mul_eq_zero_of_right _ (raw_miss hp (K.domain q hq))
  exact h (by simp only [avg,H,integral_zero])

theorem support_hessian (u w : Space) :
    tsupport (spatial u w (K.avg raw)) ⊆ shell :=
  (tsupport_fderiv_apply_subset ℝ ((0,u):Event)).trans
    ((tsupport_fderiv_apply_subset ℝ ((0,w):Event)).trans K.support_avg)

theorem off (u w : Space) {p : Event} (hp : p ∉ shell) :
    stress (K.avg raw) u w p = 0 := by
  have H (a b : Space) : spatial a b (K.avg raw) p = 0 := by
    by_contra hz
    exact hp (K.support_hessian a b (subset_closure hz))
  simp only [stress,lap,H,Finset.sum_const_zero,mul_zero,sub_zero]

theorem slice (u w : Space) (t : ℝ) :
    HasCompactSupport (fun x : Space => stress (K.avg raw) u w (t,x)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Space) (|t|+3/2))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  apply hx
  apply K.off
  intro he
  change abs (‖x‖ - |t|) ≤ 3/2 at he
  linarith [(abs_le.mp he).2]

def limit (u w : Space) := 2 * ∫ q, ‖spatial u w K.k q‖

theorem hessian_bound (u w : Space) (p : Event) :
    |spatial u w (K.avg raw) p| ≤ K.limit u w := by
  change |spatial u w (blend K.k) p| ≤ _
  rw [blend_spatial K.smooth K.compact]
  exact blend_bound (spatial_smooth K.smooth u w).continuous
    ((K.compact.fderiv_apply ℝ ((0,w):Event)).fderiv_apply ℝ ((0,u):Event)) p

theorem bound (u w : Space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Event, |stress (K.avg raw) u w p| ≤ C := by
  let C := K.limit u w + |⟪u,w⟫| * ∑ i, K.limit (axes i) (axes i)
  have hc (p : Event) : |stress (K.avg raw) u w p| ≤ C := by
    refine (abs_sub _ _).trans (add_le_add (K.hessian_bound _ _ _) ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => K.hessian_bound (axes i) (axes i) p))
  exact ⟨C,(abs_nonneg _).trans (hc 0),hc⟩

end Mollifier

theorem shell_separation : IsOpen patch ∧ (0 : Event) ∈ patch ∧ ∃ S : Field,
    Separates S ∧ (∀ p ∉ shell, ∀ u w, S p u w = 0) ∧
    (∀ t : ℝ, ∀ u w, HasCompactSupport (fun x : Space => S (t,x) u w)) ∧
    ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |S p u w| ≤ C := by
  obtain ⟨K⟩ := mollifier_exists
  exact ⟨patch_open,patch_zero,_,K.separates,fun _ hp u w => K.off u.2 w.2 hp,
    fun t u w => K.slice u.2 w.2 t, fun u w => K.bound u.2 w.2⟩

#print axioms shell_separation
end Gravity.Flash
