import Gpt.RootFlashMollifier

/-!
For each admissible line, choose a single interval on which all the
shifted integrands are supported. The same interval works for every
line whose intercept is sufficiently close. This local uniformity is
used for both Fubini and differentiation under the line integral.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {b v : Space} {t R : ℝ} {q : Event}

def impact (v b : Space) (q : Event) := b+q.1 • v - q.2

theorem shift_line (v b : Space) (t : ℝ) (q : Event) :
    line v b t - q = line v (impact v b q) (t-q.1) := by
  ext1
  · rfl
  change b+t • v - q.2 = b+q.1 • v - q.2 + (t-q.1) • v
  rw [sub_smul]
  abel

theorem norm_impact (hv : ‖v‖ ≤ 1) (hq : |q.1| + ‖q.2‖ ≤ 1/2) (b : Space) :
    ‖impact v b q‖ ≤ ‖b‖ + 1/2 := by
  have he := norm_add_le b (q.1 • v)
  rw [norm_smul,Real.norm_eq_abs] at he
  exact (norm_sub_le _ _).trans (by nlinarith [abs_nonneg q.1])

theorem inner_impact (hv : ‖v‖ = 1) (hq : |q.1| + ‖q.2‖ ≤ 1/2) (b : Space) :
    |⟪impact v b q,v⟫| ≤ |⟪b,v⟫| + 1/2 := by
  have hi := abs_real_inner_le_norm q.2 v
  rw [hv,mul_one] at hi
  rw [impact,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hv,one_pow,mul_one]
  exact (abs_sub _ _).trans (by linarith [abs_add_le ⟪b,v⟫ q.1])

def Cutoff (f : Event → ℝ) (v b : Space) (R : ℝ) :=
  ∀ (t : ℝ) (q : Event), R < |t| → |q.1|+‖q.2‖ ≤ 1/2 → f (line v b t - q) = 0

def Stable (f : Event → ℝ) (v b : Space) :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ c in 𝓝 b, Cutoff f v c R

theorem stable_time (hv : ‖v‖ < 1) (b : Space) : Stable raw v b := by
  have h : 0 < 1-‖v‖ := sub_pos.mpr hv
  refine ⟨(‖b‖+3)/(1-‖v‖),by positivity,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖b‖ < ‖b‖+1 by linarith))] with c hc
  intro t q ht hq
  rw [div_lt_iff₀ h] at ht
  apply raw_void
  left
  change ‖c+t • v - q.2‖+1 < |t-q.1|
  have hm := norm_add_le c (t • v)
  rw [norm_smul,Real.norm_eq_abs] at hm
  have he := abs_add_le (t-q.1) q.1
  rw [sub_add_cancel] at he
  linarith [norm_sub_le (c+t • v) q.2]

theorem stable_null (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) : Stable shifted v b := by
  let κ := (|⟪b,v⟫|+1/2 + 1)/2
  have hk : κ < 1 := by unfold κ;linarith
  have hl : |⟪b,v⟫| < κ-1/2 := by unfold κ;linarith
  have hg : Continuous (fun c : Space => |⟪c,v⟫|) := by fun_prop
  have he : 0 < 2*(1-κ) := by linarith
  refine ⟨(1+(‖b‖+2)^2)/(2*(1-κ))+1,by positivity,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖b‖ < ‖b‖+1 by linarith)),
    hg.continuousAt.eventually (gt_mem_nhds hl)] with c hc hd
  intro t q ht hq
  rw [shift_line]
  apply shifted_void hv (κ:=κ) _ hk
  · have hs : ‖impact v c q‖ ≤ ‖b‖+2 := by linarith [norm_impact hv.le hq c]
    have h₀ := abs_add_le (t-q.1) q.1
    rw [sub_add_cancel] at h₀
    have hu : (1+(‖b‖+2)^2)/(2*(1-κ)) < |t-q.1| := by
      linarith [norm_nonneg q.2]
    have hx := (div_lt_iff₀ he).mp hu
    linarith [pow_le_pow_left₀ (norm_nonneg _) hs 2]
  · linarith [inner_impact hv hq c]

#print axioms shift_line
#print axioms stable_time
#print axioms stable_null
end Gravity.Flash
