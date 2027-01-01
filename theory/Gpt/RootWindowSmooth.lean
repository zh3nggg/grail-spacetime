import Gpt.RootWindowRate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
Sharpness persists under any prescribed finite degree of regularity. Strict
positivity will allow a square root when prescribing the shear of a beam.
-/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set intervalIntegral Filter Topology
open scoped ContDiff

variable {F f : ℝ → ℝ} {a s t c d : ℝ} {T : Tests}

theorem back_regular {n : ℕ} (h : Monotone F) (hr : ContDiff ℝ n F) (d : ℝ) :
    ContDiff ℝ (n+1 : ℕ) (back d F) := by
  have he (x : ℝ) := back_derivative d h hr.continuous x
  have eq : deriv (back d F) = fun x => (F x - F (x-d))/d :=
    funext fun x => (he x).deriv
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv,eq]
  refine ⟨fun x => (he x).differentiableAt,by simp,?_⟩
  exact (hr.sub (hr.comp (contDiff_id.sub contDiff_const))).div_const d

theorem regularize (p : Fits T F) (n : ℕ) (h : s < t) :
    ∃ G, Fits T G ∧ ContDiff ℝ n G ∧ G 0 ≤ F 0 ∧ F s ≤ G t := by
  induction n generalizing t with
  | zero =>
    have hd := sub_pos.mpr h
    refine ⟨back (t-s) F,p.back hd,?_,(back_bounds hd p.1 0).2,?_⟩
    · simpa only [Nat.cast_zero,contDiff_zero] using back_continuous (t-s) p.1
    · simpa only [sub_sub_cancel] using (back_bounds hd p.1 t).1
  | succ n ih =>
    obtain ⟨u,hu,ht⟩ := exists_between h
    obtain ⟨G,hg,hc,h₀,h₁⟩ := ih hu
    have hd := sub_pos.mpr ht
    refine ⟨back (t-u) G,hg.back hd,back_regular hg.1 hc _,(back_bounds hd hg.1 0).2.trans h₀,?_⟩
    exact h₁.trans (by simpa only [sub_sub_cancel] using (back_bounds hd hg.1 t).1)

theorem regular_counter (n : ℕ) (h : ¬ Controls T t c) :
    ∃ f, Density T f ∧ ContDiff ℝ n f ∧ c < (∫ y in (0:ℝ)..t,f y) := by
  rw [sharp_continuous] at h
  push Not at h
  obtain ⟨s,hs,hc⟩ := h
  obtain ⟨G,hg,hd,h₀,h₁⟩ := regularize (envelope_fits T) (n+1) hs
  rw [Nat.cast_add,Nat.cast_one] at hd
  have hh : ContDiff ℝ n (deriv G) := hd.deriv'
  have di : Differentiable ℝ G := hd.differentiable (by simp)
  have he (x y : ℝ) : (∫ u in x..y,deriv G u) = G y-G x :=
    integral_eq_sub_of_hasDerivAt (fun z _ => (di z).hasDerivAt)
      (hh.continuous.intervalIntegrable _ _)
  refine ⟨deriv G,⟨hh.continuous,fun _ => hg.1.deriv_nonneg,?_⟩,hh,?_⟩
  · intro l b w x
    rw [he,sub_le_iff_le_add']
    exact hg.2 w x
  · rw [he]
    rw [envelope_zero] at h₀
    linarith

def lighten (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := (1-a)*f x + a

theorem lighten_integral (hf : Continuous f) (a x t : ℝ) :
    (∫ y in x..x+t, lighten a f y) = (1-a)*(∫ y in x..x+t,f y)+a*t := by
  unfold lighten
  rw [integral_add ((hf.intervalIntegrable x (x+t)).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
    add_sub_cancel_left,mul_comm t]

theorem Density.lighten_pos (g : Density T f) (ha : 0 < a) (hb : a ≤ 1) :
    Density T (lighten a f) ∧ (∀ x, 0 < lighten a f x) := by
  have hp (x : ℝ) : 0 < lighten a f x :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) (g.2.1 x)) ha
  refine ⟨⟨(continuous_const.mul g.1).add continuous_const,fun x => (hp x).le,?_⟩,hp⟩
  intro l b w x
  rw [lighten_integral g.1]
  linarith [mul_le_mul_of_nonneg_left (g.2.2 w x) (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left (T.baseline w) ha.le]

theorem positive_counter (n : ℕ) (h : ¬ Controls T t c) :
    ∃ f, Density T f ∧ ContDiff ℝ n f ∧ (∀ x, 0 < f x) ∧ c < ∫ y in (0:ℝ)..t,f y := by
  obtain ⟨f,g,hr,hf⟩ := regular_counter n h
  let I := ∫ y in (0:ℝ)..t,f y
  have hc : Continuous (fun a : ℝ => (1-a)*I+a*t) := by fun_prop
  have h₀ : c < (1-(0:ℝ))*I+0*t := by simpa [I] using hf
  have ht : Tendsto (fun a : ℝ => (1-a)*I+a*t) (𝓝[>] 0) (𝓝 ((1-0)*I+0*t)) :=
    hc.continuousWithinAt
  have e : ∀ᶠ a : ℝ in 𝓝[>] 0, c < (1-a)*I+a*t := ht.eventually (lt_mem_nhds h₀)
  obtain ⟨a,ha,ha₀,ha₁⟩ := (e.and (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))))).exists
  obtain ⟨hg,hp⟩ := g.lighten_pos (show 0<a from ha₀) (show a<1 from ha₁).le
  refine ⟨lighten a f,hg,(contDiff_const.mul hr).add contDiff_const,hp,?_⟩
  simpa only [zero_add] using
    (show c < ∫ y in (0:ℝ)..0+t,lighten a f y by rw [lighten_integral g.1,zero_add]; exact ha)

#print axioms regularize
#print axioms positive_counter
end Gravity.Windows
