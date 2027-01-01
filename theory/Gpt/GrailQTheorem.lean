import Gpt.GrailQCuts
import Gpt.GrailQContinuity

/-!
Sharp criterion for a single null trace from timelike samples of a
fixed scalar contraction. An assertion about arbitrary real profiles,
not a characterization of stress tensors of quantum states.
-/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
variable {T : Profile} {w : ℝ → ℝ}

structure Regular (T : Profile) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => T p.1 p.2)
  uniform : UniformContinuous (fun p : ℝ × ℝ => T p.1 p.2)
  finite : ∀ v, Integrable (fun x => T x v)
  bounded : ∃ C > 0, (∀ u v, (1+|u|) * |T u v| ≤ C) ∧ ∀ v, (∫ x, |T x v|) ≤ C

theorem witness_regular (ha : 0 < a) : Regular (witness a) := by
  refine ⟨witness_smooth a,witness_uniform ha,witness_integrable a,
    a*(π+2),by positivity,?_,uniform_rays ha⟩
  exact fun u v => (witness_decay ha u v).trans (by nlinarith [Real.pi_pos])

theorem witness_cuts (a : ℝ) (hR : 1 ≤ R) :
    (∫ x in -R..R, witness a x 0) = nullRead (witness a) 0 := by
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),nullRead]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hh : R ≤ |u| := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact hu ⟨h₁,h₂.le⟩
  rw [witness_center,pulse_off (hR.trans hh),mul_zero]

theorem witness_windows (a : ℝ) (hR : 2 ≤ R) :
    center (witness a) R patch = nullRead (witness a) 0 := by
  obtain ⟨t,ht,he⟩ := center_cut (T := witness a) (witness_smooth a).continuous
    (by linarith : 0 < R)
  exact he.trans (witness_cuts a (by linarith [ht.1] : 1 ≤ t))

theorem witness_controlled (ha : 0 < a) (hr : 0 < r)
    (h : ∀ t, 0 < t → t ≤ r → a*√t ≤ w t) : Controlled w (witness a) := by
  refine ⟨min r (1/2),by positivity,?_⟩
  intro t ht hs u v hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  exact (witness_near ha u (hv.trans h₂)).trans
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) ha.le).trans (h t ht h₁))

/-- The obstruction works at arbitrarily small positive amplitude. -/
theorem critical (hk : 0 < K) (hn : ¬ Thin w) (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a ≤ b ∧ Controlled w (witness a) ∧
      Timelike K (witness a) ∧ Regular (witness a) ∧ nullRead (witness a) 0 < 0 ∧
      (∀ R, 1 ≤ R → (∫ x in -R..R, witness a x 0) = nullRead (witness a) 0) ∧
      (∀ R, 2 ≤ R → center (witness a) R patch = nullRead (witness a) 0) ∧
      (∀ v, v ≠ 0 → 0 < nullRead (witness a) v) ∧
      (∀ v, v ≠ 0 → |v| ≤ 1 → a/4000 ≤ nullRead (witness a) v) ∧
      (∀ v, v ≠ 0 → |v| ≤ 1/2 →
        (a/2000)*√|v| ≤ |witness a (1/√|v|) v - witness a (1/√|v|) 0|) := by
  unfold Thin at hn
  push Not at hn
  obtain ⟨c,r,hc,hr,h⟩ := hn
  let a := min b (min c K)
  have ha : 0 < a := lt_min hb (lt_min hc hk)
  have hs : a ≤ c ∧ a ≤ K := le_min_iff.mp (min_le_right b (min c K))
  refine ⟨a,ha,min_le_left _ _,witness_controlled ha hr ?_,witness_timelike ha hs.2,
    witness_regular ha,central_bad ha,fun _ => witness_cuts a,fun _ => witness_windows a,
    fun _ => off_good ha,fun _ => near_good ha,fun _ => witness_attains ha⟩
  intro t ht hh
  exact (mul_le_mul_of_nonneg_right hs.1 (Real.sqrt_nonneg _)).trans (h t ht hh).le

#print axioms witness_regular
#print axioms critical

end Gravity.QEI

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
variable {T : Profile} {w : ℝ → ℝ}

/-- The weakest sampling family already suffices for the upper limit
of ordinary symmetric cuts. Necessity persists for the full family of
all inertial lines with a smooth, uniformly decaying regular profile. -/
theorem classification (hk : 0 < K) (w : ℝ → ℝ) :
    (Thin w ↔ ∀ T : Profile, ProfileContinuous T → Controlled w T → Local K T →
      Recurrent T) ∧
    (Thin w ↔ ∀ T : Profile, ProfileContinuous T → Controlled w T → Local K T →
      Integrable (fun x => T x 0) → 0 ≤ nullRead T 0) ∧
    (Thin w ↔ ∀ T : Profile, Regular T → Controlled w T → Timelike K T →
      0 ≤ nullRead T 0) := by
  have hn : (∀ T : Profile, Regular T → Controlled w T → Timelike K T →
      0 ≤ nullRead T 0) → Thin w := by
    intro hp
    by_contra hb
    obtain ⟨a,_,_,hw,ht,hr,he,_⟩ := critical hk hb one_pos
    exact (not_lt.mpr (hp _ hr hw ht)) he
  refine ⟨⟨fun h _ hc hw hq => h.recurrent hk hc hw hq,?_⟩,
    ⟨fun h _ hc hw hq => h.anec hk hc hw hq,?_⟩,
    ⟨fun h _ hr hw ht =>
      h.anec hk hr.smooth.continuous hw ht.local_test (hr.finite 0),hn⟩⟩
  · intro h
    exact hn fun T hr hw ht =>
      (h T hr.smooth.continuous hw ht.local_test).integral (hr.finite 0)
  · intro h
    exact hn fun T hr hw ht =>
      h T hr.smooth.continuous hw ht.local_test (hr.finite 0)

/-- At every large dilation, not merely along a subsequence. -/
theorem all_scales (hk : 0 < K) (h : Little w) (hc : ProfileContinuous T)
    (hb : Controlled w T) (hq : Local K T) (hg : Fixture g) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, -ε ≤ center T R g :=
  h.refined.weak hk hc hb hq hg

#print axioms classification
#print axioms all_scales

end Gravity.QEI
