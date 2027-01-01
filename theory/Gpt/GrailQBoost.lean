import Gpt.GrailQLocal

/-! The limiting boost can be chosen for one good transverse scale.
No assumption of convergence of any integral along the whole ray is made. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
variable {T : Profile} {w : ℝ → ℝ} {M s c ε : ℝ}

lemma choose_cost (hx : 0 ≤ x) (he : 0 < ε) :
    ∃ M > 0, x/M^2 ≤ ε/2 := by
  let M := √(2*x/ε+1)
  have hm : 0 < M := by unfold M; positivity
  have hh : M^2 = 2*x/ε+1 := Real.sq_sqrt (by positivity)
  refine ⟨M,hm,?_⟩
  rw [div_le_iff₀ (by positivity),hh]
  have hw : ε*(2*x/ε) = 2*x := mul_div_cancel₀ _ he.ne'
  linarith

lemma choose_error (hx : 0 ≤ x) (he : 0 < ε) :
    ∃ c > 0, c*x ≤ ε/2 := by
  refine ⟨ε/2/(x+1),by positivity,?_⟩
  have he' : ε/2/(x+1)*(x+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ ε/2/(x+1))).trans_eq he'

lemma boost (hc : ProfileContinuous T) (hg : Fixture g) (hq : Centered K s T)
    (hs : 0 < s) (hM : 0 < M) (hR : 0 < R) (ht : 0 < t)
    (h₁ : t ≤ s) (h₂ : t ≤ (s/M)^2) (he : R * √t = M)
    (hb : radialBound T t (c*√t)) :
    -(K*penalty g/M^2) - c*(M*mass g) ≤ center T R g := by
  let d := t/R
  have hd : 0 < d := by unfold d; positivity
  have hd' : d*R = t := div_mul_cancel₀ _ hR.ne'
  have hp : d*R^2 ≤ s := by
    have hh := Real.sqrt_le_iff.mpr (And.intro (by positivity : 0 ≤ s/M) h₂)
    have hz := (le_div_iff₀ hM).mp hh
    rw [← he,mul_left_comm,← sq,Real.sq_sqrt ht.le] at hz
    rw [sq,← mul_assoc,hd',mul_comm]
    exact hz
  have hm : d*R^3 = M^2 := by
    rw [← he,mul_pow,Real.sq_sqrt ht.le,← hd']
    ring
  have hh := local_estimate hc hg hq hR hd hd' h₁ hp hb
  rw [hm,neg_div,show c*√t*(R*mass g) = c*(M*mass g) by rw [← he]; ring] at hh
  exact hh

theorem prepare (hc : ProfileContinuous T) (hg : Fixture g)
    (hk : 0 < K) (hq : Local K T) (he : 0 < ε) :
    ∃ M > 0, ∃ c > 0, ∃ κ > 0, ∀ t R : ℝ, 0 < t → t ≤ κ → 0 < R → R*√t = M →
      radialBound T t (c*√t) → -ε ≤ center T R g := by
  obtain ⟨s,hs,h⟩ := hq
  obtain ⟨M,hM,hu⟩ := choose_cost (mul_nonneg hk.le (penalty_pos g)) he
  obtain ⟨c,hc',hv⟩ := choose_error (mul_nonneg hM.le (mass_pos g)) he
  refine ⟨M,hM,c,hc',min s ((s/M)^2),by positivity,?_⟩
  intro t R ht htr hR hr hb
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp htr
  exact le_trans (by linarith only [hu,hv]) (boost hc hg h hs hM hR ht h₁ h₂ hr hb)

end Gravity.QEI

/-!
Arbitrary error bounds need not be monotone. To bound the trace up to t,
any larger radius z within the known tube may be used. Refinement is exactly
little-o for that monotone lower envelope, locally at every tube radius.
-/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
variable {T : Profile} {w : ℝ → ℝ} {M s c ε : ℝ}

def Refined (w : ℝ → ℝ) : Prop :=
  ∀ c κ : ℝ, 0 < c → 0 < κ → ∃ d > 0, ∀ t, 0 < t → t ≤ d →
    ∃ z, t ≤ z ∧ z ≤ κ ∧ w z ≤ c*√t

lemma Little.refined (h : Little w) : Refined w := by
  intro c κ hc hk
  obtain ⟨r,hr,hf⟩ := h c hc
  refine ⟨min r κ,lt_min hr hk,?_⟩
  intro t ht hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  exact ⟨t,le_rfl,h₂,hf t ht h₁⟩

lemma Refined.little_of_mono (h : Refined w) (hm : MonotoneOn w (Ioi 0)) :
    Little w := by
  intro c hc
  obtain ⟨d,hd,hf⟩ := h c 1 hc one_pos
  refine ⟨d,hd,?_⟩
  intro t ht hs
  obtain ⟨z,hz,_,he⟩ := hf t ht hs
  exact (hm ht (ht.trans_le hz) hz).trans he

lemma Refined.thin (h : Refined w) : Thin w := by
  intro c κ hc hk
  obtain ⟨d,hd,hf⟩ := h c κ hc hk
  obtain ⟨z,hz,hk',he⟩ := hf d hd le_rfl
  exact ⟨z,hd.trans_le hz,hk',he.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hz) hc.le)⟩

def Often (T : Profile) (g : ℝ → ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ R, A ≤ R ∧ -ε ≤ center T R g

def Weak (T : Profile) (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, -ε ≤ center T R g

theorem Thin.often (h : Thin w) (hk : 0 < K) (hc : ProfileContinuous T)
    (hb : Controlled w T) (hq : Local K T) (hg : Fixture g) :
    Often T g := by
  intro ε A he ha
  obtain ⟨r,hr,hr'⟩ := hb
  obtain ⟨M,hM,c,hc',κ,hκ,hf⟩ := prepare hc hg hk hq he
  obtain ⟨t,ht,hu,hw⟩ := h c (min r (min κ ((M/A)^2))) hc' (by positivity)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  have ht' : 0 < √t := by positivity
  refine ⟨M/√t,?_,hf t _ ht h₂ (by positivity) (div_mul_cancel₀ _ ht'.ne') ?_⟩
  · rw [le_div_iff₀ ht',mul_comm,← le_div_iff₀ ha]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,h₃⟩
  exact fun u v hv => (hr' t ht h₁ u v hv).trans hw

theorem Refined.weak (h : Refined w) (hk : 0 < K) (hc : ProfileContinuous T)
    (hb : Controlled w T) (hq : Local K T) (hg : Fixture g) :
    Weak T g := by
  intro ε he
  obtain ⟨r,hr,hr'⟩ := hb
  obtain ⟨M,hM,c,hc',κ,hκ,hf⟩ := prepare hc hg hk hq he
  obtain ⟨d,hd,hd'⟩ := h c r hc' hr
  have hp : 0 < √(min d κ) := by positivity
  filter_upwards [eventually_ge_atTop (M/√(min d κ))] with R hR
  have hR' := lt_of_lt_of_le (by positivity : 0 < M/√(min d κ)) hR
  let t := (M/R)^2
  have ht : 0 < t := by unfold t; positivity
  have hh : t ≤ min d κ := by
    refine le_trans (pow_le_pow_left₀ (by positivity : 0 ≤ M/R)
      (show M/R ≤ √(min d κ) from (div_le_iff₀ hR').mpr
        (by rw [mul_comm]; exact (div_le_iff₀ hp).mp hR)) 2) ?_
    rw [Real.sq_sqrt (by positivity)]
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh
  obtain ⟨z,hz,hz',hzs⟩ := hd' t ht h₁
  refine hf t R ht h₂ hR' ?_ ?_
  · rw [show t = (M/R)^2 from rfl,Real.sqrt_sq (by positivity),
      mul_div_cancel₀ _ hR'.ne']
  exact fun u v hv => (hr' z (ht.trans_le hz) hz' u v (hv.trans hz)).trans hzs

#print axioms Thin.often
#print axioms Refined.weak

end Gravity.QEI
