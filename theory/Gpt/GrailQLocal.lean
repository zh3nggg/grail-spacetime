import Gpt.GrailQDilation

/-!
Only small segments through (0,0) are needed in the positive direction.
In flat null coordinates the proper half-length squared equals 2 δ R².
The admissible constants do not depend on the centerline dilation.
-/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
variable {T : Profile} {w : ℝ → ℝ} {s : ℝ}

def Centered (K s : ℝ) (T : Profile) : Prop :=
  ∀ δ R : ℝ, 0 < δ → 0 < R → δ*R ≤ s → δ*R^2 ≤ s →
    ∀ g, Test g → (∀ x, R ≤ |x| → g x = 0) →
      -(K/δ)*penalty g ≤ sample T 0 δ g

def Local (K : ℝ) (T : Profile) : Prop := ∃ s > 0, Centered K s T

lemma Timelike.local_test (h : Timelike K T) : Local K T :=
  ⟨1,one_pos,fun δ _ hd _ _ _ g hg _ => h 0 δ hd g hg⟩

def radialBound (T : Profile) (t W : ℝ) : Prop :=
  ∀ u v : ℝ, |v| ≤ t → |T u v - T u 0| ≤ W

def Controlled (w : ℝ → ℝ) (T : Profile) : Prop :=
  ∃ r > 0, ∀ t, 0 < t → t ≤ r → radialBound T t (w t)

/-- For nonnegative w, liminf at 0+ of w(t) / √t equals zero. -/
def Thin (w : ℝ → ℝ) : Prop :=
  ∀ c κ : ℝ, 0 < c → 0 < κ → ∃ t, 0 < t ∧ t ≤ κ ∧ w t ≤ c*√t

/-- With nonnegative w this is little-o of √t at 0+. -/
def Little (w : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ κ > 0, ∀ t, 0 < t → t ≤ κ → w t ≤ c*√t

lemma Little.thin (h : Little w) : Thin w := by
  intro c κ hc hk
  obtain ⟨r,hr,hf⟩ := h c hc
  exact ⟨min r κ,lt_min hr hk,min_le_right _ _,hf _ (lt_min hr hk) (min_le_left _ _)⟩

def center (T : Profile) (R : ℝ) (g : ℝ → ℝ) :=
  ∫ u, T u 0 * (dilate R g u)^2

def ProfileContinuous (T : Profile) := Continuous (fun p : ℝ × ℝ => T p.1 p.2)

lemma ProfileContinuous.line (h : ProfileContinuous T) (b δ : ℝ) :
    Continuous (fun u => T u (b+δ*u)) :=
  h.comp (continuous_id.prodMk (continuous_const.add (continuous_const.mul continuous_id)))

lemma ProfileContinuous.trace (h : ProfileContinuous T) (v : ℝ) :
    Continuous (fun u => T u v) :=
  h.comp (continuous_id.prodMk continuous_const)

lemma compare (hc : ProfileContinuous T) (hg : Fixture g) (hR : 0 < R)
    (hd : 0 < δ) (ht : δ*R ≤ t) (hb : radialBound T t b) :
    sample T 0 δ (dilate R g) ≤ center T R g + b * (R * mass g) := by
  have hs := hg.toTest.dilate_test hR
  rw [← dilate_mass hR]
  unfold sample center mass
  rw [← integral_const_mul,← integral_add (hs.weighted (hc.trace 0)) (hs.square.const_mul _)]
  apply integral_mono (hs.weighted (hc.line _ _))
    ((hs.weighted (hc.trace _)).add (hs.square.const_mul _))
  intro x
  simp only [Pi.add_apply,zero_add]
  by_cases hx : R ≤ |x|
  · simp [hg.support hR hx]
  have hv : |δ*x| ≤ t := by
    rw [abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge hx) hd.le).trans ht
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [(abs_le.mp (hb x (δ*x) hv)).2]

theorem local_estimate (hc : ProfileContinuous T) (hg : Fixture g)
    (h : Centered K s T) (hR : 0 < R) (hd : 0 < δ) (ht : δ*R = t) (hts : t ≤ s)
    (hp : δ*R^2 ≤ s) (hb : radialBound T t b) :
    -(K*penalty g)/(δ*R^3) - b*(R*mass g) ≤ center T R g := by
  have he := (h δ R hd hR (ht.le.trans hts) hp _ (hg.toTest.dilate_test hR)
    (fun _ hx => hg.support hR hx)).trans (compare hc hg hR hd ht.le hb)
  rw [hg.toTest.dilate_penalty hR] at he
  rw [sub_le_iff_le_add,show -(K*penalty g)/(δ*R^3) = -(K/δ)*(penalty g/R^3)
    by ring]
  exact he

#print axioms local_estimate

end Gravity.QEI
