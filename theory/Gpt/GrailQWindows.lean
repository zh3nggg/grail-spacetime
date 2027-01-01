import Gpt.GrailQProbe
import Gpt.GrailQAll

/-! The series retains its obstruction after the positive margin
and transverse completion used for all inertial observers. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}
open Flat

def prepared (a : ℝ) (B : ℕ → ℝ) : Profile :=
  fun u v => train a B u v + margin a u

def tensor (a : ℝ) (B : ℕ → ℝ) : Tensor :=
  lift (prepared a B) (factor (prepared a B) (margin a)) 0

lemma component_tensor (a : ℝ) (B : ℕ → ℝ) :
    component (tensor a B) = prepared a B := rfl

lemma tensor_projection (a : ℝ) (B : ℕ → ℝ) (p : Space) :
    tensor a B p 0 0 = prepared a B (p 0) (p 1) := lift_uu _ _ _ _

lemma Growth.train_smooth (h : Growth B) (a : ℝ) : smooth2 (train a B) :=
  contDiff_const.mul h.smooth

lemma Growth.prepared_smooth (h : Growth B) (a : ℝ) : smooth2 (prepared a B) :=
  (h.train_smooth a).add ((margin_smooth a).comp contDiff_fst)

lemma Growth.tensor_smooth (h : Growth B) (ha : 0 < a) : Smooth (tensor a B) :=
  lift_smooth (h.prepared_smooth a)
    (factor_smooth (h.prepared_smooth a) (margin_smooth a) (margin_pos ha))
    (show smooth2 0 from contDiff_const)

lemma Growth.prepared_decay (h : Growth B) (ha : 0 < a) (u v : ℝ) :
    (1+|u|)*|prepared a B u v| ≤ 12*a := by
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 1+|u|)).trans ?_
  rw [train,abs_mul,abs_of_pos ha]
  linarith only [mul_le_mul_of_nonneg_left (h.decay u v) ha.le,margin_decay ha u]

lemma Growth.prepared_uniform (h : Growth B) (a : ℝ) :
    UniformContinuous (fun z : ℝ × ℝ => prepared a B z.1 z.2) :=
  ((@Real.uniformContinuous_const_mul a).comp h.uniform).add
    ((margin_uniform a).comp uniformContinuous_fst)

lemma project_uniform {T : Profile} {S : Tensor}
    (hu : UniformContinuous (fun z : ℝ × ℝ => T z.1 z.2))
    (hf : ∀ p : Space, S p 0 0 = T (p 0) (p 1)) :
    UniformContinuous (fun p => contract S p e) := by
  have hh (i : Axis) : UniformContinuous (fun p : Space => p i) :=
    uniformContinuous_pi.mp (show UniformContinuous (fun p : Space => p) from uniformContinuous_id) i
  have he : (fun p => contract S p e) = (fun p => T (p 0) (p 1)) :=
    funext fun p => (contract_e S p).trans (hf p)
  rw [he]
  exact hu.comp ((hh 0).prodMk (hh 1))

lemma Growth.tensor_uniform (h : Growth B) (a : ℝ) :
    UniformContinuous (fun p => contract (tensor a B) p e) :=
  project_uniform (S := tensor a B) (T := prepared a B)
    (h.prepared_uniform a) (tensor_projection a B)

theorem Growth.tensor_tests (h : Growth B) (ha : 0 < a) (hk : a ≤ constant) :
    NullTests (tensor a B) ∧ EnergyTests (tensor a B) :=
  (lift_dominates (T := train a B) (F := prepared a B) (margin_pos ha) (fun _ _ => rfl)).inertial
    (h.tensor_smooth ha) (h.train_smooth a).continuous (h.train_test ha hk)

lemma prepared_control (hw : Controlled w (train a B)) : Controlled w (prepared a B) := by
  obtain ⟨r,hr,hf⟩ := hw
  refine ⟨r,hr,?_⟩
  intro t ht hs u v hv
  simpa [prepared] using hf t ht hs u v hv

lemma Growth.prepared_negative (h : Growth B) (ha : 0 < a) (i : ℕ) :
    center (prepared a B) (4*B i) probe ≤ -(a/4000000) := by
  have hi := h.pos i
  have hg := probe_test.dilate_test (by positivity : 0 < 4*B i)
  have hc : ProfileContinuous (train a B) := (h.train_smooth a).continuous
  have ht := hg.weighted (hc.trace 0)
  have he := hg.weighted (margin_smooth a).continuous
  have hh : (∫ x, margin a x * (dilate (4*B i) probe x)^2) ≤ ∫ x, margin a x := by
    refine integral_mono he (margin_int a) ?_
    intro x
    change margin a x * (dilate (4*B i) probe x)^2 ≤ _
    rw [probe_sq hi]
    exact mul_le_of_le_one_right (margin_pos ha _).le (pulse_top _)
  rw [margin_mass] at hh
  have hn := h.negative ha i
  unfold center at hn ⊢
  unfold prepared
  simp only [add_mul]
  rw [integral_add ht he]
  linarith only [hn,hh,mul_lt_mul_of_pos_left Real.pi_lt_four ha,ha]

lemma Growth.prepared_fails (h : Growth B) (ha : 0 < a) : ¬ Weak (prepared a B) probe := by
  intro he
  obtain ⟨A,hA⟩ := eventually_atTop.mp (he (a/8000000) (by positivity))
  obtain ⟨i,hi⟩ := (h.tendsto.eventually (eventually_ge_atTop A)).exists
  have hh := hA (4*B i) (by linarith [h.pos i])
  linarith [h.prepared_negative ha i]

#print axioms Growth.tensor_tests
#print axioms Growth.prepared_negative
#print axioms Growth.prepared_fails

end Blocks
end Gravity.QEI

/-! Exact logical content of the weak sign with every sufficiently
long dilation. Our fixed test vanishes near zero, as is permitted
when all smooth tests supported strictly inside (−1,1) are quantified. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}
open Flat

def Admissible (g : ℝ → ℝ) : Prop := Test g ∧ tsupport g ⊆ Ioo (-1) 1

lemma Admissible.fixture (hg : Admissible g) : Fixture g := by
  refine ⟨hg.1,?_⟩
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  exact fun hs => hx.not_gt (abs_lt.mpr (hg.2 hs))

theorem scalar_scales (hk : 0 < K) (w : ℝ → ℝ) :
    Refined w ↔ ∀ T : Profile, ProfileContinuous T → Controlled w T → Local K T →
      ∀ g, Admissible g → Weak T g := by
  refine ⟨fun h _ hc hw hq _ hg => h.weak hk hc hw hq hg.fixture,?_⟩
  intro hp
  by_contra hn
  obtain ⟨c,hc,κ,hκ,B,h,hw⟩ := scales hn
  let a := min c K
  have ha : 0 < a := lt_min hc hk
  exact h.fails ha (hp _ (h.train_smooth a).continuous
    (h.train_control ha (min_le_left _ _) hκ hw)
    (h.train_test ha (min_le_right _ _)).local_test _ ⟨probe_test,probe_inside⟩)

theorem tensor_obstruction (hn : ¬ Refined w) :
    ∃ S : Tensor, Smooth S ∧ Symmetric S ∧ conserved S ∧ NullTests S ∧ EnergyTests S ∧
      (∀ p : Space, S p 0 0 = component S (p 0) (p 1)) ∧
      UniformContinuous (fun p => contract S p e) ∧ Controlled w (component S) ∧
      (∃ C > 0, ∀ u v, (1+|u|)*|component S u v| ≤ C) ∧
      Admissible probe ∧ ¬ Weak (component S) probe ∧
      ∃ ε > 0, ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
        ∀ i, center (component S) (R i) probe ≤ -ε := by
  obtain ⟨c,hc,κ,hκ,B,h,hw⟩ := scales hn
  let a := min c constant
  have ha : 0 < a := lt_min hc constant_pos
  obtain ⟨h₁,h₂⟩ := h.tensor_tests ha (min_le_right _ _)
  refine ⟨tensor a B,h.tensor_smooth ha,lift_symmetric _ _ _,
    lift_conserved (h.prepared_smooth a) _ _,h₁,h₂,?_⟩
  rw [component_tensor]
  refine ⟨tensor_projection a B,h.tensor_uniform a,
    prepared_control (h.train_control ha (min_le_left _ _) hκ hw),
    ⟨12*a,by positivity,h.prepared_decay ha⟩,⟨probe_test,probe_inside⟩,h.prepared_fails ha,
    a/4000000,by positivity,fun i => 4*B i,?_,h.prepared_negative ha⟩
  exact tendsto_atTop_mono (fun i => show B i ≤ 4*B i by linarith [h.pos i]) h.tendsto

theorem tensor_scales (w : ℝ → ℝ) :
    Refined w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S →
      NullTests S → EnergyTests S → UniformContinuous (fun p => contract S p e) →
      Controlled w (component S) → (∃ C > 0, ∀ u v, (1+|u|)*|component S u v| ≤ C) →
      ∀ g, Admissible g → Weak (component S) g := by
  refine ⟨fun h _ hs _ _ hn _ _ hw _ _ hg => fixed_weak h hs hw hn.fixed hg.fixture,?_⟩
  intro hp
  by_contra hn
  obtain ⟨S,hs,hb,hc,h₁,h₂,_,hu,hw,hd,hg,he,_⟩ := tensor_obstruction hn
  exact he (hp _ hs hb hc h₁ h₂ hu hw hd _ hg)

theorem monotone_scales (hm : MonotoneOn w (Ioi 0)) :
    Little w ↔ ∀ S : Tensor, Smooth S → Symmetric S → conserved S →
      NullTests S → EnergyTests S → UniformContinuous (fun p => contract S p e) →
      Controlled w (component S) → (∃ C > 0, ∀ u v, (1+|u|)*|component S u v| ≤ C) →
      ∀ g, Admissible g → Weak (component S) g :=
  (show Little w ↔ Refined w from ⟨Little.refined,fun h => h.little_of_mono hm⟩).trans
    (tensor_scales w)

#print axioms scalar_scales
#print axioms tensor_obstruction
#print axioms tensor_scales
#print axioms monotone_scales

end Blocks
end Gravity.QEI
