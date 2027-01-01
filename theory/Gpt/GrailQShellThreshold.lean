import Gpt.GrailQShellMass
import Gpt.GrailQShellLog

/-! Classical tensor threshold. The obstruction uses the open cone
of one vertex only. A single tensor realizes the converse on all
timelike lines and the entire family of cones of nearby vertices.
There is no quantum state assertion. -/

noncomputable section
namespace Gravity.QEI.Shell

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux
open Real (exp log)

variable {x a b c d z t s r h u w l m D L : ℝ}
variable {S : Tensor} {o : Pt} {l : ℝ → ℝ}

/-- The hypothesis in the weak problem is a genuine ordinary integral,
including integrability on almost every tested timelike direction. -/
def Honest (S : Tensor) (o : Pt) : Prop :=
  ∀ᵐ v : Vel, a2 v < 1 → Integrable (fun t => W S o (t,v)) ∧
    0 ≤ ∫ t : ℝ, W S o (t,v)

def Weak (l : ℝ → ℝ) : Prop :=
  ∃ (S : Tensor) (o : Pt), C1 S ∧ Conserved S ∧ Honest S o ∧
    NegativeCap S o ∧ Bound S o l

structure Realizes (S : Tensor) (l : ℝ → ℝ) : Prop where
  smooth : Smooth S
  symmetric : Symmetric S
  conserved : Conserved S
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Pt) (i j : Fin 4), |S p i j| ≤ C
  temporal : ∀ p i, S p 0 i = 0 ∧ S p i 0 = 0
  compact : SpatialCompact S
  early : ∀ p : Pt, p 0 ≤ -1 → ∀ i j, S p i j = 0
  future : ∀ᶠ t in atTop, totalMass S t = interiorMass S 0 t
  timelike : GlobalTime S
  null : LightSupport S
  integrable : ∀ p U : Pt, Light U → ∀ i j, Integrable (fun t => S (affine p U t) i j)
  negative : Negative S
  mass : AreaRate S l

lemma Honest.awec (h : Honest S o) : AWEC S o := by
  filter_upwards [h] with v hv h'
  exact (hv h').2

lemma Clock.realizes (K : Clock) (he : K.l =ᶠ[atTop] l) : Realizes K.matter l := by
  have ha : AreaRate K.matter l := by
    obtain ⟨c,C,hc,hC,h⟩ := K.area
    refine ⟨c,C,hc,hC,?_⟩
    filter_upwards [h,Real.tendsto_log_atTop.eventually he] with t ht ht'
    rwa [← ht']
  exact ⟨K.matter_smooth,K.matter_symm,K.matter_conserved,K.matter_bound,
    fun p i => ⟨rfl,(merge K.tail core).zero_col p i⟩,
    K.space_compact,K.past,(eventually_ge_atTop _).mono (fun _ ht => K.mass_inside ht),
    K.global_time,K.light_support,K.light_entries,K.negative,ha⟩

lemma Realizes.bound (h : Realizes S l) : Bound S 0 l := by
  obtain ⟨_,C,_,hc,he⟩ := h.mass
  refine ⟨C,hc,?_⟩
  filter_upwards [he,h.future,eventually_ge_atTop 1] with t ht hy h₁
  have hn : interiorMass S 0 (-t) = 0 := by
    have hh (v : Vel) (i j : Fin 4) : S (Fin.cases (-t) v) i j = 0 :=
      by
        let p : Pt := Fin.cases (-t) v
        exact h.early p ((head_slice (-t) v).trans_le (neg_le_neg h₁)) i j
    simp [interiorMass,spatial,hh]
  rw [hn,add_zero,← hy]
  exact ht.2

lemma Realizes.weak (h : Realizes S l) : Weak l := by
  refine ⟨S,0,C1.smooth h.smooth,h.conserved,?_,?_,h.bound⟩
  · filter_upwards with v hv
    exact (h.timelike 0 (driver v) (driver_future hv).2).2
  · let n : Vel := Pi.single 0 1
    have hh : n ∈ sky := by simp [sky,n,a2,Pi.single_apply]
    refine ⟨univ,isOpen_univ,⟨⟨n,hh⟩,mem_univ _⟩,?_⟩
    intro w _
    obtain ⟨hi,hl⟩ := h.negative 0 patch_zero (driver w.val) (driver_light w.property)
    exact ⟨_,hl.trans_lt (by norm_num),intervalIntegral_tendsto_integral hi
      tendsto_neg_atTop_atBot tendsto_id⟩

lemma Weak.exhaust (h : Weak l) : Exhaust l := by
  obtain ⟨_,_,hc,hd,ha,hn,hb⟩ := h
  exact necessary hc hd ha.awec hn hb

theorem realization (h : Late l) : ∃ S : Tensor, Realizes S l := by
  obtain ⟨K,he⟩ := h.clock
  exact ⟨K.matter,K.realizes he⟩

theorem threshold (h : Regular l) :
    (Weak l ↔ Exhaust l) ∧ ((∃ S : Tensor, Realizes S l) ↔ Exhaust l) := by
  have h₁ : Exhaust l → ∃ S : Tensor, Realizes S l := fun he => realization (h.late he)
  have h₂ : (∃ S : Tensor, Realizes S l) → Weak l := fun ⟨_,hs⟩ => hs.weak
  exact ⟨⟨Weak.exhaust,h₂ ∘ h₁⟩,⟨Weak.exhaust ∘ h₂,h₁⟩⟩

theorem log_hierarchy (n : ℕ) : ∃ S : Tensor, Realizes S (iterated n) :=
  realization (iterated_late n)

#print axioms realization
#print axioms threshold
#print axioms log_hierarchy

end Gravity.QEI.Shell
