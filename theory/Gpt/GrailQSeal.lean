import Gpt.GrailQEnvelope

/-! A harmless modification far from the central null line. It makes
the v derivatives compactly supported, while leaving the entire trace
on |v| ≤ 1/2 unchanged. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

def capped (F : Profile) (B : ℝ → ℝ) : Profile :=
  fun u v => pulse v * F u v + (1-pulse v) * B u

lemma seal_smooth (hf : smooth2 F) (hb : ContDiff ℝ ∞ B) : smooth2 (capped F B) :=
  ((pulse_smooth.comp contDiff_snd).mul hf).add
    ((contDiff_const.sub (pulse_smooth.comp contDiff_snd)).mul (hb.comp contDiff_fst))

lemma seal_core (F : Profile) (B : ℝ → ℝ) (u : ℝ) (hv : |v| ≤ 1/2) :
    capped F B u v = F u v := by
  simp [capped,pulse_core hv]

lemma seal_stall (F : Profile) (B : ℝ → ℝ) : Stall (capped F B) := by
  intro u v hv
  simp [capped,pulse_off hv.le,pulse_off (by norm_num : (1:ℝ) ≤ |2|)]

lemma seal_dominates (h : ∀ u v, 1/2 < |v| → F u v ≤ B u) (u v : ℝ) :
    F u v ≤ capped F B u v := by
  rcases le_or_gt |v| (1/2) with hv|hv
  · exact (seal_core F B u hv).ge
  unfold capped
  linarith only [mul_nonneg (sub_nonneg.mpr (pulse_top v)) (sub_nonneg.mpr (h u v hv))]

lemma seal_control (h : Controlled w F) (B : ℝ → ℝ) : Controlled w (capped F B) := by
  obtain ⟨r,hr,hf⟩ := h
  refine ⟨min r (1/2),by positivity,?_⟩
  intro t ht hs u v hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  rw [seal_core F B u (hv.trans h₂),seal_core F B u (by norm_num : |(0:ℝ)| ≤ 1/2)]
  exact hf t ht h₁ u v hv

lemma seal_bound (hf : (1+|u|)*|F u v| ≤ C) (hb : (1+|u|)*|B u| ≤ C) :
    (1+|u|)*|capped F B u v| ≤ C := by
  have hp := sub_nonneg.mpr (pulse_top v)
  unfold capped
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 1+|u|)).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (pulse_pos _),abs_of_nonneg hp]
  linarith only [mul_le_mul_of_nonneg_left hf (pulse_pos v),mul_le_mul_of_nonneg_left hb hp]

lemma seal_integrable (hr : Regular F) (hb : Integrable B) (v : ℝ) :
    Integrable (fun u => capped F B u v) :=
  ((hr.finite v).const_mul _).add (hb.const_mul _)

lemma seal_integral_bound (hr : Regular F) (hb : Integrable B) (v : ℝ) :
    (∫ u, |capped F B u v|) ≤ (∫ u, |F u v|)+(∫ u, |B u|) := by
  refine (integral_mono (seal_integrable hr hb v).abs
    ((hr.finite v).abs.add hb.abs) ?_).trans_eq ?_
  · intro u
    change |capped F B u v| ≤ |F u v| + |B u|
    unfold capped
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (pulse_pos v)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pulse_top _)
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (pulse_top v))]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (pulse_pos _))
  exact integral_add (hr.finite v).abs hb.abs

theorem seal_regular (hr : Regular F) (hb : ContDiff ℝ ∞ B) (hi : Integrable B)
    (hu : UniformContinuous (fun z : ℝ × ℝ => capped F B z.1 z.2))
    (h : ∀ u, (1+|u|)*|B u| ≤ C) :
    Regular (capped F B) := by
  obtain ⟨A,hA,h₁,h₂⟩ := hr.bounded
  have he : 0 ≤ ∫ u, |B u| := integral_nonneg (fun _ => abs_nonneg _)
  let K := max C (A + ∫ u, |B u|)
  have hh : A ≤ K := (le_add_of_nonneg_right he).trans (le_max_right _ _)
  refine ⟨seal_smooth hr.smooth hb,hu,seal_integrable hr hi,K,hA.trans_le hh,
    fun u v => seal_bound ((h₁ u v).trans hh) ((h u).trans (le_max_left _ _)),?_⟩
  intro v
  exact (seal_integral_bound hr hi v).trans
    ((add_le_add_left (h₂ v) _).trans (le_max_right _ _))

#print axioms seal_stall
#print axioms seal_regular

end Tube
end Gravity.QEI
