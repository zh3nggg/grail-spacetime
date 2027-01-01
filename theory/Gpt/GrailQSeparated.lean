import Gpt.GrailQWindows
import Gpt.GrailQModulus

/-! The separating example controls all pairs of transverse points,
not only their differences from the central line. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}
open Flat

def Joint (w : ℝ → ℝ) (T : Profile) : Prop :=
  ∀ x u v, |T x u-T x v| ≤ w (u-v)

lemma Joint.control {T : Profile} (h : Joint modulus T) : Controlled modulus T := by
  refine ⟨1,one_pos,?_⟩
  intro t ht _ u v hv
  have he := h u v 0
  rw [sub_zero] at he
  refine he.trans (modulus_le (fun i => ?_))
  refine le_trans ?_ (modulus_spec i t)
  unfold tooth
  rw [abs_of_pos ht]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hv (grid_growth.pos i).le)

lemma block_transverse (hR : 0 < R)
    (hl : ∀ x y, |pulse y-pulse x| ≤ L*|y-x|)
    (ha : 0 < a) (ha' : a ≤ 1) (hap : a*L ≤ 1) (x u v : ℝ) :
    a * |block R x u-block R x v| ≤ tooth R (u-v) := by
  refine le_min ?_ ?_
  · have hh : |block R x u-block R x v| ≤ 1/R := by
      have hp : (0:ℝ) ≤ peak R x := pulse_pos _
      have hx : peak R x ≤ 1 := pulse_top _
      have h₁ : 0 ≤ cross R v := pulse_pos _
      have h₂ : cross R v ≤ 1 := pulse_top _
      have h₃ : 0 ≤ cross R u := pulse_pos _
      have h₄ : cross R u ≤ 1 := pulse_top _
      rw [block,block,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1/R)]
      exact mul_le_of_le_one_right (by positivity) (abs_le.mpr
        ⟨by nlinarith,by nlinarith⟩)
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hh
  have hh : |cross R v-cross R u| ≤ L*(|u-v| * R^2/2) := by
    refine le_trans (hl _ _) ?_
    rw [show v*R^2/2-u*R^2/2 = (v-u)*R^2/2 by ring,abs_div,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),abs_pow,sq_abs,abs_sub_comm v u]
  have he : block R x u-block R x v =
      (1/1000000/R)*(peak R x * (cross R v-cross R u)) := by unfold block; ring
  rw [he,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1/1000000/R),
    abs_of_nonneg (show 0 ≤ peak R x from pulse_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
      (show peak R x ≤ 1 from pulse_top _)).trans hh) (by positivity)) ha.le) ?_
  have hv : a*L ≤ 2000000 := by linarith
  calc
    _ = (a*L/2000000) * (R*|u-v|) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_iff₀ (by norm_num : (0:ℝ) < 2000000)).mpr (by linarith))

lemma joint_margin
    (hl : ∀ x y, |pulse y-pulse x| ≤ L*|y-x|)
    (ha : 0 < a) (ha' : a ≤ 1) (hap : a*L ≤ 1) :
    Joint modulus (prepared a grid) := by
  intro x u v
  rw [prepared,prepared,add_sub_add_right_eq_sub,train,train,← mul_sub,abs_mul,abs_of_pos ha]
  by_cases hx : ∃ i, x ∈ Icc (grid i) (10*grid i)
  · obtain ⟨i,hi⟩ := hx
    rw [grid_growth.present hi,grid_growth.present hi]
    exact (block_transverse (grid_growth.pos i) hl ha ha' hap x u v).trans (modulus_spec _ _)
  simpa [grid_growth.absent hx] using modulus_nonneg (u-v)

theorem separated :
    Thin modulus ∧ ¬ Refined modulus ∧ UniformContinuous modulus ∧
    MonotoneOn modulus (Ioi 0) ∧ (∀ t, 0 ≤ modulus t ∧ modulus t ≤ √|t|) ∧
    (∀ x y, modulus (x+y) ≤ modulus x + modulus y) ∧
    (∃ S : Tensor, Smooth S ∧ Symmetric S ∧ conserved S ∧ NullTests S ∧ EnergyTests S ∧
      (∀ p : Space, S p 0 0 = component S (p 0) (p 1)) ∧
      UniformContinuous (fun p => contract S p e) ∧ Joint modulus (component S) ∧
      (∃ C > 0, ∀ u v, (1+|u|)*|component S u v| ≤ C) ∧
      Recurrent (component S) ∧
      (∀ g, Fixture g → Often (component S) g) ∧
      Admissible probe ∧ ¬ Weak (component S) probe) := by
  obtain ⟨L,hL,hl⟩ := pulse_lip
  let a := min constant (1/(L+1))
  have ha : 0 < a := lt_min constant_pos (by positivity)
  have he : a*(L+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh := joint_margin hl ha (by nlinarith : a ≤ 1) (by linarith)
  have h := grid_growth
  obtain ⟨h₁,h₂⟩ := h.tensor_tests ha (min_le_left _ _)
  have hc : ProfileContinuous (prepared a grid) := (h.prepared_smooth a).continuous
  have ht := h₁.fixed.timelike.local_test
  rw [component_tensor] at ht
  refine ⟨modulus_thin,modulus_not_refined,modulus_continuous,modulus_mono,
    fun t => ⟨modulus_nonneg t,modulus_upper t⟩,modulus_subadditive,tensor a grid,
    h.tensor_smooth ha,lift_symmetric _ _ _,lift_conserved (h.prepared_smooth a) _ _,
    h₁,h₂,?_⟩
  rw [component_tensor]
  exact ⟨tensor_projection a grid,h.tensor_uniform a,hh,
    ⟨12*a,by positivity,h.prepared_decay ha⟩,
    modulus_thin.recurrent constant_pos hc hh.control ht,
    fun _ => modulus_thin.often constant_pos hc hh.control ht,⟨probe_test,probe_inside⟩,
    h.prepared_fails ha⟩

#print axioms joint_margin
#print axioms separated

end Blocks
end Gravity.QEI
