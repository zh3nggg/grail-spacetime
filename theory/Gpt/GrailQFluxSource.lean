import Gpt.GrailQFluxChart
import Mathlib.MeasureTheory.Integral.Prod

/-! The finite-cone hypothesis is precisely integrability of an
ordinary weighted spatial L¹ mass in the physical, untranslated chart.
The factor |t|⁻³ is the Jacobian of the velocity dilation. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

def spatial (S : Tensor) (o : Pt) (t : ℝ) (x : Vel) :=
  ∑ i, ∑ j, |S (o + Fin.cases t x) i j|

def interiorMass (S : Tensor) (o : Pt) (t : ℝ) :=
  ∫ x in {x | a2 x < t^2}, spatial S o t x

def massChart (S : Tensor) (o : Pt) (t : ℝ) :=
  ∫ v : Vel, mask S o (t,v)

def distant : Set ℝ := {t | 1 < |t|}

def Physical (S : Tensor) (o : Pt) : Prop :=
  IntegrableOn (fun t => interiorMass S o t / |t|^3) distant

lemma inside_open : IsOpen inside :=
  isOpen_lt (a2_cont.comp continuous_snd) continuous_const

lemma C1.mask_meas (h : C1 S) (o : Pt) : StronglyMeasurable (mask S o) :=
  (h.total_cont o).stronglyMeasurable.indicator inside_open.measurableSet

lemma C1.mass_meas (h : C1 S) (o : Pt) : StronglyMeasurable (massChart S o) :=
  (h.mask_meas o).integral_prod_right'

lemma C1.mask_int (h : C1 S) (o : Pt) (t : ℝ) :
    Integrable (fun v : Vel => mask S o (t,v)) := by
  let f := fun v : Vel => gross S o (t,v)
  have hc : Continuous f := (h.total_cont o).comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn f {v | a2 v ≤ 1} := hc.continuousOn.integrableOn_compact unit_ball
  have hh : IntegrableOn f {v | a2 v < 1} :=
    hi.mono_set (fun _ hv => (show _ < (1:ℝ) from hv).le)
  exact hh.integrable_indicator (isOpen_lt a2_cont continuous_const).measurableSet

lemma finite_iff (h : C1 S) (o : Pt) : FiniteCone S o ↔ Integrable (massChart S o) := by
  have he := integrable_prod_iff (μ := volume) (ν := volume)
    (f := mask S o) (h.mask_meas o).aestronglyMeasurable
  have hh : ∀ᵐ t : ℝ, Integrable (fun v : Vel => mask S o (t,v)) :=
    Eventually.of_forall (h.mask_int o)
  have hn (p : Chart) : ‖mask S o p‖ = mask S o p := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mask_pos _ _ _)]
  simpa only [hh,true_and,hn,massChart] using! he

lemma spatial_shift (S : Tensor) (o : Pt) (t : ℝ) (v : Vel) :
    spatial S o t (t • v) = gross S o (t,v) := by
  have he : o + Fin.cases t (t • v) = ray o (t,v) := by
    funext j
    cases j using Fin.cases <;> simp [ray,affine]
  simp only [spatial,gross,F,he]

lemma mass_identity (S : Tensor) (o : Pt) (ht : t ≠ 0) :
    massChart S o t = interiorMass S o t / |t|^3 := by
  let A := {x : Vel | a2 x < t^2}
  let f := A.indicator (spatial S o t)
  have hh (v : Vel) : a2 (t • v) = t^2 * a2 v := by
    simp [a2,mul_pow,Finset.mul_sum]
  have he (v : Vel) : mask S o (t,v) = f (t • v) := by
    have hu : t • v ∈ A ↔ (t,v) ∈ inside := by
      change a2 (t • v) < t^2 ↔ a2 v < 1
      rw [hh]
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero ht) (b := a2 v) (c := 1))
    by_cases hv : (t,v) ∈ inside
    · rw [mask,Set.indicator_of_mem hv]
      unfold f
      rw [Set.indicator_of_mem (hu.mpr hv),spatial_shift]
    rw [mask,Set.indicator_of_notMem hv]
    exact (Set.indicator_of_notMem (mt hu.mp hv) _).symm
  have hm : MeasurableSet A := (isOpen_lt a2_cont continuous_const).measurableSet
  unfold massChart
  simp_rw [he]
  rw [Measure.integral_comp_smul volume f t]
  have hr : Module.finrank ℝ Vel = 3 := by simp [Vel]
  rw [hr,abs_inv,abs_pow,smul_eq_mul,← div_eq_inv_mul]
  unfold f
  rw [integral_indicator hm]
  rfl

#print axioms mass_identity
#print axioms finite_iff

end Gravity.QEI.Flux

/-! Local regularity handles the vertex. Only the two infinite tails
of the weighted spatial mass enter the hypothesis. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

lemma distant_open : IsOpen distant := isOpen_lt continuous_const continuous_abs

lemma C1.local_mass (h : C1 S) (o : Pt) :
    IntegrableOn (massChart S o) (Icc (-1) 1) := by
  let Z := Icc (-1:ℝ) 1
  let B := {v | a2 v < 1}
  have hm : MeasurableSet B := (isOpen_lt a2_cont continuous_const).measurableSet
  have hh : IntegrableOn (gross S o) (Z ×ˢ B) :=
    ((h.total_cont o).continuousOn.integrableOn_compact
      ((show IsCompact Z from isCompact_Icc).prod unit_ball)).mono_set
        (fun _ hx => ⟨hx.1,(show _ < (1:ℝ) from hx.2).le⟩)
  have he : Integrable ((Z ×ˢ B).indicator (gross S o))
      ((volume : Measure ℝ).prod (volume : Measure Vel)) :=
    hh.integrable_indicator (measurableSet_Icc.prod hm)
  have hf : Z.indicator (massChart S o) =
      fun t => ∫ v : Vel, (Z ×ˢ B).indicator (gross S o) (t,v) := by
    funext t
    by_cases ht : t ∈ Z
    · rw [Set.indicator_of_mem ht,massChart]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : v ∈ B
      · rw [Set.indicator_of_mem (show (t,v) ∈ Z ×ˢ B from ⟨ht,hv⟩),
          mask,Set.indicator_of_mem (show (t,v) ∈ inside from hv)]
      rw [Set.indicator_of_notMem (show (t,v) ∉ Z ×ˢ B from fun hx => hv hx.2),
        mask,Set.indicator_of_notMem (show (t,v) ∉ inside from hv)]
    have hn (v : Vel) : (t,v) ∉ Z ×ˢ B := fun hx => ht hx.1
    simp [ht,hn]
  apply (integrable_indicator_iff (show MeasurableSet Z from measurableSet_Icc)).mp
  rw [hf]
  exact he.integral_prod_left

theorem finite_physical (h : C1 S) (o : Pt) : FiniteCone S o ↔ Physical S o := by
  have he : EqOn (massChart S o) (fun t => interiorMass S o t / |t|^3) distant := by
    intro t ht
    exact mass_identity S o (abs_pos.mp (zero_lt_one.trans ht))
  rw [finite_iff h,Physical,← integrableOn_congr_fun he distant_open.measurableSet]
  constructor
  · intro hm
    exact hm.integrableOn
  intro hm
  have hu : Icc (-1:ℝ) 1 ∪ distant = univ := by
    ext t
    simpa [distant,← abs_le] using le_or_gt |t| 1
  have hh := (h.local_mass o).union hm
  rwa [hu,integrableOn_univ] at hh

#print axioms finite_physical

end Gravity.QEI.Flux

/-! A spatial-mass power bound below the area order is sufficient.
Using the interior mass allows matter outside the cone to be arbitrary. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {β C : ℝ}

def Growth (S : Tensor) (o : Pt) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t, 1 < |t| → interiorMass S o t ≤ C * |t|^β

lemma power_tail (hb : β < -1) :
    IntegrableOn (fun t : ℝ => |t|^β) distant := by
  let f := (Ioi (1:ℝ)).indicator (fun t => t^β)
  have he : Integrable f :=
    (integrableOn_Ioi_rpow_of_lt hb one_pos).integrable_indicator measurableSet_Ioi
  have hh : distant.indicator (fun t => |t|^β) = (fun t => f t + f (-t)) := by
    funext t
    rcases le_or_gt 0 t with ht|ht
    · have ha : -t ∉ Ioi (1:ℝ) := by simp only [mem_Ioi]; linarith
      have hd : t ∈ distant ↔ t ∈ Ioi (1:ℝ) := by simp [distant,abs_of_nonneg ht]
      simp only [f,Set.indicator,hd,ha,abs_of_nonneg ht]
      simp
    have ha : t ∉ Ioi (1:ℝ) := by simp only [mem_Ioi]; linarith
    have hd : t ∈ distant ↔ -t ∈ Ioi (1:ℝ) := by simp [distant,abs_of_neg ht]
    simp only [f,Set.indicator,hd,ha,abs_of_neg ht]
    simp
  rw [← integrable_indicator_iff distant_open.measurableSet,hh]
  exact he.add he.comp_neg

lemma massChart_pos (S : Tensor) (o : Pt) (t : ℝ) : 0 ≤ massChart S o t :=
  integral_nonneg (fun _ => mask_pos S o _)

theorem subquadratic (h : C1 S) (hg : Growth S o β) (hb : β < 2) : FiniteCone S o := by
  obtain ⟨C,hC,hb'⟩ := hg
  have he := (power_tail (show β-3 < -1 by linarith)).const_mul C
  have hf : IntegrableOn (massChart S o) distant := by
    refine Integrable.mono' he (h.mass_meas o).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem distant_open.measurableSet] with t ht
    have hx : 0 < |t| := zero_lt_one.trans ht
    rw [Real.norm_eq_abs,abs_of_nonneg (massChart_pos _ _ _),mass_identity S o (abs_pos.mp hx)]
    change interiorMass S o t / |t|^3 ≤ C * |t|^(β-3)
    rw [Real.rpow_sub hx,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (div_le_div_of_nonneg_right (hb' t ht) (by positivity)).trans_eq (mul_div_assoc _ _ _)
  apply (finite_physical h o).mpr
  exact (integrableOn_congr_fun (fun t ht =>
    mass_identity S o (abs_pos.mp (zero_lt_one.trans ht))) distant_open.measurableSet).mp hf

#print axioms subquadratic

end Gravity.QEI.Flux
