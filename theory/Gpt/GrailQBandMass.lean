import Gpt.GrailQBandDecay

/-! Spatial mass in the fixed-width shell. The Euclidean annulus has quadratic
volume growth even though the ambient Lean coordinate space uses the sup norm. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

open scoped Pointwise

def disk (r : ℝ) : Set Vel := {x | norm3 x < r}

lemma disk_open (r : ℝ) : IsOpen (disk r) := isOpen_lt norm3_cont continuous_const

lemma disk_finite (r : ℝ) : volume (disk r) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_)
    (isCompact_closedBall (0:Vel) r).measure_lt_top
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (norm3_sup _).trans (le_of_lt hx)

lemma disk_volume (hr : 0 < r) : volume.real (disk r) = r^3*volume.real (disk 1) := by
  have he : disk r = r • (disk 1) := by
    ext x
    constructor
    · intro hx
      change norm3 x < r at hx
      refine ⟨r⁻¹ • x,?_,smul_inv_smul₀ hr.ne' x⟩
      change norm3 (r⁻¹ • x) < 1
      rw [norm3_mul,abs_inv,abs_of_pos hr,inv_mul_lt_iff₀ hr,mul_one]
      exact hx
    rintro ⟨y,hy,rfl⟩
    change norm3 (r • y) < r
    rw [norm3_mul,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hy
  rw [he,Measure.real,Measure.addHaar_smul_of_nonneg volume hr.le,
    show Module.finrank ℝ Vel = 3 by simp [Vel],ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (by positivity : 0 ≤ r^3)]
  rfl

def belt (L t : ℝ) := disk (|t|+(L+1)) \ disk (|t|-(L+1))

lemma belt_volume (hL : 0 ≤ L) (ht : L+1 < |t|) :
    volume.real (belt L t) ≤ 8*(L+1)*|t|^2 * volume.real (disk 1) := by
  have he : disk (|t|-(L+1)) ⊆ disk (|t|+(L+1)) :=
    fun z hz => lt_trans (show norm3 z < |t|-(L+1) from hz)
      (by linarith : |t|-(L+1) < |t|+(L+1))
  rw [belt,measureReal_sdiff he (disk_open _).measurableSet (disk_finite _).ne,
    disk_volume (by linarith : 0 < |t|+(L+1)),disk_volume (sub_pos.mpr ht),←sub_mul]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have hh : (L+1)^2 ≤ |t|^2 := pow_le_pow_left₀ (by linarith) ht.le _
  linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ L+1)]

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma Rapid.rate (hr : Rapid S (d+2)) : Rate S d := by
  obtain ⟨K,hK,hk⟩ := hr
  refine ⟨16*K,by positivity,fun t x => ?_⟩
  unfold spatial
  rw [zero_add,Finset.mul_sum]
  have hs : (∑ _i : Fin 4, ∑ _j : Fin 4, K) = 16*K := by simp;ring
  rw [← hs]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show 3+d=d+2+1 by omega]
  exact hk t x i j

theorem Rapid.decay (hr : Rapid S (d+2)) (hw : Width S L) :
    Decay S (d+1) := by
  have hL := hw.positive
  obtain ⟨K,hK,hk⟩ := hr.rate
  have h₀ : 0 ≤ volume.real (disk 1) := measureReal_nonneg
  refine ⟨K*(8*(L+1)*volume.real (disk 1))+1,by positivity,L+2,fun t ht => ?_⟩
  let f := fun z : Vel => |t|^(3+d)*spatial S 0 t z
  have hz (z : Vel) (hz : z ∉ belt L t) : f z = 0 := by
    have hn : S (flat (t,z)) = 0 := by
      by_contra hn
      have hh : abs (norm3 z - |t|) ≤ L := hw.band (flat (t,z)) hn
      obtain ⟨ha,hb⟩ := abs_le.mp hh
      apply hz
      exact ⟨show norm3 z < |t|+(L+1) by linarith,
        fun (hn : norm3 z < |t|-(L+1)) => by linarith⟩
    unfold f spatial
    rw [zero_add]
    change |t|^(3+d) * (∑ i, ∑ j, |S (flat (t,z)) i j|) = 0
    simp [hn]
  have hb (z : Vel) (_ : z ∈ belt L t) : ‖f z‖ ≤ K := by
    have hh := hk t z
    rw [max_eq_left (by linarith : 1 ≤ |t|)] at hh
    rw [Real.norm_eq_abs,abs_of_nonneg]
    · exact hh
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have he : |t|^2*(|t|^(d+1)*totalMass S t) = ∫ z in belt L t, f z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,←mul_assoc,←pow_add,
      show 2+(d+1)=3+d by omega]
    unfold f totalMass
    rw [integral_const_mul]
  have hf : volume (belt L t) < ⊤ :=
    lt_of_le_of_lt (measure_mono sdiff_subset) (disk_finite _)
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0 < |t|) 2)
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const hf hb).trans
    ((mul_le_mul_of_nonneg_left (belt_volume hL (by linarith : L+1 < |t|)) hK.le).trans
      (le_of_eq (by ring)))

end Gravity.QEI.Band

/-! Continuity up to and across null velocities for the low moments.
The uniform pointwise majorant is used only for the explicit example. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma Rapid.majorant (hr : Rapid S m) (hn : n < m) :
    ∃ G : ℝ → ℝ, Integrable G ∧ ∀ (i j : Fin 4) (v b : Vel) t,
      ‖entry S n i j v b t‖ ≤ G t := by
  obtain ⟨K,hK,hk⟩ := hr
  refine ⟨_,integrable_inv_one_add_sq.const_mul (2*K),fun i j v b t => ?_⟩
  let T := max |t| 1
  have ht : 1 ≤ T := le_max_right ..
  have hu : |t| ≤ T := le_max_left ..
  have hp := zero_lt_one.trans_le ht
  have hq : 1+t^2 ≤ 2*T^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg t) hu 2
    rw [sq_abs] at hh
    nlinarith
  change ‖t^n*S (chart b v t) i j‖ ≤ 2*K * (1+t^2)⁻¹
  rw [Real.norm_eq_abs,abs_mul,abs_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ T^n*|S (chart b v t) i j| * (2*T^2) := by gcongr
    _ = 2*(T^(n+2)*|S (chart b v t) i j|) := by ring
    _ ≤ 2*(T^(m+1)*|S (chart b v t) i j|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht (by omega : n+2 ≤ m+1)) (abs_nonneg _)) (by norm_num)
    _ ≤ 2*K := mul_le_mul_of_nonneg_left (hk t (b+t • v) i j) (by norm_num)

lemma Rapid.continuity (hr : Rapid S m) (h : C1 S) (hn : n < m) (i j : Fin 4) (b : Vel) :
    Continuous (fun v => mom S n i j v b) ∧ ∀ v, Integrable (entry S n i j v b) := by
  obtain ⟨G,hG,hg⟩ := hr.majorant hn
  have hm (v) := (entry_time h n i j v b).continuous.aestronglyMeasurable (μ := volume)
  have he (v) : ∀ᵐ t : ℝ, ‖entry S n i j v b t‖ ≤ G t :=
    Eventually.of_forall (hg i j v b)
  refine ⟨continuous_of_dominated hm he hG ?_,fun v => hG.mono' (hm v) (he v)⟩
  exact Eventually.of_forall fun t => (entry_speed h n i j b).continuous.comp
    (continuous_id.prodMk continuous_const)

lemma from_interior {f : Vel → ℝ} (hf : Continuous f) (hz : ∀ v, a2 v < 1 → f v = 0)
    (hv : norm3 v ≤ 1) : f v = 0 := by
  have hh : Continuous (fun r : ℝ => f (r • v)) := hf.comp
    (continuous_id.smul continuous_const)
  have ht : Tendsto (fun r : ℝ => f (r • v)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r hr hs
    apply Eq.symm
    apply hz
    rw [← norm3_small,norm3_mul,abs_of_pos (show 0 < r from hs)]
    exact (mul_le_of_le_one_right (le_of_lt hs) hv).trans_lt hr
  simpa only [one_smul] using tendsto_nhds_unique
    (hh.continuousAt.continuousWithinAt (s := Iio 1)) ht

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma Rapid.edge (hr : Rapid S m) (h : C1 S) (hn : n < m) (hv : norm3 v ≤ 1) (b : Vel)
    (i j : Fin 4) (hz : ∀ u, a2 u < 1 → mom S n i j u b = 0) :
    Integrable (entry S n i j v b) ∧ mom S n i j v b = 0 := by
  obtain ⟨hc,hi⟩ := hr.continuity h hn i j b
  exact ⟨hi v,from_interior (f := fun u => mom S n i j u b) hc hz hv⟩

theorem mixed_edge (hn : n < m) (hv : norm3 v ≤ 1) (b : Vel) (i j : Fin 4) :
    Integrable (entry (mixed m) n i j v b) ∧ mom (mixed m) n i j v b = 0 :=
  (mixed_rapid m).edge (C1.smooth (mixed_smooth m)) hn hv b i j
    (fun _ hu => mixed_low m hu b i j (by omega))

lemma reading_sum (he : ∀ i j, Integrable (entry S n i j v b) ∧ mom S n i j v b = 0) :
    Integrable (fun t => t^n*line S v b t) ∧ M S n v b = 0 := by
  have hh (t : ℝ) : t^n * line S v b t =
      ∑ i, ∑ j, driver v i * entry S n i j v b t * driver v j := by
    change t^n * reading S (chart b v t) (driver v) = _
    simp only [entry,reading,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi (i j : Fin 4) (_ : j ∈ Finset.univ) :
      Integrable (fun t => driver v i * entry S n i j v b t * driver v j) :=
    ((he i j).1.const_mul _).mul_const _
  unfold M
  simp_rw [hh]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i)),?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (hi i)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_mul_const,integral_const_mul,show (∫ t, entry S n i j v b t) = 0 from
    (he i j).2,mul_zero,zero_mul]

lemma plain_entry (T : Tensor) (i j : Fin 4) (v b : Vel) :
    entry T 0 i j v b = fun t => T (chart b v t) i j := by
  funext t
  simp [entry]

theorem mixed_causal (hm : 0 < m) : CausalZero (mixed m) := by
  intro p U hn hu
  have he := mixed_edge hm (causal_speed hn hu) (Shell.origin p U)
  have ht := (reading_sum he).2
  simp only [mom,plain_entry] at he
  refine Erased.of_chart p hn (fun i j => (he i j).1) (fun i j => (he i j).2) ?_
  simpa only [M,amount,pow_zero,one_mul] using ht

lemma Width.lifetime (hw : Width S L) (p U : Pt) (hu : Cone.sq U < (U 0)^2) (i j : Fin 4) :
    HasCompactSupport (fun t => S (affine p U t) i j) := by
  obtain ⟨hn,hv⟩ := Shell.time_data hu
  apply Shell.raw_support p hn
  have he := (local_space (hw.stable hv) 0 i j (Shell.origin p U)).compact
  simpa only [plain_entry] using he

end Gravity.QEI.Band
