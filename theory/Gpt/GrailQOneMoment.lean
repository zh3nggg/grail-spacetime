import Gpt.GrailQOneDifferences

/-! Polynomial growth along a stable direction gives a uniform
large-radius estimate on each mixed difference. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

variable {χ ψ : ℝ → Vel → ℝ} {e : ℝ}

def weighted (S : Tensor) (n : ℕ) (v a : Vel) (χ : ℝ → Vel → ℝ) (r : ℝ) :=
  ∫ z, χ r⁻¹ z * rayMoment S n v (stretch a r z)

lemma in_unit (hr : 1 ≤ r) : r⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨inv_nonneg.mpr (zero_le_one.trans hr),inv_le_one_of_one_le₀ hr⟩

lemma kernel_int (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (a : Vel)
    (hk : Kernel χ) (hr : 1 ≤ r) :
    Integrable (fun z => χ r⁻¹ z * rayMoment S n v (stretch a r z)) :=
  ((hk.slice _).continuous.mul ((rayMoment_smooth h hv n).continuous.comp
    (stretch_smooth _ _).continuous)).integrable_of_hasCompactSupport
      (hk.compact (in_unit hr)).mul_right

lemma transfer_one (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (a w : Vel) (hk : Kernel χ)
    (hr : 1 ≤ r) :
    r * weighted (delta S w) n v a χ r = weighted S n v a (transfer χ w) r := by
  let f := fun z => χ r⁻¹ z * rayMoment S n v (stretch (a+w) r z)
  have he (z : Vel) : stretch a r z + w = stretch (a+w) r z := by
    unfold stretch; abel
  have hr' := zero_lt_one.trans_le hr
  have ht (z : Vel) : f (r⁻¹ • (-w) + z) =
      χ r⁻¹ (z + r⁻¹ • (-w)) * rayMoment S n v (stretch a r z) := by
    unfold f
    rw [add_comm _ z,stretch,smul_add,smul_inv_smul₀ hr'.ne',stretch,
      show a + w + (r • z + -w) = a + r • z by abel]
  have hi : Integrable f := kernel_int h hv n _ hk hr
  have hj : Integrable (fun z => χ r⁻¹ (z + r⁻¹ • (-w)) *
      rayMoment S n v (stretch a r z)) := by
    simp_rw [← ht]
    exact hi.comp_add_left _
  have hx : (∫ z, f z) = ∫ z, χ r⁻¹ (z + r⁻¹ • (-w)) *
      rayMoment S n v (stretch a r z) := by
    simp_rw [← ht]
    exact (integral_add_left_eq_self f _).symm
  unfold weighted
  simp_rw [delta_ray h hv,he,mul_sub]
  rw [integral_sub hi (kernel_int h hv _ _ hk hr),hx,← integral_sub hj (kernel_int h hv _ _ hk hr),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← sub_mul,hk.step,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hr'.ne',one_mul]

lemma transfer_many (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (a : Vel)
    (ht : Move S m T) (hk : Kernel χ) :
    ∃ ψ, Kernel ψ ∧ ∀ r : ℝ, 1 ≤ r →
      r^m * weighted T n v a χ r = weighted S n v a ψ r := by
  induction ht generalizing χ with
  | start => exact ⟨χ,hk,fun r _ => by simp⟩
  | @step j U hu w ih =>
    obtain ⟨ψ,hψ,he⟩ := ih (hk.pass w)
    refine ⟨ψ,hψ,fun r hr => ?_⟩
    rw [pow_succ,mul_assoc,transfer_one (hu.reg h) (hu.stable hv) n a w hk hr,he r hr]

def Flight (S : Tensor) (v : Vel) (m : ℕ) :=
  ∃ M : ℝ, 0 < M ∧ ∀ a : Vel, (∫ t, |line S v a t|) ≤ M * (1+norm3 a)^m

lemma reading_time (hv : v ∈ Stable S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Vel) (t : ℝ), line S v b t ≠ 0 → |t| ≤ C * (1+norm3 b) := by
  obtain ⟨C,hC,hh⟩ := stable_tail hv
  refine ⟨C,hC,fun b t ht => le_of_not_gt fun he => ht ?_⟩
  change reading S (chart b v t) (driver v) = 0
  simp [reading,hh.self_of_nhds b t he.le]

lemma Flight.ray_bound (hg : Flight S v m) (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : Vel, |rayMoment S n v b| ≤ A * (1+norm3 b)^(n+m) := by
  obtain ⟨M,hM,hu⟩ := hg
  obtain ⟨C,hC,hc⟩ := reading_time hv
  refine ⟨C^n*M,by positivity,?_⟩
  intro b
  let L := C*(1+norm3 b)
  have hb := norm3_nonneg b
  have hp : 0 ≤ L := by unfold L; positivity
  have hi := ((read_continuous h v b).integrable_of_hasCompactSupport
    (μ := volume) (read_compact hv b)).abs
  have he : ‖∫ t, t^n * line S v b t‖ ≤ ∫ t, L^n * |line S v b t| := by
    refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
    filter_upwards with t
    by_cases hz : line S v b t = 0
    · simp [hz]
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc _ _ hz) _)
      (abs_nonneg _)
  rw [read_power h hv,Real.norm_eq_abs,integral_const_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (hu b) (pow_nonneg hp n)).trans ?_)
  unfold L
  rw [mul_pow,pow_add]
  exact le_of_eq (by ring)

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

variable {χ ψ : ℝ → Vel → ℝ} {e : ℝ}

lemma Flight.scaled (hg : Flight S v m) (h : C1 S) (hv : v ∈ Stable S) (n : ℕ)
    (a : Vel) (hk : Kernel χ) :
    ∃ B : ℝ, ∀ r : ℝ, 1 ≤ r → |weighted S n v a χ r| ≤ B * r^(n+m) := by
  obtain ⟨A,hA,hb⟩ := hg.ray_bound h hv n
  obtain ⟨K,hK,hs⟩ := hk.bound
  let Z := closedBall (0:Vel) K
  have hc : IsCompact Z := isCompact_closedBall _ _
  obtain ⟨J,hJ⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hc).exists_bound_of_continuousOn
    hk.smooth.continuous.continuousOn
  let B := |J| * (A * (1+norm3 a + K)^(n+m))
  refine ⟨B * volume.real Z,?_⟩
  intro r hr
  have hr' := zero_lt_one.trans_le hr
  let f := fun z => χ r⁻¹ z * rayMoment S n v (stretch a r z)
  have he : weighted S n v a χ r = ∫ z in Z, f z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hu : K < norm3 z := lt_of_not_ge fun hu =>
      hz (mem_closedBall.mpr <| by rw [dist_zero_right]; exact (norm3_sup _).trans hu)
    simp [f,hs _ (in_unit hr) z hu]
  have ha := norm3_nonneg a
  have hh (z : Vel) (hz : z ∈ Z) : ‖f z‖ ≤ B * r^(n+m) := by
    have hw : |χ r⁻¹ z| ≤ |J| := by
      rw [← Real.norm_eq_abs]
      exact (hJ (r⁻¹,z) ⟨in_unit hr,hz⟩).trans (le_abs_self J)
    by_cases hz' : K < norm3 z
    · simp only [f,hs _ (in_unit hr) z hz',zero_mul,norm_zero]
      unfold B; positivity
    have hu : 1+norm3 (stretch a r z) ≤ (1+norm3 a + K)*r := by
      have hh := norm3_add a (r • z)
      rw [norm3_mul,abs_of_pos hr'] at hh
      unfold stretch
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hz') hr'.le]
    have hb' := (hb _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm3_nonneg _)) hu (n+m)) hA.le)
    rw [mul_pow] at hb'
    change ‖χ r⁻¹ z * rayMoment S n v (stretch a r z)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul hw hb' (abs_nonneg _) (abs_nonneg _)).trans (by unfold B; exact le_of_eq (by ring))
  rw [he,← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top hh).trans (by apply le_of_eq; ring)

lemma Flight.kill (hg : Flight S v m) (h : C1 S) (hv : v ∈ Stable S)
    (ht : Move S l T) (hk : n+m < l) (a : Vel)
    (he : ∀ r, mean T n v a r = (∫ z, rim v z) * rayMoment T n v a) :
    rayMoment T n v a = 0 := by
  obtain ⟨ψ,hψ,hu⟩ := transfer_many h hv n a ht (rim_kernel hv.1)
  obtain ⟨B,hB⟩ := hg.scaled h hv n a hψ
  let A := (∫ z, rim v z) * rayMoment T n v a
  by_contra hn
  have hp : 0 < |A| := abs_pos.mpr (mul_ne_zero (rim_total hv.1).ne' hn)
  obtain ⟨r,hr⟩ := exists_gt (max 1 (B/|A|))
  obtain ⟨hr',hx⟩ := max_lt_iff.mp hr
  have hz := zero_lt_one.trans hr'
  have hb := hB r hr'.le
  rw [← hu r hr'.le] at hb
  change |r^l * mean T n v a r| ≤ _ at hb
  rw [he,abs_mul,abs_of_pos (pow_pos hz _)] at hb
  have hh : r^(n+m+1) * |A| ≤ B * r^(n+m) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr'.le hk) hp.le).trans hb
  rw [pow_succ] at hh
  nlinarith only [hh,mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hx) (pow_pos hz (n+m))]

lemma full_loss (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : IsOpen Ω) (hu : Ω ⊆ Stable S) (hm : ∀ v ∈ Ω, Flight S v m)
    (hf : ZeroOn Ω S 0) (n : ℕ) :
    ∀ l, n+m < l → ∀ T, Move S l T → ZeroOn Ω T n ∧ SpentOn Ω T n := by
  induction n with
  | zero =>
    intro l hl T ht
    clear hl
    refine ⟨?_,fun _ _ _ => by simp⟩
    induction ht with
    | start => exact hf
    | step ht w ih =>
      intro v hv b
      rw [delta_ray (ht.reg h) (ht.stable (hu hv)),ih v hv,ih v hv,sub_zero]
  | succ n ih =>
    intro l hl T ht
    obtain ⟨hz,hp⟩ := ih l (by omega) T ht
    have hu' : Ω ⊆ Stable T := fun _ hv => ht.stable (hu hv)
    have hh : ZeroOn Ω T (n+1) := by
      intro v hv a
      exact (hm v hv).kill h (hu hv) ht hl a
        (mean_value ho hu' hz hp (ht.reg h) (ht.symmetry hs) (ht.conserved h hc) hv a)
    exact ⟨hh,ZeroOn.spent ho hu' hz hh (ht.reg h) (ht.symmetry hs)⟩

end Gravity.QEI.Forward
