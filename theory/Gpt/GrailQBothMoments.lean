import Gpt.GrailQBothFirst

/-! Each component, every intercept and subcritical speed, including lightlike
or faster velocities when the shell sits farther out.  One more moment is
independent of the intercept. -/

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

namespace Design
variable (Z : Design)

lemma range_near (m : ℕ) (hv : norm3 v < Z.inner) (b : Vel) :
    ∃ B, ∀ᶠ q : Vel × Vel in 𝓝 (v,b), ∀ t : ℝ, B ≤ |t| →
      Z.model m (chart q.2 q.1 t) = 0 := by
  let f := fun q : Vel × Vel =>
    (norm3 q.2+(1+Z.inner*m))/(Z.inner-norm3 q.1)
  have hc : ContinuousAt f (v,b) :=
    ((norm3_cont.comp continuous_snd).continuousAt.add continuousAt_const).div
      (continuousAt_const.sub (norm3_cont.comp continuous_fst).continuousAt)
      (sub_pos.mpr hv).ne'
  obtain ⟨B,hB⟩ := exists_gt (f (v,b))
  refine ⟨B,?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds hB),
    (norm3_cont.comp continuous_fst).continuousAt.eventually (gt_mem_nhds hv)]
      with q hq hu t ht
  by_contra hn
  have hh : |t| ≤ f q := deadline (b := q.2) (t := t) (v := q.1) (L := 1+Z.inner*m)
    hu (Z.strip_late m _ hn).1
  exact (not_lt.mpr (ht.trans hh)) hq

lemma local_chart (m n : ℕ) (hv : norm3 v < Z.inner) (i j : Fin 4) (b : Vel) :
    Local (entry (Z.model m) n i j v) b ∧
    Local (fun u => entry (Z.model m) n i j u b) v := by
  obtain ⟨B,hB⟩ := Z.range_near m hv b
  refine ⟨⟨Icc (-B) B,isCompact_Icc,?_⟩,⟨Icc (-B) B,isCompact_Icc,?_⟩⟩
  · have hh : ContinuousAt (fun a : Vel => (v,a)) b :=
      (continuous_const.prodMk continuous_id').continuousAt
    filter_upwards [hh.eventually hB] with a ha t ht
    have he : Z.model m (chart a v t) = 0 := ha t (not_le.mp (mt abs_le.mp ht)).le
    simp [entry,he]
  have hh : ContinuousAt (fun u : Vel => (u,b)) v :=
    (continuous_id'.prodMk continuous_const).continuousAt
  filter_upwards [hh.eventually hB] with u hu t ht
  have he : Z.model m (chart b u t) = 0 := hu t (not_le.mp (mt abs_le.mp ht)).le
  simp [entry,he]

lemma constant_moment (m n : ℕ) (hv : norm3 v < Z.inner) (i j : Fin 4)
    (hz : ∀ u, norm3 u < Z.inner → ∀ b, mom (Z.model m) n i j u b = 0)
    (b a : Vel) :
    mom (Z.model m) (n+1) i j v b = mom (Z.model m) (n+1) i j v a := by
  have h := C1.smooth (Z.regularity m).1
  have hd : Differentiable ℝ (mom (Z.model m) (n+1) i j v) := fun y =>
    ((Z.local_chart m (n+1) hv i j y).1.smooth volume
      (entry_space h (n+1) i j v)).differentiableAt one_ne_zero
  apply is_const_of_fderiv_eq_zero hd _ b a
  intro y
  have he : (fun u => mom (Z.model m) n i j u y) =ᶠ[𝓝 v] fun _ => (0:ℝ) := by
    filter_upwards [norm3_cont.continuousAt.eventually (gt_mem_nhds hv)] with u hu
    exact hz u hu y
  have hx (k : Fin 3) : D (ek k) (mom (Z.model m) (n+1) i j v) y = 0 := by
    have hr : D (ek k) (fun u => mom (Z.model m) n i j u y) v =
        D (ek k) (mom (Z.model m) (n+1) i j v) y :=
      ((Z.local_chart m n hv i j y).2.derive volume (entry_speed h n i j y) (ek k)).trans
        ((integral_congr_ae (Eventually.of_forall fun t => shift_entry h n i j v y t k)).trans
          ((Z.local_chart m (n+1) hv i j y).1.derive volume
            (entry_space h (n+1) i j v) (ek k)).symm)
    rw [←hr,D,he.fderiv_eq,fderiv_const_apply]
    rfl
  ext z
  change D z (mom (Z.model m) (n+1) i j v) y = 0
  rw [expand_D]
  simp [hx]

end Design

end Gravity.QEI.Both

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

lemma oddJ {f : ℝ → ℝ} (hf : ∀ t, f (-t) = f t) : J f 1 = 0 := by
  have hh := integral_neg_eq_self (fun t => t^1 * f t) volume
  simp only [hf,pow_one,neg_mul,integral_neg] at hh
  simp only [J,pow_one]
  linarith

lemma jump_pair {f g : ℝ → ℝ}
    (hf : Continuous f) (hk : HasCompactSupport f)
    (hg : Continuous g) (hgk : HasCompactSupport g)
    (he : J f n = J g n) (hz : ∀ k < n, J f k = 0) :
    J (fun t => f (t+1) - g t) n = 0 := by
  have hi := moment_int (f := fun t => f (t+1))
    (hf.comp (continuous_id'.add continuous_const))
    (hk.comp_homeomorph (Homeomorph.addRight (1:ℝ))) n
  have hh := jump_J hf hk n
  rw [Finset.sum_eq_zero (fun k h => by rw [hz k (Finset.mem_range.mp h),mul_zero])] at hh
  unfold J at hh he ⊢
  simp only [mul_sub] at hh ⊢
  rw [integral_sub hi (moment_int hf hk n)] at hh
  rw [integral_sub hi (moment_int hg hgk n),←he]
  exact hh

namespace Design
variable (Z : Design)

lemma base_even (v : Vel) (t : ℝ) (i j : Fin 4) :
    Z.tensor (chart 0 v (-t)) i j = Z.tensor (chart 0 v t) i j := by
  have he (u : Vel) : seed (-u) = seed u := by simp [seed,a2]
  have hx (u : Vel) : off (chart 0 v (-t)) u = -off (chart 0 v t) u := by
    change 0+(-t) • v-(-t) • u = -(0+t • v-t • u)
    simp only [zero_add,neg_smul]
    abel
  simp only [tensor,roll,track,hx,he]

lemma zero_moment (m : ℕ) (hv : norm3 v < Z.inner) (i j : Fin 4) (b : Vel) :
    mom (Z.model m) 0 i j v b = 0 := by
  simp only [mom,entry,pow_zero,one_mul,Z.entries m hv]

theorem silent (m : ℕ) (hv : norm3 v < Z.inner) (i j : Fin 4) (b : Vel)
    (hn : n < m+2) : mom (Z.model m) n i j v b = 0 := by
  induction m generalizing n v b with
  | zero =>
    interval_cases n
    · exact Z.zero_moment 0 hv i j b
    rw [Z.constant_moment 0 0 hv i j (fun _ hw a => Z.zero_moment _ hw i j a) b 0]
    exact oddJ (f := fun t => Z.tensor (chart 0 v t) i j) (fun t => Z.base_even v t i j)
  | succ k ih =>
    cases n with
    | zero => exact Z.zero_moment _ hv i j b
    | succ r =>
      have he := Z.constant_moment k r hv i j (fun _ hu a => ih hu a (by omega)) (b-v) b
      let f := fun (a : Vel) (t : ℝ) => Z.model k (chart a v t) i j
      have hf (a : Vel) : Continuous (f a) :=
        (((Z.regularity k).1 i j).continuous.comp (Shell.chart_cont ..))
      have hh := jump_pair (n := r+1) (hf (b-v)) (Z.compact k hv _ _ _)
        (hf b) (Z.compact k hv _ _ _) he (fun l hl => ih hv (b-v) (by omega))
      change (∫ t, t^(r+1) * advance (Z.model k) (chart b v t) i j) = 0
      simp only [next_chart,Pi.sub_apply]
      exact hh

theorem uniform (m : ℕ) (hv : norm3 v < Z.inner) (i j : Fin 4) (b : Vel) :
    mom (Z.model m) (m+2) i j v b = mom (Z.model m) (m+2) i j v 0 :=
  Z.constant_moment m (m+1) hv i j
    (fun _ hw a => Z.silent m hw i j a (by omega)) b 0

end Design

end Gravity.QEI.Both

noncomputable section
namespace Gravity.QEI.Both

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Forward
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}

namespace Design
variable (Z : Design)

lemma integrable_moment (m n : ℕ) (hv : norm3 v < Z.inner) (b : Vel) (i j : Fin 4) :
    Integrable (entry (Z.model m) n i j v b) :=
  (entry_time (C1.smooth (Z.regularity m).1) n i j v b).continuous.integrable_of_hasCompactSupport
    (Z.local_chart m n hv i j b).1.compact

lemma integral_ray (m n : ℕ) (hv : norm3 v < Z.inner) (b : Vel) :
    M (Z.model m) n v b = rayMoment (Z.model m) n v b := by
  let S := Z.model m
  change (∫ t, t^n * line S v b t) = rayMoment S n v b
  have he (t : ℝ) : t^n * line S v b t =
      ∑ i, ∑ j, driver v i * entry S n i j v b t * driver v j := by
    change t^n * reading S (chart b v t) (driver v) = _
    simp only [entry,reading,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi (i j : Fin 4) (_ : j ∈ Finset.univ) :
      Integrable (fun t => driver v i * entry S n i j v b t * driver v j) :=
    ((Z.integrable_moment m n hv b i j).const_mul _).mul_const _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i)),rayMoment]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (hi i),row,Finset.mul_sum]
  simp only [integral_mul_const,integral_const_mul,mom,mul_assoc]

lemma invisible (m : ℕ) (hv : norm3 v < Z.inner) (b : Vel) (hn : n < m+2) :
    M (Z.model m) n v b = 0 := by
  rw [Z.integral_ray m n hv]
  simp [rayMoment,row,fun i j => Z.silent m hv i j b hn]

lemma even_cost (m : ℕ) (hv : norm3 v < Z.inner) (b : Vel) :
    M (Z.model m) (m+2) v b = M (Z.model m) (m+2) v 0 := by
  rw [Z.integral_ray m _ hv,Z.integral_ray m _ hv]
  simp only [rayMoment,row,Z.uniform m hv]

theorem visible (m : ℕ) :
    ∀ᶠ u in 𝓝 (0:Vel), ∀ b, M (Z.model m) (m+2) u b ≠ 0 := by
  have hh := C1.smooth (Z.regularity m).1
  have h0 := norm3_zero.trans_lt Z.hi
  have hv := Z.stable m (by norm_num [a2] : a2 0 < 1) h0
  have hc : ContinuousAt (fun v => rayMoment (Z.model m) (m+2) v 0) 0 :=
    (show DifferentiableAt ℝ (fun v => rayMoment (Z.model m) (m+2) v 0) 0 from
      DifferentiableAt.fun_sum fun i _ =>
        (driver_reg 0 i).mul (row_diff hh hv (m+2) i 0)).continuousAt
  have hn : rayMoment (Z.model m) (m+2) 0 0 ≠ 0 := by
    rw [← Z.integral_ray m _ h0,add_comm]
    exact Z.detected m
  filter_upwards [hc.eventually_ne hn,norm3_cont.continuousAt.eventually (gt_mem_nhds h0)]
    with u hu ht b
  rw [Z.even_cost m ht,Z.integral_ray m _ ht]
  exact hu

end Design

end Gravity.QEI.Both
