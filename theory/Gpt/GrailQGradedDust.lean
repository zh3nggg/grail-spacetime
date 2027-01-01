import Gpt.GrailQGradedGrowth

/-! Failure at the large-budget endpoint within a single positive,
trace-free null-dust stream. -/

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)
open Gravity.QEI.Band

def dust (u : Vel) : Tensor := fun p i j => track (profile (fun _ => 1) i j) p u

lemma dust_eq (u : Vel) (p : Pt) (i j : Fin 4) :
    dust u p i j = driver (-u) i * driver (-u) j * seed (off p u) := by
  simp only [dust,track,profile,Both.stream,mul_one]

theorem dust_smooth (u : Vel) : Smooth (dust u) := by
  intro i j
  simp_rw [dust_eq]
  have hs : ContDiff ℝ ∞ (fun p : Pt => off p u) := by
    unfold off; fun_prop
  exact contDiff_const.mul (seed_smooth.comp hs)

theorem dust_symm (u : Vel) : Symmetric (dust u) := by
  intro p i j
  rw [dust_eq,dust_eq,mul_comm (driver _ i)]

theorem dust_conserved (u : Vel) : Conserved (dust u) := by
  intro p j
  have hc := C1.smooth (dust_smooth u)
  simp_rw [←hc.actual]
  exact local_flow (fun _ => 1) p u j

theorem dust_band (hu : norm3 u = 1) : Width (dust u) 1 := by
  refine ⟨zero_le_one,fun p hp => ?_⟩
  have he := seed_site (z:=off p u) (fun hz => hp (by ext; simp [dust_eq,hz]))
  have hy := norm3_add (spatialPart p) (-(off p u))
  have hz := norm3_add (off p u) (p 0 • u)
  rw [show spatialPart p + -off p u = p 0 • u by unfold off; abel,norm3_mul,
    norm3_neg,hu] at hy
  rw [show off p u + p 0 • u = spatialPart p by unfold off; abel,norm3_mul,hu] at hz
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem dust_trace (hu : norm3 u = 1) (p : Pt) :
    -dust u p 0 0 + ∑ i : Fin 3, dust u p i.succ i.succ = 0 := by
  simp only [dust_eq,driver_time,driver_space,Pi.neg_apply,neg_sq,←pow_two,
    ←Finset.sum_mul]
  rw [show ∑ i, u i ^ 2 = 1 by change a2 u = 1; rw [←norm3_sq,hu,one_pow]]
  ring

lemma dust_read (u : Vel) (p X : Pt) :
    reading (dust u) p X = dot4 X (driver (-u)) ^ 2 * seed (off p u) := by
  simp only [reading,dust_eq,dot4,pow_two,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dust_positive (u : Vel) (p X : Pt) : 0 ≤ reading (dust u) p X := by
  rw [dust_read]
  exact mul_nonneg (sq_nonneg _) (seed_nonneg _)

lemma dust_patch (hu : norm3 u = 1) (hv : a2 v < 1) : v ∈ Patch (dust u) :=
  ⟨(dust_band hu).stable hv,mem_interior_iff_mem_nhds.mpr <|
    Eventually.of_forall fun _ _ => integral_nonneg fun _ => dust_positive ..⟩

lemma dust_strict (hu : norm3 u = 1) : 0 < amount (dust u) 0 0 := by
  have hc := read_continuous (C1.smooth (dust_smooth u)) 0 0
  have hk := read_compact (dust_patch hu (by norm_num [a2] : a2 (0:Vel) < 1)).1 0
  refine integral_pos_of_integrable_nonneg_ne_zero (x:=0) hc
    (hc.integrable_of_hasCompactSupport hk) (fun _ => dust_positive ..) ?_
  have he : off (flat (shear 0 (0,0))) u = 0 := by ext; simp [off,spatialPart,shear]
  simp [line,dust_read,he,seed_zero,dot4,Fin.sum_univ_succ]

lemma dust_mass (u : Vel) (t : ℝ) :
    totalMass (dust u) t = (∑ i, ∑ j, |driver (-u) i * driver (-u) j|) * (∫ z, seed z) := by
  let C := ∑ i, ∑ j, |driver (-u) i * driver (-u) j|
  have he (z : Vel) : spatial (dust u) 0 t z = C * seed (z+ -(t • u)) := by
    rw [spatial,zero_add]
    change (∑ i, ∑ j, |dust u (flat (t,z)) i j|) = _
    simp only [C,dust_eq,abs_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [abs_of_nonneg (seed_nonneg _)]
      rfl
  unfold totalMass
  simp_rw [he]
  rw [integral_const_mul,integral_add_right_eq_self]

theorem dust_bound (hu : norm3 u = 1) : Bound (dust u) (-1) := by
  have hh : Bound (dust u) ((0:ℝ)-1) := by
    apply scale_price (C1.smooth (dust_smooth u)) (dust_band hu).outer zero_le_one
      le_rfl (C:=|totalMass (dust u) 0|+1) (by positivity)
    intro t _
    rw [Real.rpow_zero,one_mul,dust_mass,dust_mass]
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  simpa using hh

end Gravity.QEI.Graded
