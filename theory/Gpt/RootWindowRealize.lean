import Gpt.RootWindowVacuum

/-!
Prescribing positive C³ shear data on a slab. The scale bound involves
an integral, with no bound on the height or derivatives of the data.
-/
noncomputable section
namespace Gravity.Windows
open Parallel Matrix Set Plane MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

def measured (α : ℝ) (B : ℝ → Mat 2) (t : ℝ) := shearPower B t / α

variable {α R t : ℝ} {D B : ℝ → Mat 2} {f : ℝ → ℝ}

theorem realize (ha : 0 < α) (hR : 0 ≤ R) (hf : ContDiff ℝ 3 f) (hp : ∀ t, 0 < f t)
    (small : 4*R*α*(∫ s in (-R)..R, f s) ≤ 1) :
    ∃ B D, VacuumSlab R B D ∧ measured α B = f := by
  let q : ℝ → ℝ := fun t => α/2 * f t
  let v : ℝ → ℝ := fun t => Real.sqrt (q t)
  have hq : ContDiff ℝ 3 q := contDiff_const.mul hf
  have pq (t : ℝ) : 0 < q t := mul_pos (half_pos ha) (hp t)
  have hv : ContDiff ℝ 3 v := hq.sqrt (fun t => (pq t).ne')
  have sqv (t : ℝ) : v t ^ 2 = q t := Real.sq_sqrt (pq t).le
  have hsm : (R - -R)*(∫ s in (-R)..R,q s) ≤ 1/4 := by
    unfold q
    rw [intervalIntegral.integral_const_mul]
    linarith
  obtain ⟨r,hr,_,ode⟩ := scalar_extension (by linarith)
    (hq.of_le (by decide)) (fun t => (pq t).le) hsm
  have eq := vacuum_pencil (R:=R) hr hv (fun t ht => by rw [sqv]; exact ode t ht)
  refine ⟨_,_,eq,?_⟩
  funext t
  rw [measured,power_beam,sqv]
  unfold q
  field_simp

namespace Widths

def allLong (W : Widths) : Widths where
  S := Ici W.L
  L := W.L
  pos := W.pos
  first := Set.mem_Ici.mpr (le_refl W.L)
  least := fun h => Set.mem_Ici.mp h
  e := W.e
  lo := W.lo
  hi := W.hi

variable {W : Widths}

theorem mass (g : W.allLong.Reads f) (hr : W.L ≤ 2*R) :
    (∫ y in (-R)..R,f y) ≤ 4*R := by
  have h := (abs_le.mp (g.2.2 (2*R) (Set.mem_Ici.mpr hr) (-R))).2
  rw [show -R + 2*R = R by ring] at h
  change _ ≤ W.e*(2*R) at h
  linarith [mul_le_mul_of_nonneg_right W.hi (W.pos.le.trans hr)]

theorem realize_long (ha : 0 < α) (hr : W.L ≤ 2*R) (hs : 16*α*R^2 ≤ 1)
    (g : W.allLong.Reads f) (hf : ContDiff ℝ 3 f) (hp : ∀ t, 0 < f t) :
    ∃ B D, VacuumSlab R B D ∧ measured α B = f := by
  have hR : 0 < R := by linarith [W.pos]
  apply realize ha hR.le hf hp
  have h := mul_le_mul_of_nonneg_left (mass g hr) (show 0 ≤ 4*R*α by positivity)
  linarith

#print axioms Gravity.Windows.realize
#print axioms realize_long
end Widths
end Gravity.Windows
