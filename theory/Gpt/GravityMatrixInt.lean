import Gpt.GravityParallel

/-!
Parallel screen integrals. The energy of the inner segment is a
matrix. Separate affine translations move the two outer intervals
to zero; no derivatives of individual eigenvalues are taken.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a L t : ℝ} {D B : ℝ → Mat n}

def mCut (D : ℝ → Mat n) (u v : ℝ) : Mat n := ∫ t in -u..v, D t

def mEnergy (B : ℝ → Mat n) (a : ℝ) : Mat n := ∫ t in -a..a, B t * B t

def mCredit (F : ℝ → Mat n) (s : ℝ) := F s - ∫ t in 0..s, F t * F t

def mLeft (D : ℝ → Mat n) (u : ℝ) : Mat n := -(∫ t in 0..-u, D t)
def mRight (D : ℝ → Mat n) (v : ℝ) : Mat n := ∫ t in 0..v, D t

theorem mSplit (hD : Continuous D) (u v : ℝ) :
    mCut D u v = mLeft D u + mRight D v := by
  unfold mCut mLeft mRight
  rw [← intervalIntegral.integral_symm (a := 0) (b := -u)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hD.intervalIntegrable _ _ (μ := volume)) (hD.intervalIntegrable _ _)).symm

private theorem primitive_of_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℝ → E} (hG : Continuous G) :
    Continuous (fun t => ∫ s in 0..t, G s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
    (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt).continuousAt

theorem mRight_cont (hD : Continuous D) : Continuous (mRight D) := primitive_of_cont hD

theorem mLeft_cont (hD : Continuous D) : Continuous (mLeft D) :=
  ((mRight_cont hD).comp continuous_neg).neg

theorem Beam.cont (h : Beam L B D) : ContinuousOn B (Icc (-L) L) :=
  fun s hs => (h s hs).2.continuousAt.continuousWithinAt

theorem Beam.integral (h : Beam L B D) (hD : Continuous D) {x y : ℝ}
    (hx : -L ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
    (∫ t in x..y, D t) = B x - B y - ∫ t in x..y, B t * B t := by
  have sub : Icc x y ⊆ Icc (-L) L := Icc_subset_Icc hx hy
  have cc : ContinuousOn (fun t => B t * B t) (Icc x y) :=
    (h.cont.mul h.cont).mono sub
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
    (f := B) (f' := fun t => -(B t * B t + D t)) (fun t ht => by
      rw [uIcc_of_le hxy] at ht
      exact (h t (sub ht)).2)
    ((cc.add hD.continuousOn).neg.intervalIntegrable_of_Icc hxy)
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_add (cc.intervalIntegrable_of_Icc hxy)
      (hD.intervalIntegrable _ _)] at d
  rw [show (∫ t in x..y, D t) = B x - B y - (∫ t in x..y, B t * B t) from by
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact neg_injective (by rw [d]; abel))]

/-- Matrix budget including the inner segment. -/
theorem Beam.mBudget (h : Beam L B D) (hD : Continuous D)
    {u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : a+u ≤ L) (hv' : a+v ≤ L) :
    mCredit (fun t => B (-a-t)) u + mCredit (fun t => -B (a+t)) v =
      mCut D (a+u) (a+v) + mEnergy B a := by
  have hi := h.integral hD (by linarith : -L ≤ -(a+u))
    (by linarith : -(a+u) ≤ a+v) hv'
  have ci := fun (x y : ℝ) (hx : -L ≤ x) (hxy : x ≤ y) (hy : y ≤ L) =>
    ((h.cont.mul h.cont).mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc (μ := volume) hxy
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (ci (-(a+u)) (-a) (by linarith) (by linarith) (by linarith))
    (ci (-a) a (by linarith) (by linarith) (by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (ci (-(a+u)) a (by linarith) (by linarith) (by linarith))
    (ci a (a+v) (by linarith) (by linarith) hv')
  simp only [Pi.mul_apply] at h1 h2
  unfold mCut mEnergy mCredit
  simp only [neg_mul_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun t => B t * B t) (-a),
    intervalIntegral.integral_comp_add_left (fun t => B t * B t) a, sub_zero, add_zero,
    show -a-u = -(a+u) by ring, hi, ← h2, ← h1]
  abel

end Gravity.Parallel
