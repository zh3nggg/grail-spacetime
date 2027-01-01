import Gpt.GravitySpectralSharp
import Gpt.GravityAuditMinMax
import Gpt.GravityAuditBoxes

/-!
A trace-free diagonal optical deformation. Its first-order derivative
cancels from the Ricci trace, although it persists in n−1 independent
directions. The exceptional axis is chosen independently of the samples.
-/
noncomputable section
namespace Gravity.Parallel.Shear
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {f : ℝ → ℝ} (i : Fin n)

def weight (n : ℕ) := 1 - (n:ℝ)
def scaled (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := weight n * f t
def row (i j : Fin n) (f : ℝ → ℝ) := if j = i then scaled n f else f

def field (i : Fin n) (f : ℝ → ℝ) (t : ℝ) : Mat n :=
  isoR 1 f t • (1 : Mat n) +
  (isoR 1 (scaled n f) t - isoR 1 f t) • Matrix.single i i (1:ℝ)

theorem scaled_smooth (n : ℕ) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (scaled n f) :=
  contDiff_const.mul h

theorem row_smooth (j : Fin n) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (row i j f) := by
  unfold row
  split
  · exact scaled_smooth n h
  · exact h

theorem smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (field i f) :=
  ((isoR_smooth h 1).smul contDiff_const).add
    (((isoR_smooth (scaled_smooth n h) 1).sub (isoR_smooth h 1)).smul contDiff_const)

theorem symm (f : ℝ → ℝ) (t : ℝ) : (field i f t).IsSymm := by
  unfold IsSymm
  simp [field]

theorem component (j : Fin n) (f : ℝ → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    (field i f t *ᵥ x) j = isoR 1 (row i j f) t * x j := by
  rw [field,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,single_mulVec_eq]
  by_cases h : j = i
  · subst j
    simp [row]
    ring
  · simp [row,h]

theorem no_pair (hf : ContDiff ℝ ∞ f) : ∀ a b, ¬ Conjugate (field i f) a b := by
  rintro a b ⟨hab,y,he,ha,hb,j,t,ht,hn⟩
  apply hn
  have h := (scale_jacobi zero_lt_one (row_smooth i j hf)).no_segment_zeros (scale_pos _ _)
  apply h (y j) a b hab _ (ha j) (hb j) t ht
  refine ⟨(he j).1,?_⟩
  intro s hs
  obtain ⟨d,dd⟩ := (he j).2 s hs
  refine ⟨d,?_⟩
  rw [component] at dd
  simpa only [tidal,div_one,neg_mul] using dd

theorem scaled_eq (hf : ContDiff ℝ ∞ f) (n : ℕ) (t : ℝ) :
    isoR 1 (scaled n f) t = weight n * isoR 1 f t + weight n * n * f t ^ 2 := by
  have hd : deriv (scaled n f) t = weight n * deriv f t :=
    (((hf.differentiable (by simp)) t).hasDerivAt.const_mul _).deriv
  unfold isoR isoQ
  rw [hd]
  unfold scaled weight
  ring

theorem ric_eq (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ric (field i f) t = -((n:ℝ)*(n-1)) * f t ^ 2 := by
  simp only [ric,field,trace_add,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul,trace_single_eq_same,scaled_eq hf]
  unfold weight
  ring

#print axioms no_pair
#print axioms ric_eq
end Gravity.Parallel.Shear
