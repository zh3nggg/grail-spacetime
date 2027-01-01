import Gpt.GravityCausalOrder
import Gpt.GravityOscillationRank

/-!
Scalar Riccati data that admit a conformal time coordinate.
The spatial scale used in the map is ρ = √U', so the Jacobi
scale is 1/ρ. The map will be tested against the metric causal
order with absolutely continuous future-directed witnesses.
-/
noncomputable section
namespace Gravity.Plane.Conformal
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

structure Chart (U ρ b : ℝ → ℝ) : Prop where
  smoothU : ContDiff ℝ ∞ U
  smoothρ : ContDiff ℝ ∞ ρ
  smoothb : ContDiff ℝ ∞ b
  pos : ∀ t, 0 < ρ t
  clock : ∀ t, HasDerivAt U (ρ t ^ 2) t
  scale : ∀ t, HasDerivAt ρ (-(b t * ρ t)) t

def tide (n : ℕ) (b : ℝ → ℝ) (t : ℝ) : Mat n := isoR 1 b t • (1 : Mat n)

def mapPoint (U ρ b : ℝ → ℝ) {n : ℕ} (p : Point n) : Point n :=
  co (U (p u)) (p v - b (p u) * (trans p ⬝ᵥ trans p) / 2) (ρ (p u) • trans p)

def line {n : ℕ} (x z : FieldVec n) (t : ℝ) := x + t • z

def solution (U ρ : ℝ → ℝ) {n : ℕ} (x z : FieldVec n) (t : ℝ) :=
  (ρ t)⁻¹ • line x z (U t)

variable {U ρ b : ℝ → ℝ} {n : ℕ}

theorem Chart.strict (h : Chart U ρ b) : StrictMono U :=
  strictMono_of_deriv_pos fun t => by rw [(h.clock t).deriv]; exact pow_pos (h.pos t) _

theorem tide_regular (n : ℕ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (tide n b) ∧ (∀ t, (tide n b t).IsSymm) ∧
    WholeBeam (prescribedShape 1 0 b) (tide n b) := by
  have he : tide n b = prescribedSource 1 0 b := by
    funext t
    simp [tide,prescribedSource,prescribedShape,isoR,isoQ,smul_smul,sq,add_smul]
  rw [he]
  exact prescribed_regular (by simp [Matrix.IsSymm]) (by simp [Matrix.IsSymm]) hb

theorem line_deriv (x z : FieldVec n) (t : ℝ) : HasDerivAt (line x z) z t := by
  unfold line
  simpa using (((hasDerivAt_id' t).smul (hasDerivAt_const t z)).const_add x)

theorem line_field (x z : FieldVec n) : GlobalField (0 : ℝ → Mat n) (line x z) := by
  have he : deriv (line x z) = fun _ => z := funext fun t => (line_deriv x z t).deriv
  refine ⟨contDiff_const.add (contDiff_id.smul contDiff_const),fun t => ?_⟩
  rw [he]
  simpa using hasDerivAt_const t z

theorem Chart.inv_deriv (h : Chart U ρ b) (t : ℝ) :
    HasDerivAt (fun s => (ρ s)⁻¹) (b t * (ρ t)⁻¹) t := by
  have hρ := (h.pos t).ne'
  apply ((h.scale t).inv hρ).congr_deriv
  field_simp

theorem Chart.solution_deriv (h : Chart U ρ b) (x z : FieldVec n) (t : ℝ) :
    HasDerivAt (solution U ρ x z)
      (b t • solution U ρ x z t + ρ t • z) t := by
  have he := (h.inv_deriv t).smul ((line_deriv x z (U t)).scomp t (h.clock t))
  apply he.congr_deriv
  have hρ := (h.pos t).ne'
  unfold solution
  ext i
  simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem Chart.solution_field (h : Chart U ρ b) (x z : FieldVec n) :
    GlobalField (tide n b) (solution U ρ x z) := by
  have hy : ContDiff ℝ ∞ (solution U ρ x z) :=
    (h.smoothρ.inv (fun t => (h.pos t).ne')).smul
      (contDiff_const.add (h.smoothU.smul contDiff_const))
  have he : deriv (solution U ρ x z) =
      fun t => b t • solution U ρ x z t + ρ t • z :=
    funext fun t => (h.solution_deriv x z t).deriv
  refine ⟨hy.of_le (by simp),fun t => ?_⟩
  rw [he]
  have hb := (h.smoothb.differentiable (by simp) t).hasDerivAt
  apply ((hb.smul (h.solution_deriv x z t)).add ((h.scale t).smul (hasDerivAt_const t z))).congr_deriv
  rw [tide,Matrix.smul_mulVec,Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Pi.zero_apply,isoR,isoQ]
  ring

theorem Chart.offset_eq (h : Chart U ρ b) (x z : FieldVec n) (p : Point n)
    (hp : solution U ρ x z (p u) = trans p) :
    offset (solution U ρ x z) p = offset (line x z) (mapPoint U ρ b p) := by
  unfold offset
  rw [(h.solution_deriv x z (p u)).deriv,hp,(line_deriv _ _ _).deriv]
  simp only [mapPoint,trans_co,co,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

end Gravity.Plane.Conformal
