import Gpt.GravityAuditConformalChart

/-!
Comparison of actual causal orders, including equal phase. No
metric field is identified by its null cone without an explicit
test of reachability.
-/
noncomputable section
namespace Gravity.Plane.Conformal
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {U ρ b : ℝ → ℝ} {n : ℕ} {p q : Point n}

theorem flat_beam (n : ℕ) : WholeBeam (0 : ℝ → Mat n) 0 := by
  intro t
  refine ⟨by simp [Matrix.IsSymm],?_⟩
  simp only [Pi.zero_apply,mul_zero,zero_add,neg_zero]
  exact hasDerivAt_const t (0 : Mat n)

theorem line_through {r s : ℝ} (h : r < s) (x y : FieldVec n) :
    ∃ c z : FieldVec n, line c z r = x ∧ line c z s = y := by
  let z := (s-r)⁻¹ • (y-x)
  refine ⟨x - r • z,z,sub_add_cancel _ _,?_⟩
  have he : (s-r) • z = y-x := smul_inv_smul₀ (sub_pos.mpr h).ne' _
  rw [sub_smul] at he
  unfold line
  rw [show x - r • z + s • z = x + (s • z - r • z) by abel,he]
  abel

theorem Chart.solve_endpoint (h : Chart U ρ b) {c z : FieldVec n}
    (he : line c z ((mapPoint U ρ b p) u) = trans (mapPoint U ρ b p)) :
    solution U ρ c z (p u) = trans p := by
  change line c z (U (p u)) = ρ (p u) • trans p at he
  rw [solution,he,inv_smul_smul₀ (h.pos _).ne']

theorem Chart.unequal (h : Chart U ρ b) (hu : p u < q u) :
    Reach (g (tide n b)) p q ↔ Reach (g 0) (mapPoint U ρ b p) (mapPoint U ρ b q) := by
  obtain ⟨hd,_,hb⟩ := tide_regular n h.smoothb
  have hs : (mapPoint U ρ b p) u < (mapPoint U ρ b q) u := h.strict hu
  obtain ⟨c,z,hp,hq⟩ := line_through hs (trans (mapPoint U ρ b p)) (trans (mapPoint U ρ b q))
  have hp' := h.solve_endpoint hp
  have hq' := h.solve_endpoint hq
  rw [reach_unequal_u hd.continuous hb (h.solution_field c z) hu hp' hq',
    h.offset_eq c z p hp',h.offset_eq c z q hq',
    reach_unequal_u (D := (0 : ℝ → Mat n)) (by exact continuous_const) (flat_beam n) (line_field c z) hs hp hq]

theorem Chart.equal (h : Chart U ρ b) (hu : p u = q u) :
    Reach (g (tide n b)) p q ↔ Reach (g 0) (mapPoint U ρ b p) (mapPoint U ρ b q) := by
  obtain ⟨hd,_,hb⟩ := tide_regular n h.smoothb
  have hs : (mapPoint U ρ b p) u = (mapPoint U ρ b q) u := congrArg U hu
  rw [reach_equal_u hd.continuous hb hu,reach_equal_u (D := (0 : ℝ → Mat n)) (by exact continuous_const) (flat_beam n) hs]
  simp only [mapPoint,trans_co,co,hu]
  constructor
  · rintro ⟨hx,hv⟩
    rw [hx]
    exact ⟨rfl,by linarith⟩
  · rintro ⟨hx,hv⟩
    have hz : trans p = trans q := smul_right_injective _ (h.pos _).ne' hx
    rw [hz] at hv
    exact ⟨hz,by linarith⟩

theorem Chart.reach (h : Chart U ρ b) (p q : Point n) :
    Reach (g (tide n b)) p q ↔ Reach (g 0) (mapPoint U ρ b p) (mapPoint U ρ b q) := by
  rcases lt_trichotomy (p u) (q u) with he|he|he
  · exact h.unequal he
  · exact h.equal he
  · exact iff_of_false (fun hw => he.not_ge hw.u_le) (fun hw => (h.strict he).not_ge hw.u_le)

theorem Chart.injective (h : Chart U ρ b) :
    Function.Injective (mapPoint U ρ b (n := n)) := by
  intro p q he
  have hu : p u = q u := h.strict.injective (congrFun he u)
  have ht := congrArg trans he
  simp only [mapPoint,trans_co,hu] at ht
  have hx : trans p = trans q := smul_right_injective _ (h.pos _).ne' ht
  have hv := congrFun he v
  simp only [mapPoint,co,hu,hx] at hv
  exact (co_trans p).symm.trans (by rw [hu,hx,(show p v = q v by linarith),co_trans])

theorem Chart.bijective (h : Chart U ρ b) (hs : Function.Surjective U) :
    Function.Bijective (mapPoint U ρ b (n := n)) := by
  refine ⟨h.injective,fun p => ?_⟩
  obtain ⟨t,ht⟩ := hs (p u)
  let x := (ρ t)⁻¹ • trans p
  refine ⟨co t (p v + b t * (x ⬝ᵥ x)/2) x,?_⟩
  simp only [mapPoint,trans_co,co,ht,add_sub_cancel_right]
  rw [show ρ t • x = trans p from smul_inv_smul₀ (h.pos t).ne' _,co_trans]

end Gravity.Plane.Conformal
