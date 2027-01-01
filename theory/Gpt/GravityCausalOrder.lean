import Gpt.GravityCausalArc

/-!
Causal order as an intersection of closed inequalities, including
the degenerate equal-u branch. All tests are global.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {y : ℝ → FieldVec n}
  {p q : Point n}

theorem barrier_on_arc (B : ℝ → Mat n) (hy : y (p u) = trans p) :
    barrier B y p = 2 * offset y p := by
  simp only [barrier,height,offset,Parallel.residual,hy,dotProduct_sub]
  ring

theorem control_equal_u (hd : Continuous D) (B : ℝ → Mat n) (hu : p u = q u)
    (hh : height B p ≤ height B q)
    (h : ∀ y, GlobalField D y → barrier B y p ≤ barrier B y q) :
    trans p = trans q ∧ p v ≤ q v := by
  have hx : trans p = trans q := by
    by_contra hn
    let x := trans q - trans p
    have hn' : 0 < x ⬝ᵥ x := lt_of_le_of_ne (self_nonneg x)
      (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr (Ne.symm hn))))
    let c := (height B q - height B p + 1)/(2 * (x ⬝ᵥ x))
    obtain ⟨z,hz,h₀,h₁⟩ := field_initial hd (q u) 0 (c • x)
    have he := h z hz
    simp only [barrier,Parallel.residual,hu,h₀,h₁,Matrix.mulVec_zero,sub_zero,
      zero_dotProduct,dotProduct_smul,smul_eq_mul] at he
    have hc : c * (2 * (x ⬝ᵥ x)) = height B q - height B p + 1 :=
      div_mul_cancel₀ _ (by positivity)
    have hw : x ⬝ᵥ x = trans q ⬝ᵥ x - trans p ⬝ᵥ x := sub_dotProduct _ _ _
    rw [hw] at hc
    linarith
  refine ⟨hx,?_⟩
  simp only [height,hu,hx] at hh
  linarith

theorem reach_iff (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    Reach (g D) p q ↔ p u ≤ q u ∧ height B p ≤ height B q ∧
      ∀ y, GlobalField D y → barrier B y p ≤ barrier B y q := by
  refine ⟨fun h => ⟨h.u_le,h.height_le hd hb,fun _ hy => h.barrier_le hd hb hy⟩,?_⟩
  rintro ⟨hu,hh,h⟩
  rcases hu.eq_or_lt with he|hl
  · obtain ⟨hx,hv⟩ := control_equal_u hd B he hh h
    exact reach_vertical D he hx hv
  obtain ⟨y,hy,hp,hq⟩ := field_endpoints hd hl (ha _ _) (trans p) (trans q)
  have he := h y hy
  rw [barrier_on_arc B hp,barrier_on_arc B hq] at he
  exact reach_between hy hl hp hq (by linarith)

theorem reach_equal_u (hd : Continuous D) (hb : WholeBeam B D)
    (hu : p u = q u) :
    Reach (g D) p q ↔ trans p = trans q ∧ p v ≤ q v :=
  ⟨fun h => control_equal_u hd B hu (h.height_le hd hb) (fun _ hy => h.barrier_le hd hb hy),
    fun h => reach_vertical D hu h.1 h.2⟩

theorem reach_unequal_u (hd : Continuous D) (hb : WholeBeam B D) (hy : GlobalField D y)
    (hu : p u < q u) (hp : y (p u) = trans p) (hq : y (q u) = trans q) :
    Reach (g D) p q ↔ offset y p ≤ offset y q := by
  refine ⟨fun h => ?_,reach_between hy hu hp hq⟩
  have he := h.barrier_le hd hb hy
  rw [barrier_on_arc B hp,barrier_on_arc B hq] at he
  linarith

theorem reach_order (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    CausalOrder (g D) := by
  refine ⟨fun _ => reach_vertical D rfl rfl le_rfl,?_,?_⟩
  · intro p z q hp hq
    rw [reach_iff hd hb ha] at hp hq ⊢
    exact ⟨hp.1.trans hq.1,hp.2.1.trans hq.2.1,
      fun y hy => (hp.2.2 y hy).trans (hq.2.2 y hy)⟩
  · intro p q hp hq
    have hu := le_antisymm hp.u_le hq.u_le
    obtain ⟨hx,hv⟩ := (reach_equal_u hd hb hu).mp hp
    have he := le_antisymm hv ((reach_equal_u hd hb hu.symm).mp hq).2
    exact (co_trans p).symm.trans (by rw [hu,hx,he,co_trans])

theorem reach_closed (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    IsClosed {z : Point n × Point n | Reach (g D) z.1 z.2} := by
  let S := {y : ℝ → FieldVec n // GlobalField D y}
  have he : {z : Point n × Point n | Reach (g D) z.1 z.2} =
      {z | z.1 u ≤ z.2 u} ∩ {z | height B z.1 ≤ height B z.2} ∩
        ⋂ y : S, {z | barrier B y.1 z.1 ≤ barrier B y.1 z.2} := by
    ext z
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter,reach_iff hd hb ha]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun y => h.2.2 y.1 y.2⟩,
      fun h => ⟨h.1.1,h.1.2,fun y hy => h.2 ⟨y,hy⟩⟩⟩
  rw [he]
  have hc := (height_C1 hd hb).continuous
  refine IsClosed.inter (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
    (isClosed_le (hc.comp continuous_fst) (hc.comp continuous_snd))) (isClosed_iInter ?_)
  intro y
  have hh := (barrier_C1 hd hb y.2).continuous
  exact isClosed_le (hh.comp continuous_fst) (hh.comp continuous_snd)

theorem diamond_closed (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (p q : Point n) : IsClosed (diamond (g D) p q) :=
  ((reach_closed hd hb ha).preimage (continuous_const.prodMk continuous_id)).inter
    ((reach_closed hd hb ha).preimage (continuous_id.prodMk continuous_const))

end Gravity.Plane
