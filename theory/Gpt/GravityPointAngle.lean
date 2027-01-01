import Gpt.GravityFlightGerms

/-!
The leading term of the four-point delay recovers a Gram
entry. It is valid at every phase, with no global assumption on
caustics. The estimate uses only continuity of the tidal matrix.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b K : ℝ} {x y : FieldVec n}

theorem cross_entry_bound (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K * (b-a)^2 ≤ 1/2)
    (x : FieldVec n) (i : Fin n) :
    |(b-a)*crossDelay (flight (Reach (g D))) x (basis i) a b - (-x i)| ≤
      (1+‖x‖)*(6*K)*(b-a)^2 := by
  let c := 1+‖x‖
  have hc : 0 < c := by unfold c; positivity
  have hp := sub_pos.mpr hab
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) (c⁻¹ • x) 0
  have hx : ‖Y a‖ ≤ 1 := by
    rw [h₀,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have hw := short_velocity hy hab hx (by rw [h₁]; simp) hk h hm (right_mem_Icc.mpr hab.le) i
  have h₂ : c • Y a = x := by rw [h₀,smul_inv_smul₀ hc.ne']
  have h₃ : c • Y b = 0 := by rw [h₁,smul_zero]
  have h₄ : deriv (fun t => c • Y t) b = c • deriv Y b := ((hy.1.differentiable (by norm_num) b).hasDerivAt.const_smul c).deriv
  rw [cross_velocity hd hs hb ha (hy.smul c) hab h₂ h₃,basis_dot,h₄,Pi.smul_apply,smul_eq_mul]
  have he : (b-a) * (c * deriv Y b i) - -x i =
      (c * (b-a)) * (deriv Y b i - (Y b i-Y a i)/(b-a)) := by
    rw [h₀,h₁,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (mul_pos hc hp)]
  exact (mul_le_mul_of_nonneg_left hw (mul_pos hc hp).le).trans_eq
    (by change c * (b-a) * (6*K*(b-a)) = c*(6*K)*(b-a)^2; ring)

theorem cross_entry_limit (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (a : ℝ) (x : FieldVec n) (i : Fin n) :
    Tendsto (fun b => (b-a) * crossDelay (flight (Reach (g D))) x (basis i) a b)
      (𝓝[>] a) (𝓝 (-x i)) := by
  obtain ⟨l,u,E,hr,he,ht,hf,hi⟩ := patch_model hd hs a
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  obtain ⟨r,_,hk⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.2.le)
    he.norm.continuousOn
  have hh : Tendsto (fun b => (b-a)^2) (𝓝[>] a) (𝓝 0) := by
    have h₀ : Tendsto (fun b : ℝ => b) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h₀.sub_const a).pow 2
  have hm : Tendsto (fun b => ‖E r‖ * (b-a)^2) (𝓝[>] a) (𝓝 0) := by
    simpa using hh.const_mul ‖E r‖
  have hn : Tendsto (fun b => (1+‖x‖)*(6*‖E r‖)*(b-a)^2) (𝓝[>] a) (𝓝 0) := by
    simpa using hh.const_mul ((1+‖x‖)*(6*‖E r‖))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  have hv : ∀ᶠ b in 𝓝[>] a, b < u := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.2)
  filter_upwards [hu,hv,hm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hn.eventually (gt_mem_nhds hε)] with b hab hbu hM hε'
  have h' : EqOn D E (Icc a b) := hi.mono (Icc_subset_Ioo hr.1 hbu)
  rw [Real.dist_eq]
  simp only [crossDelay,flight_replace h']
  exact (cross_entry_bound he ht hb hf hab (norm_nonneg _)
    (fun s hy => hk (Icc_subset_Icc le_rfl hbu.le hy)) (le_of_lt hM) x i).trans_lt hε'

theorem cross_angle (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (a : ℝ) (x y : FieldVec n) :
    Tendsto (fun b => (b-a) * crossDelay (flight (Reach (g D))) x y a b)
      (𝓝[>] a) (𝓝 (-(y ⬝ᵥ x))) := by
  let F (b : ℝ) (i : Fin n) := (b-a) * crossDelay (flight (Reach (g D))) x (basis i) a b
  have hh : Tendsto F (𝓝[>] a) (𝓝 (-x)) := tendsto_pi_nhds.mpr (cross_entry_limit hd hs a x)
  have hl : Tendsto (fun b => y ⬝ᵥ F b) (𝓝[>] a) (𝓝 (-(y ⬝ᵥ x))) := by
    have hs' : Continuous (fun z : FieldVec n => y ⬝ᵥ z) :=
      (continuous_const (y := y)).dotProduct continuous_id
    simpa [Function.comp_def] using (hs'.continuousAt (x := -x)).tendsto.comp hh
  apply hl.congr'
  obtain ⟨l,u,E,hr,he,ht,hf,hi⟩ := patch_model hd hs a
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  have hu : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  have hv : ∀ᶠ b in 𝓝[>] a, b < u := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.2)
  filter_upwards [hu,hv] with b hab hbu
  have h' : EqOn D E (Icc a b) := hi.mono (Icc_subset_Ioo hr.1 hbu)
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints he hab (hf _ _) x 0
  have hc (z : FieldVec n) :
      crossDelay (flight (Reach (g D))) x z a b = z ⬝ᵥ deriv Y b := by
    simp only [crossDelay,flight_replace h']
    exact cross_velocity he ht hb hf hy hab h₀ h₁ z
  have hF : F b = (b-a) • deriv Y b := by
    funext i
    unfold F
    rw [hc,basis_dot]
    rfl
  rw [hF,dotProduct_smul,hc,smul_eq_mul]

end Gravity.Plane
