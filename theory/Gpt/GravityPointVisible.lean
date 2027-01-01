import Gpt.GravityPointAngle
import Gpt.GravityPointPast

/-!
Past observation at one receiving phase. Every earlier source
phase provides a block of the inverse Jacobi endpoint map. A
nontrivial common blind direction will give an opposite pair of
indistinguishable targets in the same model.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b : ℝ} {S : Set (FieldVec n)}
  {x y z : FieldVec n}

theorem cross_entry_past (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (b : ℝ) (x : FieldVec n) (i : Fin n) :
    Tendsto (fun a => (b-a) * crossDelay (flight (Reach (g D))) x (basis i) a b)
      (𝓝[<] b) (𝓝 (-x i)) := by
  obtain ⟨l,u,E,hr,he,ht,hf,hi⟩ := patch_model hd hs b
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  obtain ⟨r,_,hk⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.1.le)
    he.norm.continuousOn
  have hh : Tendsto (fun a => (b-a)^2) (𝓝[<] b) (𝓝 0) := by
    have h₀ : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h₀.const_sub b).pow 2
  have hm : Tendsto (fun a => ‖E r‖ * (b-a)^2) (𝓝[<] b) (𝓝 0) := by
    simpa using hh.const_mul ‖E r‖
  have hn : Tendsto (fun a => (1+‖x‖)*(6*‖E r‖)*(b-a)^2) (𝓝[<] b) (𝓝 0) := by
    simpa using hh.const_mul ((1+‖x‖)*(6*‖E r‖))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu : ∀ᶠ a in 𝓝[<] b, a < b := self_mem_nhdsWithin
  have hv : ∀ᶠ a in 𝓝[<] b, l < a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr.1)
  filter_upwards [hu,hv,hm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hn.eventually (gt_mem_nhds hε)] with a hab hla hM hε'
  have h' : EqOn D E (Icc a b) := hi.mono (Icc_subset_Ioo hla hr.2)
  rw [Real.dist_eq]
  simp only [crossDelay,flight_replace h']
  exact (cross_entry_bound he ht hb hf hab (norm_nonneg _)
    (fun s hy => hk (Icc_subset_Icc hla.le le_rfl hy)) (le_of_lt hM) x i).trans_lt hε'

theorem cross_past (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (b : ℝ) (x y : FieldVec n) :
    Tendsto (fun a => (b-a) * crossDelay (flight (Reach (g D))) x y a b)
      (𝓝[<] b) (𝓝 (-(y ⬝ᵥ x))) := by
  let F (a : ℝ) (i : Fin n) := (b-a) * crossDelay (flight (Reach (g D))) x (basis i) a b
  have hh : Tendsto F (𝓝[<] b) (𝓝 (-x)) := tendsto_pi_nhds.mpr (cross_entry_past hd hs b x)
  have hl : Tendsto (fun a => y ⬝ᵥ F a) (𝓝[<] b) (𝓝 (-(y ⬝ᵥ x))) := by
    have hs' : Continuous (fun z : FieldVec n => y ⬝ᵥ z) :=
      (continuous_const (y := y)).dotProduct continuous_id
    simpa [Function.comp_def] using (hs'.continuousAt (x := -x)).tendsto.comp hh
  apply hl.congr'
  obtain ⟨l,u,E,hr,he,ht,hf,hi⟩ := patch_model hd hs b
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  have hu : ∀ᶠ a in 𝓝[<] b, a < b := self_mem_nhdsWithin
  have hv : ∀ᶠ a in 𝓝[<] b, l < a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr.1)
  filter_upwards [hu,hv] with a hab hla
  have h' : EqOn D E (Icc a b) := hi.mono (Icc_subset_Ioo hla hr.2)
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints he hab (hf _ _) x 0
  have hc (z : FieldVec n) :
      crossDelay (flight (Reach (g D))) x z a b = z ⬝ᵥ deriv Y b := by
    simp only [crossDelay,flight_replace h']
    exact cross_velocity he ht hb hf hy hab h₀ h₁ z
  have hF : F a = (b-a) • deriv Y b := by
    funext i
    unfold F
    rw [hc,basis_dot]
    rfl
  rw [hF,dotProduct_smul,hc,smul_eq_mul]


def Blind (D : ℝ → Mat n) (S : Set (FieldVec n)) (b : ℝ) (z : FieldVec n) : Prop :=
  ∀ a < b, ∀ x ∈ S, crossDelay (flight (Reach (g D))) x z a b = 0

def ResolvesAt (D : ℝ → Mat n) (S : Set (FieldVec n)) (b : ℝ) : Prop :=
  ∀ x y v w, pastSample D S (co b v x) = pastSample D S (co b w y) → x = y ∧ v = w

theorem Blind.perpendicular (h : Blind D S b z) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (hx : x ∈ S) : z ⬝ᵥ x = 0 := by
  have he : (fun a => (b-a)*crossDelay (flight (Reach (g D))) x z a b) =ᶠ[𝓝[<] b]
      (fun _ => 0) := by
    have hu : ∀ᶠ a in 𝓝[<] b, a < b := self_mem_nhdsWithin
    filter_upwards [hu] with a ha
    rw [h a ha x hx,mul_zero]
  exact neg_eq_zero.mp (tendsto_nhds_unique ((cross_past hd hs b x z).congr' he)
    tendsto_const_nhds)

theorem Blind.excludes (h : Blind D S b z) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hz : z ≠ 0) : z ∉ S ∧ -z ∉ S := by
  constructor
  · intro hm
    exact hz (dotProduct_self_eq_zero.mp (h.perpendicular hd hs hm))
  · intro hm
    have hh := h.perpendicular hd hs hm
    rw [dotProduct_neg,neg_eq_zero] at hh
    exact hz (dotProduct_self_eq_zero.mp hh)

end Gravity.Plane
