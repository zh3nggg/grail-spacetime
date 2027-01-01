import Gpt.GravityPointBlind

/-!
A codimension-one array sees the missing direction if the
profile couples it to any measured direction in the past.
The proof propagates a single hidden vector backwards by the
Wronskian, then differentiates a transverse Jacobi identity.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {Y : ℝ → FieldVec n}

/-- Sites include zero and span exactly the hyperplane normal to e. -/
def HyperplaneSites (S : Set (FieldVec n)) (e : FieldVec n) : Prop :=
  0 ∈ S ∧ e ≠ 0 ∧ ∀ z, (∀ x ∈ S, x ⬝ᵥ z = 0) ↔ ∃ c : ℝ, z = c • e

def Preserved (M : Mat n) (e : FieldVec n) : Prop :=
  ∃ c : ℝ, M *ᵥ e = c • e

theorem HyperplaneSites.perp (h : HyperplaneSites S e) (hx : x ∈ S) :
    x ⬝ᵥ e = 0 := (h.2.2 e).mpr ⟨1,(one_smul ℝ e).symm⟩ x hx

theorem Blind.only_normal (h : Blind D S b z) (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) : ∃ c : ℝ, z = c • e := by
  apply (hf.2.2 z).mp
  intro x hx
  rw [dotProduct_comm]
  exact h.perpendicular hd hs hx

theorem Blind.normal (h : Blind D S b z) (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hz : z ≠ 0) : Blind D S b e := by
  obtain ⟨c,rfl⟩ := h.only_normal hf hd hs
  have hc : c ≠ 0 := fun hh => hz (by rw [hh,zero_smul])
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  intro a hab x hx
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) x 0
  have he := h a hab x hx
  rw [cross_velocity hd hs hb ha hy hab h₀ h₁,smul_dotProduct,smul_eq_mul] at he
  rw [cross_velocity hd hs hb ha hy hab h₀ h₁]
  exact (mul_eq_zero.mp he).resolve_left hc

theorem Blind.orthogonality (h : Blind D S b e) (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hy : GlobalField D Y) (hz : Y b = 0) (hab : a < b) :
    Y a ⬝ᵥ e = 0 ↔ deriv Y b ⬝ᵥ e = 0 := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  obtain ⟨Z,hZ,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) 0 e
  have hr (x : FieldVec n) (hx : x ∈ S) : x ⬝ᵥ deriv Z a = 0 := by
    have hh := h a hab x hx
    rw [cross_initial hd hs hb ha hZ hab h₀ h₁,neg_eq_zero] at hh
    exact hh
  obtain ⟨c,hc⟩ := (hf.2.2 _).mp hr
  have hn : c ≠ 0 := by
    intro he
    have hh := hZ.vanish (s := a) hd h₀ (by rw [hc,he,zero_smul])
    exact hf.2.1 (h₁.symm.trans (congrFun hh b))
  have hw := flight_wronskian hs hy hZ a b
  rw [h₀,h₁,hz,hc,zero_dotProduct,zero_dotProduct,sub_zero,zero_sub,
    dotProduct_smul,smul_eq_mul,dotProduct_comm e] at hw
  constructor
  · intro hm
    rw [hm,mul_zero] at hw
    exact neg_eq_zero.mp hw.symm
  · intro hm
    rw [hm,neg_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left hn

theorem dot_deriv_zero_before {X V : ℝ → FieldVec n}
    (hX : ∀ t, HasDerivAt X (V t) t) (h : ∀ s < b, X s ⬝ᵥ e = 0)
    (a : ℝ) (ha : a < b) : V a ⬝ᵥ e = 0 := by
  have hr := dot_deriv (hX a) (hasDerivAt_const a e)
  have he : (fun t => X t ⬝ᵥ e) =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds ha] with t ht
    exact h t ht
  have hh := hr.unique ((hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq he)
  simpa only [dotProduct_zero,add_zero] using hh

theorem Blind.transverse (h : Blind D S b e) (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (hx : x ⬝ᵥ e = 0) : x ⬝ᵥ (D a *ᵥ e) = 0 := by
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) x 0
  have hi := (h.orthogonality hf hd hs ha hy h₁ hab).mp (by rwa [h₀])
  have hj (s : ℝ) (hl : s < b) : Y s ⬝ᵥ e = 0 :=
    (h.orthogonality hf hd hs ha hy h₁ hl).mpr hi
  have hk := dot_deriv_zero_before
    (fun s => (hy.1.differentiable (by norm_num) s).hasDerivAt) hj
  have hl := dot_deriv_zero_before hy.2 hk a hab
  rw [h₀,neg_dotProduct,neg_eq_zero] at hl
  rwa [symm_dot (hs _)]

theorem Blind.preserved (h : Blind D S b e) (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (a : ℝ) (hab : a < b) : Preserved (D a) e := by
  apply (hf.2.2 _).mp
  exact fun _ hx => h.transverse hf hd hs ha hab (hf.perp hx)

end Gravity.Plane
