import Gpt.GravityPointTransport
import Gpt.GravitySheetOrigin

/-!
Past observations at an affinely spanning set of sites separate
every pair of ambient events. At a fixed phase a single sufficiently
near source phase suffices. The crucial input is uniqueness for the
Jacobi initial value problem, not an inverse function theorem.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {S : Set (FieldVec n)}
  {a b v w : ℝ} {x y : FieldVec n} {p q : Point n}

/-- No affine hyperplane contains the sampling sites. -/
def FullSites (S : Set (FieldVec n)) : Prop :=
  S.Nonempty ∧ ∀ z : FieldVec n,
    (∀ x ∈ S, ∀ y ∈ S, (x-y) ⬝ᵥ z = 0) → z = 0

theorem standard_full (n : ℕ) : FullSites (stations n) := by
  refine ⟨stations_nonempty n,?_⟩
  intro z h
  funext i
  have hh := h (basis i) (basis_station i) 0 (zero_station n)
  rw [sub_zero,basis_dot] at hh
  exact hh

def pastSample (D : ℝ → Mat n) (S : Set (FieldVec n)) (p : Point n) : Set (Record S) :=
  {z | Reach (g D) (event z) p}

theorem some_sender (hd : Continuous D) (hu : a < p u) (x : FieldVec n) :
    ∃ r, Reach (g D) (co a r x) p := by
  obtain ⟨s,hs⟩ := fibers_rise hd hu x (trans p) 0
  have hh := (reach_translate (D := D) _ _ (p v-s)).mp hs
  have hv : s + (p v-s) = p v := by ring
  exact ⟨p v-s,by simpa only [co,trans_co,zero_add,hv,co_trans] using hh⟩

theorem past_phase_le (hd : Continuous D) (hn : S.Nonempty)
    (h : pastSample D S p ⊆ pastSample D S q) : p u ≤ q u := by
  by_contra! hu
  obtain ⟨a,ha,hb⟩ := exists_between hu
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr⟩ := some_sender hd hb x
  have hh : Reach (g D) (co a r x) q := h (show (⟨x,hx⟩,a,r) ∈ pastSample D S p from hr)
  exact ha.not_ge hh.u_le

theorem past_equation (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b)
    (h : ∀ z ∈ S, ∀ r, Reach (g D) (co a r z) (co b v x) ↔
      Reach (g D) (co a r z) (co b w y)) (z : FieldVec n) (hz : z ∈ S) :
    flight (Reach (g D)) a b z x - flight (Reach (g D)) a b z y = v-w := by
  let F := flight (Reach (g D))
  have hh (r : ℝ) : F a b z x ≤ v-r ↔ F a b z y ≤ w-r := by
    rw [← flight_iff hd hb ha hab,← flight_iff hd hb ha hab]
    exact h z hz r
  have h₁ := (hh (v-F a b z x)).mp (by linarith)
  have h₂ := (hh (w-F a b z y)).mpr (by linarith)
  change F a b z x - F a b z y = _
  linarith

theorem one_phase_separates (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b)
    (hf : FullSites S)
    (h : ∀ z ∈ S, ∀ r, Reach (g D) (co a r z) (co b v x) ↔
      Reach (g D) (co a r z) (co b w y)) : x = y ∧ v = w := by
  obtain ⟨X,hX,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) 0 x
  obtain ⟨Y,hY,h₂,h₃⟩ := field_endpoints hd hab (ha _ _) 0 y
  have ht := past_equation hd hb ha hab h
  have hl : deriv X a - deriv Y a = 0 := by
    apply hf.2
    intro z hz t ht'
    have h₄ (s : FieldVec n) (hs' : s ∈ S) :
        s ⬝ᵥ (deriv X a - deriv Y a) =
        flight (Reach (g D)) a b 0 x - flight (Reach (g D)) a b 0 y - (v-w) := by
      have h₅ := cross_initial hd hs hb ha hX hab h₀ h₁ s
      have h₆ := cross_initial hd hs hb ha hY hab h₂ h₃ s
      unfold crossDelay at h₅ h₆
      rw [dotProduct_sub]
      linarith [ht s hs']
    rw [sub_dotProduct,h₄ z hz,h₄ t ht',sub_self]
  have he := (sub_global hX hY).vanish (s := a) hd (by rw [h₀,h₂,sub_self])
    (by rw [sub_velocity hX hY,hl])
  have heq : x = y := by simpa only [h₁,h₃,Pi.zero_apply,sub_eq_zero] using congrFun he b
  obtain ⟨z,hz⟩ := hf.1
  have hh := ht z hz
  rw [heq,sub_self] at hh
  exact ⟨heq,sub_eq_zero.mp hh.symm⟩

theorem past_separates (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hf : FullSites S) :
    Function.Injective (pastSample D S) := by
  intro p q hh
  have hu := le_antisymm (past_phase_le hd hf.1 hh.le) (past_phase_le hd hf.1 hh.ge)
  obtain ⟨l,r,E,hr,he,ht,h₀,hi⟩ := patch_model hd hs (p u)
  obtain ⟨a,ha,hab⟩ := exists_between hr.1
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr h₀
  have hp : EqOn D E (Icc a (p u)) := hi.mono (Icc_subset_Ioo ha hr.2)
  have hm (z : FieldVec n) (hz : z ∈ S) (s : ℝ) :
      Reach (g E) (co a s z) (co (p u) (p v) (trans p)) ↔
        Reach (g E) (co a s z) (co (p u) (q v) (trans q)) := by
    rw [← reach_eq_on (p := co a s z) (q := co (p u) (p v) (trans p)) hp,
        ← reach_eq_on (p := co a s z) (q := co (p u) (q v) (trans q)) hp,
        co_trans,hu,co_trans]
    exact Set.ext_iff.mp hh (⟨z,hz⟩,a,s)
  obtain ⟨hx,hv⟩ := one_phase_separates he ht hb h₀ hab hf hm
  exact (co_trans p).symm.trans (by rw [hu,hv,hx,co_trans])

end Gravity.Plane
