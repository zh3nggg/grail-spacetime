import Gpt.GravityFlightLoad
import Gpt.GravityFlightLimit

/-!
The split reading need not be measured at either displaced
intermediate label. It is determined by the four-point matrices
on the origin and n basis labels, via a propagated Jacobi solution.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {a b c d : ℝ} {P : Grid}

def networkSplit (F : Times n) (i j : Fin n) (a b c : ℝ) :=
  -((coupler F b c *ᵥ (basis j - advance F a b c (basis j))) i) -
    coupler F a b j i

def network (F : Times n) (i j : Fin n) (P : Grid) :=
  ∑ k ∈ range P.n, networkSplit F i j (P.mark k) (P.mark (k+1)) (P.mark (k+2))

theorem networkSplit_eq (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hbc : b < c) (i j : Fin n) :
    networkSplit (flight (Reach (g D))) i j a b c =
      splitDelay (flight (Reach (g D))) (basis j) (basis i) a b c := by
  obtain ⟨U,hu,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) 0 (basis j)
  obtain ⟨Y,hy,h₂,h₃⟩ := field_endpoints hd hab (ha _ _) (basis j) (basis j)
  obtain ⟨Z,hz,h₄,h₅⟩ := field_endpoints hd hbc (ha _ _) (basis j) (basis j)
  have he : coupler (flight (Reach (g D))) a b j i =
      deriv Y b i - deriv U b i := by
    simp only [coupler,Matrix.of_apply]
    rw [cross_velocity hd hs hb ha (sub_global hy hu) hab
      (by rw [h₂,h₀,sub_zero]) (by rw [h₃,h₁,sub_self]),
      basis_dot,sub_velocity hy hu,Pi.sub_apply]
  rw [networkSplit,advance_eq hd hs hb ha hu hab hbc h₀ h₁,he,
    coupler_apply hd hs hb ha hbc,
    cross_initial hd hs hb ha (sub_global hz hu) hbc
      (by rw [h₄,h₁,sub_self]) (by rw [h₅]),
    split_velocity hd hs hb ha hy hz hab hbc h₂ h₃ h₄ h₅,
    sub_velocity hz hu,basis_dot,basis_dot,basis_dot,Pi.sub_apply]
  ring

theorem network_eq (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hp : Fine a b d P) (i j : Fin n) :
    network (flight (Reach (g D))) i j P = relay (flight (Reach (g D))) i j P := by
  apply sum_congr rfl
  intro k hk
  have he := mem_range.mp hk
  exact networkSplit_eq hd hs hb ha (hp.2.2 k (by omega)).1
    (hp.2.2 (k+1) (by omega)).1 i j

theorem network_error (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ s ∈ Set.Icc a b, ‖D s‖ ≤ K) (hm : K*d^2 ≤ 1/12)
    (hp : Fine a b d P) (i j : Fin n) :
    |network (flight (Reach (g D))) i j P - tidalEntry D i j a b| ≤
      6*K^2 * d^2 * (b-a) + 12*K*d := by
  rw [network_eq hd hs hb ha hp]
  exact relay_error hd hs hb ha hk h hm hp i j

theorem network_limits (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (i j : Fin n) :
    Tendsto (elapsed (flight (Reach (g D))) i) (meshes a b) (𝓝 (b-a)) ∧
    Tendsto (network (flight (Reach (g D))) i j) (meshes a b) (𝓝 (tidalEntry D i j a b)) := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  obtain ⟨h₀,h₁⟩ := flight_limits hd hs ha hab i j
  refine ⟨h₀,h₁.congr' ?_⟩
  exact meshes_eventually.mpr ⟨1,one_pos,fun _ hp => (network_eq hd hs hb ha hp i j).symm⟩

end Gravity.Plane
