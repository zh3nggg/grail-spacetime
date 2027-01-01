import Gpt.GravityFlightComparison
import Gpt.GravityFlightLocal

/-!
A short-interval comparison gives the clock and the integral
without differentiating the unknown change of phase. Connectedness
then fixes one affine clock. Only after this step do we
differentiate to read the tide.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {s t A : ℝ} {W : Station n → ℝ → ℝ ≃o ℝ}

def NearScale (F H : Times n) (φ : ℝ ≃o ℝ) (A : ℝ) : Prop :=
  ∀ r : ℝ, ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, s < t →
    coupler F s t = A • coupler H (φ s) (φ t)

theorem NearEdges.scale (h : NearEdges F H φ W) (hA : 0 < A)
    (hw : ∀ x s, LinearUnit A (W x s)) : NearScale F H φ A⁻¹ := by
  intro r
  obtain ⟨U,hu,hU⟩ := h r
  exact ⟨U,hu,fun s hs t ht hl => (hU s hs t ht hl).scale hA (hw _ _)⟩

theorem NearScale.comparison
    (h : NearScale (flight (Reach (g D))) (flight (Reach (g E))) φ A)
    (i : Fin n) (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∃ U ∈ 𝓝 r, ∀ a ∈ U, ∀ b ∈ U, a < b →
      b - a = A⁻¹ * (φ b - φ a) ∧
      (∫ t in a..b, D t) = A • ∫ t in φ a..φ b, E t := by
  obtain ⟨l,u,D',hr,hd',hs',ha',hD⟩ := patch_model hd hs r
  obtain ⟨m,v,E',hq,he',ht',hf',hE⟩ := patch_model he ht (φ r)
  obtain ⟨U,hu,hU⟩ := h r
  obtain ⟨p,q,h₀,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  refine ⟨(Ioo l u ∩ φ ⁻¹' Ioo m v) ∩ Ioo p q,
    inter_mem (inter_mem (Ioo_mem_nhds hr.1 hr.2) (φ.continuous.continuousAt
      (Ioo_mem_nhds hq.1 hq.2))) (Ioo_mem_nhds h₀.1 h₀.2),?_⟩
  intro a ha b hb hab
  have ha'₀ : φ a ∈ Ioo m v := ha.1.2
  have hb'₀ : φ b ∈ Ioo m v := hb.1.2
  have hD' : EqOn D D' (Icc a b) := hD.mono (Icc_subset_Ioo ha.1.1.1 hb.1.1.2)
  have hE' : EqOn E E' (Icc (φ a) (φ b)) := hE.mono (Icc_subset_Ioo ha'₀.1 hb'₀.2)
  have hu' : Icc a b ⊆ U := (Icc_subset_Ioo ha.2.1 hb.2.2).trans h₁
  have hL : (∫ t in a..b, D t) = ∫ t in a..b, D' t :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le hab.le])
  have hR : (∫ t in φ a..φ b, E t) = ∫ t in φ a..φ b, E' t :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le (φ.strictMono hab).le])
  rw [hL,hR]
  refine local_comparison i hA hd' hs' ha' he' ht' hf' hab ?_
  intro s hsa t htb hst
  have hh := hU _ (hu' hsa) _ (hu' htb) hst
  have hL := flight_replace (hD'.mono (Icc_subset_Icc hsa.1 htb.2))
  have hR := flight_replace (hE'.mono (Icc_subset_Icc
    (φ.monotone hsa.1) (φ.monotone htb.2)))
  simpa only [coupler,crossDelay,hL,hR] using hh

theorem NearScale.germ
    (h : NearScale (flight (Reach (g D))) (flight (Reach (g E))) φ A)
    (i : Fin n) (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∀ᶠ t in 𝓝 r, φ t - A*t = φ r - A*r ∧
      (∫ z in r..t, D z) = A • ∫ z in φ r..φ t, E z := by
  obtain ⟨U,hu,hU⟩ := h.comparison i hA hd hs he ht r
  have hr := mem_of_mem_nhds hu
  filter_upwards [hu] with t hs'
  rcases lt_trichotomy r t with hl|rfl|hl
  · obtain ⟨h₁,h₂⟩ := hU r hr t hs' hl
    have hh := congrArg (A * ·) h₁
    rw [mul_inv_cancel_left₀ hA.ne'] at hh
    exact ⟨by linarith,h₂⟩
  · simp
  · obtain ⟨h₁,h₂⟩ := hU t hs' r hr hl
    have hh := congrArg (A * ·) h₁
    rw [mul_inv_cancel_left₀ hA.ne'] at hh
    refine ⟨by linarith,?_⟩
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (a := φ t),h₂,smul_neg]

private theorem upper_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {G : ℝ → X} (h : Continuous G) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, G r) (G t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem NearScale.clock
    (h : NearScale (flight (Reach (g D))) (flight (Reach (g E))) φ A)
    (i : Fin n) (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    (∀ t, φ t = A*t + φ 0) ∧ D = changeClock A (φ 0) E := by
  have hg := h.germ i hA hd hs he ht
  have hc : IsLocallyConstant (fun t => φ t - A*t) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun r => (hg r).mono fun _ ht => ht.1
  have heq (t : ℝ) : φ t = A*t + φ 0 := by
    have hh : φ t - A*t = φ 0 - A*0 := hc.apply_eq_of_preconnectedSpace t 0
    linarith
  refine ⟨heq,?_⟩
  funext r
  have hφ : HasDerivAt φ A r := by
    rw [funext heq]
    simpa using (((hasDerivAt_id' r).const_mul A).add_const (φ 0))
  have hr := ((upper_rate he (φ r) (φ r)).scomp r hφ).const_smul A
  have hh : HasDerivAt (fun t => ∫ z in r..t, D z) (A • A • E (φ r)) r :=
    hr.congr_of_eventuallyEq ((hg r).mono fun _ hh => hh.2)
  exact ((upper_rate hd r r).unique hh).trans (by rw [smul_smul,heq,changeClock,sq])

end Gravity.Plane
