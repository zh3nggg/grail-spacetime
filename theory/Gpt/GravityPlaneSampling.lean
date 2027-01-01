import Gpt.GravityPlaneProfile
import Gpt.GravityOscillationRank
import Gpt.GravityPlaneExtension

/-!
Sharpness and simultaneous failure inside the explicit smooth
spacetime class. Completeness concerns the geodesic equation with
arbitrary affine initial data. Here conjugacy is tested on the axis.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {G inv : MetricField n} {Γ : ℝ → ℝ → Prop} {L : Filter (ℝ × ℝ)}

def Complete (G inv : MetricField n) : Prop :=
  (∀ s p ξ, ∃ P V : ℝ → Point n, P s = p ∧ V s = ξ ∧
    ∀ t, GeodesicAt G inv P V t) ∧
  ∀ (P V : ℝ → Point n) (S : Set ℝ), IsOpen S → IsPreconnected S → S.Nonempty →
    (∀ t ∈ S, GeodesicAt G inv P V t) →
    ∃ Q W : ℝ → Point n, EqOn P Q S ∧ EqOn V W S ∧
      (∀ t, GeodesicAt G inv Q W t) ∧
      ∀ Q' W', EqOn P Q' S → EqOn V W' S →
        (∀ t, GeodesicAt G inv Q' W' t) → Q = Q' ∧ W = W'

theorem Brinkmann.complete (h : Brinkmann G inv) : Complete G inv := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc : ContDiff ℝ 1 D := hd.of_le (by simp)
  refine ⟨full_geodesic hc hs,?_⟩
  rintro P V S ho hc' ⟨s,hi⟩ hg
  exact geodesic_extension hc hs ho hc' hi hg

theorem transfer (P : ∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) → Prop) :
    (∀ (G inv : MetricField n) (h : Brinkmann G inv), (∀ a b, ¬ axisConjugate G inv a b) →
      P (screenTidal G inv) h.facts.2.1.continuous h.facts.2.2.1) ↔
    (∀ (D : ℝ → Mat n) (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm),
      (∀ a b, ¬ Conjugate D a b) → P D hd.continuous hs) := by
  constructor
  · intro h D hd hs ha
    have hc := hd.differentiable (by simp)
    have hm : Brinkmann (g D) (inverse D) := ⟨D,hd,hs,rfl,rfl⟩
    have he := h _ _ hm (fun a b => mt (axis_conjugate_iff hc hs).mp (ha a b))
    have hj {T : ℝ → Mat n} (hc : Continuous T) (ht : ∀ t, (T t).IsSymm)
        (hh : T = D) (hp : P T hc ht) : P D hd.continuous hs := by
      subst T
      exact hp
    exact hj _ _ (tidal_eq hc hs) he
  · intro h G inv hm ha
    exact h _ hm.facts.2.1 hm.facts.2.2.1 (hm.disconjugate ha)

theorem geometric_filter_iff (j : Fin (Fintype.card (Fin n))) :
    (∀ (G inv : MetricField n) (h : Brinkmann G inv), (∀ a b, ¬ axisConjugate G inv a b) →
      Tendsto (spectralCut h.facts.2.1.continuous h.facts.2.2.1 j) L
        (𝓝 (canonicalLevel h.facts.2.1.continuous h.facts.2.2.1 j))) ↔
      L ≤ affineEnd ×ˢ affineEnd :=
  (transfer (n := n) (fun _ hc hs =>
    Tendsto (spectralCut hc hs j) L (𝓝 (canonicalLevel hc hs j)))).trans (spectral_filter_iff j)

theorem geometric_bracket_iff (j : Fin (Fintype.card (Fin n))) :
    (∀ (G inv : MetricField n) (h : Brinkmann G inv), (∀ a b, ¬ axisConjugate G inv a b) →
      sampledLimit Γ j h.facts.2.1.continuous h.facts.2.2.1 ≤
        canonicalLevel h.facts.2.1.continuous h.facts.2.2.1 j) ↔
      ∀ r, ¬ ClosedStrip (Tail Γ r) :=
  (transfer (n := n) (fun _ hc hs =>
    sampledLimit Γ j hc hs ≤ canonicalLevel hc hs j)).trans (ordered_raw_iff j)

theorem geometric_extremes (hn : 0 < n) (hΓ : Cofinal Γ) {ε : ℝ} (he : 0 < ε) :
    ∃ (G inv : MetricField n) (h : Brinkmann G inv), Complete G inv ∧
      nullAffineAxis G inv ∧ generic G inv ∧ common (screenTidal G inv) = ⊥ ∧
      (∀ a b, ¬ axisConjugate G inv a b) ∧
      ScalarExcursions Γ (screenTidal G inv) ∧ ∃ q : EReal, ((-ε:ℝ) : EReal) < q ∧ q < 0 ∧
        ∀ j, canonicalLevel h.facts.2.1.continuous h.facts.2.2.1 j = q ∧
          sampledLimit Γ j h.facts.2.1.continuous h.facts.2.2.1 = ⊥ ∧
          limsup (spectralCut h.facts.2.1.continuous h.facts.2.2.1 j) (cutFilter Γ) = ⊤ := by
  obtain ⟨D,hd,hs,hz,ha,hr,q,hq,hq',hf⟩ := all_orders_extremes hn hΓ he
  have hc := hd.differentiable (by simp)
  have hm : Brinkmann (g D) (inverse D) := ⟨D,hd,hs,rfl,rfl⟩
  have ht := tidal_eq hc hs
  refine ⟨g D,inverse D,hm,hm.complete,hm.facts.1,?_,by rw [ht,hz],
    fun a b => mt (axis_conjugate_iff hc hs).mp (ha a b),by rw [ht]; exact hr,q,hq,hq',?_⟩
  · rw [generic_iff hc hs]
    by_contra! h
    let x := fun _ : Fin n => (1:ℝ)
    have hx : x ∈ common D := by intro t; rw [h t,Matrix.zero_mulVec]
    rw [hz,Submodule.mem_bot] at hx
    exact one_ne_zero (congrFun hx ⟨0,hn⟩)
  · have aux {T : ℝ → Mat n} (hc : Continuous T) (ht' : ∀ t, (T t).IsSymm)
        (he' : T = D) :
        ∀ j, canonicalLevel hc ht' j = q ∧ sampledLimit Γ j hc ht' = ⊥ ∧
          limsup (spectralCut hc ht' j) (cutFilter Γ) = ⊤ := by
      subst T
      exact hf
    exact aux _ _ ht

end Gravity.Plane
