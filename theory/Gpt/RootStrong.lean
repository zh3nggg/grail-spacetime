import Gpt.RootCone
import Gpt.RootIntegrability

/-!
Arbitrary sampling under one-sided uniform integrability of the
matrix readings. The short-interval condition is formulated directly
on the integrated matrix and permits signed cancellations.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Module Set MeasureTheory
open scoped Matrix.Norms.Operator

variable {n k : ℕ} {D : ℝ → Mat n} {Γ : ℝ → ℝ → Prop} {C : ℝ}
variable {K : Set (Vec n)} {c d u v x y : ℝ} {W : ℝ → ℝ}

def ShortMatrix (D : ℝ → Mat n) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ a b, a ≤ b → b-a ≤ d → Lower (-ε) (∫ t in a..b, D t)

theorem InCone.expand (h : InCone K c (mCut D u v))
    (hD : Continuous D)
    (hu : Lower (-d) (∫ t in -x..-u, D t)) (hv : Lower (-d) (∫ t in v..y, D t)) :
    InCone K (c-2*d) (mCut D x y) := by
  obtain ⟨z,hz,h1,h⟩ := h
  have hh : mCut D x y =
      (∫ t in -x..-u, D t) + mCut D u v + (∫ t in v..y, D t) := by
    unfold mCut
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hD.intervalIntegrable _ _ (μ:=volume)) (hD.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hD.intervalIntegrable _ _ (μ:=volume)) (hD.intervalIntegrable _ _)]
  refine ⟨z,hz,h1,?_⟩
  rw [hh,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add]
  have hw := hu z
  have hw' := hv z
  rw [h1,mul_one] at hw hw'
  linarith

theorem compact_short (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ¬ Target D)
    (hu : ShortMatrix D) (hc : IsCompact K) (hk : ∀ x ∈ K, x ∉ common D) :
    ∃ r d : ℝ, 0 < d ∧ ∀ u v, r ≤ u → r ≤ v → ¬ InCone K (-d) (mCut D u v) := by
  obtain ⟨r,d,hd,A,B,hA,hB,ma,mb,hh⟩ := exceptional_of_not_target hD hs ha hc hk
  obtain ⟨s,hp,he⟩ := hu (d/4) (by linarith)
  obtain ⟨a,hal⟩ := eventually_avoids_strip hA.measurableSet ma hp
  obtain ⟨b,hbl⟩ := eventually_avoids_strip hB.measurableSet mb hp
  refine ⟨max r (max a b+1),d/2,by linarith,?_⟩
  intro u v hur hvr h
  obtain ⟨hr,hur⟩ := max_le_iff.mp hur
  obtain ⟨hr',hvr⟩ := max_le_iff.mp hvr
  obtain ⟨x,⟨hx,hx'⟩,hxa⟩ := hal u (by linarith [le_max_left a b])
  obtain ⟨y,⟨hy,hy'⟩,hyb⟩ := hbl v (by linarith [le_max_right a b])
  have ht := h.expand hD (he (-x) (-u) (by linarith) (by linarith))
    (he v y hy (by linarith))
  rw [show -(d/2)-2*(d/4) = -d by ring] at ht
  exact (hh x y ⟨ht,hr.trans hx,hr'.trans hy⟩).elim hxa hyb

theorem rank_short (hΓ : Cofinal Γ) (hD : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hu : ShortMatrix D) (hw : KWeak Γ k D)
    (hk : finrank ℝ (common D) < k) : Target D := by
  obtain ⟨S,hS⟩ := (common D).exists_isCompl
  have hr := hw.restricted hS hk
  by_contra ht
  have he : ∀ x ∈ unitPart S, x ∉ common D := by
    intro x hx hh
    have hz := Submodule.disjoint_def.mp hS.disjoint x hh hx.1
    have hu := hx.2
    simp [hz] at hu
  obtain ⟨r,d,hd,h⟩ := compact_short hD hs ht hu (compact_part S) he
  obtain ⟨s,h'⟩ := hr d hd
  obtain ⟨u,v,hh,hu,hv⟩ := hΓ (max r s)
  obtain ⟨hur,hus⟩ := max_le_iff.mp hu
  obtain ⟨hvr,hvs⟩ := max_le_iff.mp hv
  exact h u v hur hvr (h' u v ⟨hh,hus,hvs⟩)

#print axioms compact_short
#print axioms rank_short
end Gravity.Parallel
