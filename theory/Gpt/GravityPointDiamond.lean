import Gpt.GravityPointVariation
import Gpt.GravityCausalDiamond

/-!
Regular diamonds with endpoints tending to the same event shrink
inside any prescribed open neighborhood. The proof uses one
larger compact diamond only, in a regular comparison chart.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {p q z : Point n}

theorem shrinking_diamonds (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) {V : Set (Point n)} (hv : IsOpen V) (hz : z ∈ V)
    (p q : Point n) :
    ∀ᶠ w : Point n × Point n in 𝓝 (z,z),
      Reach (g D) p w.1 → Reach (g D) w.2 q → diamond (g D) w.1 w.2 ⊆ V := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  have hc := reach_closed hd hb ha
  obtain ⟨_,htr,han⟩ := reach_order hd hb ha
  let K := diamond (g D) p q \ V
  have hk : IsCompact K := ((compact_diamonds_iff hd hs).mpr ha p q).diff hv
  let U := {w : (Point n × Point n) × Point n |
    Reach (g D) w.1.1 w.2 ∧ Reach (g D) w.2 w.1.2}
  have hu : IsClosed U :=
    (hc.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hc.preimage (continuous_snd.prodMk continuous_fst.snd))
  have hh (r : Point n) (hr : r ∈ K) : ((z,z),r) ∈ Uᶜ := by
    intro he
    have eq : r = z := han r z he.2 he.1
    exact hr.2 (eq.symm ▸ hz)
  filter_upwards [compact_eventually hk hu.isOpen_compl hh] with w hw
  intro hp hq r hr
  by_contra hn
  have hm : r ∈ K := ⟨⟨htr _ _ _ hp hr.1,htr _ _ _ hr.2 hq⟩,hn⟩
  exact hw r hm hr

end Gravity.Plane
