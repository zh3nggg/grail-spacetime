import Gpt.GravitySheetSegments
import Gpt.GravityAuditStationPin
import Gpt.GravityAuditDilation

/-!
A short causal interval containing incomparable intermediate
observations has a strictly positive vertical allowance. This
criterion is intrinsic to the observed binary relation, regardless
of how few transverse sites are observed.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Record {n : ℕ} (S : Set (FieldVec n)) := ↥S × Label

variable {n : ℕ} {S : Set (FieldVec n)} {D B E : ℝ → Mat n} {Y : ℝ → FieldVec n}
  {p q z : Point n}

def event (x : Record S) := atLabel x.1.val x.2

def observedOrder (D : ℝ → Mat n) (x y : Record S) := Reach (g D) (event x) (event y)

def mu (x : Record S) := (event x) u
def nu (x : Record S) := (event x) v
def relocate (x : Record S) (p : Label) : Record S := (x.1,p)
def elevate (x : Record S) (d : ℝ) : Record S := relocate x (mu x,nu x+d)

def Forked {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ∃ a b, R x a ∧ R a y ∧ R x b ∧ R b y ∧ ¬ R a b ∧ ¬ R b a

theorem on_common_arc (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (hy : GlobalField D Y) (hp : Y (p u) = trans p) (hq : Y (q u) = trans q)
    (he : offset Y p = offset Y q) (h₁ : Reach (g D) p z) (h₂ : Reach (g D) z q) :
    z = arc Y (offset Y p) 0 (z u) := by
  have hh : barrier B Y p = barrier B Y q := by rw [barrier_on_arc B hp,barrier_on_arc B hq,he]
  have hw : barrier B Y p = barrier B Y z :=
    le_antisymm (h₁.barrier_le hd hb hy) ((h₂.barrier_le hd hb hy).trans_eq hh.symm)
  have hz := barrier_pins hd hs hb hy hp h₁ hw
  rw [barrier_on_arc B hp,barrier_on_arc B hz] at hw
  exact (arc_endpoint hz (by linarith : offset Y p + 0 * z u = offset Y z)).symm

theorem at_one_phase (D : ℝ → Mat n) (h : Reach (g D) p z) (h' : Reach (g D) z q)
    (he : p u = q u) : p u = z u ∧ trans p = trans z := by
  have hu : p u = z u := le_antisymm h.u_le (h'.u_le.trans_eq he.symm)
  exact ⟨hu,((reach_equal_u_all D hu).mp h).1⟩

variable {x y : Record S}

theorem Forked.phase (h : Forked (observedOrder D) x y) : mu x < mu y := by
  obtain ⟨hr,a,b,ha,ha',hb,hb',h₁,h₂⟩ := h
  refine lt_of_le_of_ne (Reach.u_le hr) ?_
  intro he
  obtain ⟨hu,ht⟩ := at_one_phase D ha ha' he
  obtain ⟨hv,hs⟩ := at_one_phase D hb hb' he
  rcases le_total (nu a) (nu b) with h|h
  · exact h₁ (reach_vertical D (hu.symm.trans hv) (ht.symm.trans hs) h)
  · exact h₂ (reach_vertical D (hv.symm.trans hu) (hs.symm.trans ht) h)

theorem Forked.slack (h : Forked (observedOrder D) x y)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    ∃ δ > 0, observedOrder D x (elevate y (-δ)) ∧ observedOrder D (elevate x δ) y := by
  have hu := h.phase
  obtain ⟨Y,hy,hx,hz⟩ := field_endpoints hd hu (ha _ _) (trans (event x)) (trans (event y))
  have hl := (reach_unequal_u hd hb hy (p := event x) (q := event y) hu hx hz).mp h.1
  rcases hl.eq_or_lt with he|hl
  · obtain ⟨_,a,b,ha,ha',hb',hb'',h₁,h₂⟩ := h
    have h₃ := on_common_arc hd hs hb hy hx hz he ha ha'
    have h₄ := on_common_arc hd hs hb hy hx hz he hb' hb''
    rcases le_total (mu a) (mu b) with h|h
    · exfalso
      apply h₁
      unfold observedOrder
      rw [h₃,h₄]
      exact reach_arc hy _ le_rfl h
    · exfalso
      apply h₂
      unfold observedOrder
      rw [h₄,h₃]
      exact reach_arc hy _ le_rfl h
  · let δ := (offset Y (event y) - offset Y (event x))/2
    have hh : 0 < δ := half_pos (sub_pos.mpr hl)
    have h₃ : offset Y (event (elevate y (-δ))) = offset Y (event y)-δ := by
      change nu y + -δ - trans (event y) ⬝ᵥ deriv Y (mu y) / 2 =
        nu y - trans (event y) ⬝ᵥ deriv Y (mu y) / 2 - δ
      ring
    have h₄ : offset Y (event (elevate x δ)) = offset Y (event x)+δ := by
      change nu x + δ - trans (event x) ⬝ᵥ deriv Y (mu x) / 2 =
        nu x - trans (event x) ⬝ᵥ deriv Y (mu x) / 2 + δ
      ring
    refine ⟨δ,hh,reach_between hy hu hx hz ?_,reach_between hy hu hx hz ?_⟩
    · rw [h₃]
      unfold δ
      linarith
    · rw [h₄]
      unfold δ
      linarith

end Gravity.Plane
