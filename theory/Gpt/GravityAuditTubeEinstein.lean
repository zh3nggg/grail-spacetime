import Gpt.GravityAuditTubeAxis
import Gpt.GravityAuditTubePositive
import Gpt.GravityAuditConserved
import Gpt.GravityCausalDiamond

/-!
The metric and the stress tensor live in the same chart. Both the
Einstein equation and the numerical tests use this metric. Either
family of proper-time tests alone suffices on a wide tube.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis QEI Real Set MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {S : MetricField n} {W T : ℝ → ℝ} {α : ℝ}

def EinsteinPair (α : ℝ) (D : ℝ → Mat n) (S : MetricField n) : Prop :=
  ∀ p i j, einstein (g D) (inverse D) p i j = α * S p i j

def along (S : MetricField n) (t : ℝ) :=
  pair S (axis n t) (tangent n) (tangent n)

def AxisFocal (D : ℝ → Mat n) : Prop :=
  ∃ a b, rayConjugate (g D) (inverse D) (axis n) (fun _ => tangent n) a b

def Forces (n : ℕ) (α : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ D : ℝ → Mat n, ∀ S : MetricField n,
    ContDiff ℝ ∞ D → (∀ t, (D t).IsSymm) → EinsteinPair α D S →
    (NullLaw W D S ∨ EnergyLaw W D S) → generic (g D) (inverse D) → AxisFocal D

theorem along_radiation (T : ℝ → ℝ) (n : ℕ) : along (radiation (n := n) T) = T := by
  funext t
  simp [along,radiation_pair,axis_u,tangent,co]

theorem radiation_pair_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    EinsteinPair α D (radiation T) ↔ ric D = fun t => α*T t := by
  constructor
  · intro h
    funext t
    have hh := h (axis n t) u u
    rw [einstein_profile hd hs] at hh
    exact hh
  · intro h p i j
    rw [einstein_profile hd hs]
    have ht : (D (p u)).trace = α*T (p u) := congrFun h (p u)
    cases i <;> cases j <;> simp [radiation,ht]

theorem EinsteinPair.source (he : EinsteinPair α D S)
    (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) (ha : 0 < α) :
    S = radiation (fun t => ric D t / α) := by
  funext p i j
  apply mul_left_cancel₀ ha.ne'
  rw [← he,einstein_profile hd hs]
  cases i <;> cases j <;> simp [radiation,ric,mul_div_cancel₀ _ ha.ne']

theorem focal_iff (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) :
    AxisFocal D ↔ ∃ a b, Conjugate D a b := by
  unfold AxisFocal
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [ray_conjugate_iff hd hs (fun t => (axis_ray hd hs t).1),axis_tidal hd hs]

theorem Wide.forces (hw : Wide W) (hW : ∀ t, 0 < W t)
    (hn : 0 < n) (ha : 0 < α) : Forces n α W := by
  intro D S hd hs he hl hg
  have hc := hd.differentiable (by simp)
  have hz := (generic_iff hc hs).mp hg
  have ht := he.source hc hs ha
  rw [ht] at he hl
  have hm := (radiation_pair_iff hc hs).mp he
  apply (focal_iff hc hs).mpr
  rcases hl with h|h
  · exact hw.focus hn QEI.Flat.constant_pos ha (h.axis hc hs hW) hd.continuous hs hm hz
  · exact hw.focus hn (by positivity : 0 < 1 / (32*π^2)) ha
      (h.axis hc hs hW) hd.continuous hs hm hz

end Gravity.Tube
